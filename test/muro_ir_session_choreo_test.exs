defmodule Muro.IRSessionChoreoTest do
  use ExUnit.Case, async: true

  alias Muro.{Load, Prelude}
  alias Muro.IR.Session
  alias Muro.IR.Session.{Check, Machine}

  @shop """
  data Maybe (A : Type) : Type where
    nothing : Maybe A
    just : A → Maybe A

  choreography shop
    roles buyer, seller, bank
    buyer -> seller : ask Nat
    seller -> buyer : quote (Maybe Nat)
    buyer chooses
      buy: buyer -> bank : pay (Nat × Bit)
           bank -> buyer : receipt {x : Nat, y : Nat}
           buyer -> seller : confirm
      haggle: buyer -> seller : offer Nat
      leave: buyer -> seller : bye
  """

  defp parse!(src) do
    assert {:ok, book} = Muro.Parser.parse(src)
    Prelude.for_emit(book)
  end

  defp chor!(src) do
    book = parse!(src)
    assert [{_, {:ok, ir}}] = Session.choreographies(book, "t.muro")
    ir
  end

  defp machine!(ir, role) do
    part = Enum.find(ir.participants, &(&1.name == role))
    assert {:ok, %Machine{} = m} = Session.machine(part, prefix: "rust", jumps: :self)
    m
  end

  defp examples do
    for path <- "examples/**/*.muro" |> Path.wildcard() |> Enum.sort(),
        File.read!(path) =~ ~r/^choreography /m,
        {:ok, book} <- [Load.file(path)],
        book = Prelude.for_emit(book),
        {_name, result} <- Session.choreographies(book, path),
        do: {path, book, result}
  end

  # The participant's protocol seen from one peer: its messages with that
  # peer, the choices it makes, and the choices that peer makes. A choice
  # by a third role is the arm every branch agrees on, as plain merge has it.
  defp toward({:end, _}, _peer), do: :end

  defp toward({:peer, %{peer: p}, {tag, _step, ty, cont}}, peer) when tag in [:send, :recv] do
    if p == peer, do: {tag, ty, toward(cont, peer)}, else: toward(cont, peer)
  end

  defp toward({:peer, %{peer: :all}, {:choose, _step, l, r}}, peer),
    do: {:choose, toward(l, peer), toward(r, peer)}

  defp toward({:peer, %{peer: p}, {:branch, _step, l, r}}, peer) do
    {a, b} = {toward(l, peer), toward(r, peer)}

    cond do
      p == peer -> {:branch, a, b}
      a == b -> a
      true -> flunk("a third role's choice reaches #{peer} in two ways")
    end
  end

  describe "participants" do
    test "two-phase commit: one participant per role, a peer and a label on every state" do
      book = "examples/two-phase-commit.muro" |> Load.file() |> elem(1) |> Prelude.for_emit()

      assert [{"two-phase-commit", {:ok, ir}}] =
               Session.choreographies(book, "two-phase-commit.muro")

      assert ir.roles == ["coordinator", "alice", "bob"]
      assert Enum.map(ir.participants, & &1.name) == ir.roles
      assert Enum.all?(ir.participants, &(&1.params == []))

      assert [%{chooser: "coordinator", labels: ["commit", "abort"], step: step}] = ir.choices

      assert step =~
               ~r/^two-phase-commit\.muro:\d+ choreography two-phase-commit: first coordinator chooses$/

      c = machine!(ir, "coordinator")

      assert Enum.map(c.states, &{&1.kind, &1.peer, &1.labels}) == [
               {:send, "alice", ["prepare"]},
               {:send, "bob", ["prepare"]},
               {:recv, "alice", ["vote"]},
               {:recv, "bob", ["vote"]},
               {:choose, :all, ["commit", "abort"]},
               {:send, "alice", ["commit"]},
               {:send, "bob", ["commit"]},
               {:send, "alice", ["abort"]},
               {:send, "bob", ["abort"]}
             ]

      a = machine!(ir, "alice")

      assert Enum.map(a.states, &{&1.label, &1.kind, &1.peer, &1.labels}) == [
               {"Recv1", :recv, "coordinator", ["prepare"]},
               {"Send1", :send, "coordinator", ["vote"]},
               {"Branch1", :branch, "coordinator", ["commit", "abort"]},
               {"Recv2", :recv, "coordinator", ["commit"]},
               {"Recv3", :recv, "coordinator", ["abort"]}
             ]

      assert hd(a.states).step =~ "first coordinator -> alice : prepare"
      assert Check.check_machine(a) == :ok
    end

    test "a choice of three arms nests to the right, and each nested split offers the rest" do
      ir = chor!(@shop)
      assert [%{chooser: "buyer", labels: ["buy", "haggle", "leave"]}] = ir.choices

      b = machine!(ir, "buyer")
      choose = Enum.filter(b.states, &(&1.kind == :choose))
      assert [%{labels: ["buy", "haggle", "leave"], right: {:at, id, []}}, inner] = choose
      assert inner.id == id
      assert inner.labels == ["haggle", "leave"]
      assert inner.peer == :all

      bank = machine!(ir, "bank")

      assert [%{kind: :branch, peer: "buyer", labels: ["buy", "haggle", "leave"]} | _] =
               bank.states

      assert Enum.map(bank.states, & &1.ty) |> Enum.member?({:rec, [{"x", :nat}, {"y", :nat}]})
    end

    test "a role that never interacts ends at once" do
      ir =
        chor!("""
        choreography lone
          roles a, b, c
          a -> b : hi
        """)

      assert %Machine{start: :done, states: []} = machine!(ir, "c")
    end

    test "seen from one peer, a participant is the pairwise projection" do
      checked =
        for {path, book, {:ok, ir}} <-
              examples() ++ [{"shop", parse!(@shop), {:ok, chor!(@shop)}}],
            chor =
              Enum.find(book, &match?(%{kind: :choreography, name: n} when n == ir.name, &1)),
            part <- ir.participants,
            peer <- ir.roles,
            peer != part.name do
          assert {:ok, want} = Muro.Choreo.project(chor.body, part.name, peer)
          assert toward(part.proto, peer) == want, "#{path} #{part.name} toward #{peer}"
          :ok
        end

      assert length(checked) >= 20
    end

    test "every choreography example lowers and checks" do
      results = examples()
      assert length(results) >= 3

      for {path, _book, result} <- results do
        assert {:ok, ir} = result, path
        assert Check.check_choreography(ir) == :ok

        for part <- ir.participants do
          assert {:ok, m} = Session.machine(part, prefix: "rust", jumps: :self), path
          assert Enum.all?(m.states, &(&1.peer != nil and is_list(&1.labels)))
        end
      end
    end

    test "a choreography that does not check has no participants" do
      book = parse!(File.read!("test/fixtures/choreo_untold.muro"))
      assert [{"untold", {:error, msg}}] = Session.choreographies(book, "untold.muro")
      assert msg =~ "branches commit and abort disagree"
    end
  end

  describe "plain sessions" do
    test "a session state has no peer and no labels" do
      assert {:ok, ir} =
               Session.lower(
                 parse!("session ping := recv Nat (choose end (send Nat end))\n"),
                 "t.muro",
                 []
               )

      assert {:ok, m} = Session.machine(hd(ir.sessions), prefix: "rust")
      assert Enum.all?(m.states, &(&1.peer == nil and &1.labels == nil))
    end
  end

  describe "check" do
    defp patch(%Machine{} = m, id, fun),
      do: %{m | states: Enum.map(m.states, fn st -> if st.id == id, do: fun.(st), else: st end)}

    defp refuses(result, text) do
      assert {:error, errors} = result
      assert Enum.any?(errors, &(&1 =~ text)), inspect(errors)
    end

    test "a peer and labels have the shape of their kind" do
      b = machine!(chor!(@shop), "buyer")
      assert Check.check_machine(b) == :ok

      refuses(
        Check.check_machine(patch(b, 0, &%{&1 | labels: ["ask", "again"]})),
        "a message has one label"
      )

      refuses(Check.check_machine(patch(b, 0, &%{&1 | peer: :all})), "send has peer :all")

      refuses(
        Check.check_machine(patch(b, 0, &%{&1 | labels: [:ask]})),
        "labels are not a list of strings"
      )

      refuses(Check.check_machine(patch(b, 2, &%{&1 | peer: "seller"})), "choose has peer")

      refuses(
        Check.check_machine(patch(b, 2, &%{&1 | labels: ["buy"]})),
        "a choice has two labels"
      )

      refuses(
        Check.check_machine(patch(b, 2, &%{&1 | labels: ["buy", "haggle", "quit"]})),
        "the nested choice does not offer haggle, quit"
      )

      refuses(
        Check.check_machine(patch(b, 2, &%{&1 | right: {:at, 3, []}})),
        "the right side of a choice of 3 is not a choose"
      )
    end

    test "a plain session kind takes no peer" do
      assert {:ok, ir} =
               Session.lower(parse!("session s := recv (b : Bit) on end end\n"), "t.muro", [])

      assert {:ok, m} = Session.machine(hd(ir.sessions), prefix: "rust")
      bad = patch(m, 0, &%{&1 | peer: "x", labels: ["l"]})
      refuses(Check.check_machine(bad), ":irecv takes no peer")
    end

    test "check_choreography names the roles, the choices, and the wrappers" do
      ir = chor!(@shop)
      assert Check.check_choreography(ir) == :ok

      refuses(
        Check.check_choreography(%{ir | roles: ["buyer", "buyer", "bank"]}),
        "duplicate role"
      )

      refuses(
        Check.check_choreography(%{ir | participants: Enum.reverse(ir.participants)}),
        "participants are not the roles in order"
      )

      [ch] = ir.choices

      refuses(
        Check.check_choreography(%{ir | choices: [%{ch | labels: ["buy"]}]}),
        "needs two string labels"
      )

      refuses(
        Check.check_choreography(%{ir | choices: [%{ch | chooser: "nobody"}]}),
        "chooser is not a role"
      )

      [p | rest] = ir.participants
      bad = %{p | proto: {:peer, %{peer: "seller", labels: ["x"]}, {:end, "s"}}}
      refuses(Check.check_choreography(%{ir | participants: [bad | rest]}), ":end takes no peer")
      assert Check.check_choreography(:nope) == {:error, ["not a choreography"]}
    end
  end
end
