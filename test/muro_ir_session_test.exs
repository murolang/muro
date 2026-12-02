defmodule Muro.IRSessionTest do
  use ExUnit.Case, async: true

  alias Muro.{Load, Prelude}
  alias Muro.IR.Session
  alias Muro.IR.Session.{Check, Machine}

  @examples "examples/**/*.muro" |> Path.wildcard() |> Enum.sort()

  # Every example with a session that the labelling pass accepts.
  defp session_books do
    for path <- @examples,
        File.read!(path) =~ ~r/^\s*session\s/m,
        {:ok, book} <- [Load.file(path)],
        book = Prelude.for_emit(book),
        {:ok, image} <- [Muro.Emit.Fsm.image(book, path, [])],
        do: {path, book, image}
  end

  defp parse!(src) do
    assert {:ok, book} = Muro.Parser.parse(src)
    Prelude.for_emit(book)
  end

  defp ir!(src) do
    assert {:ok, ir} = Session.lower(parse!(src), "t.muro", [])
    ir
  end

  defp rust_opts(ir) do
    [prefix: "rust", templates: Session.protocols(ir), duals: ir.duals]
  end

  defp go_opts, do: [prefix: "go", key: :step, jumps: :self, scrut: :raw, propagate: true]

  defp machine!(src, name) do
    ir = ir!(src)
    sess = Enum.find(ir.sessions, &(&1.name == name))
    assert {:ok, m} = Session.machine(sess, rust_opts(ir))
    m
  end

  @ping "session ping := recv Nat (send Nat end)\n"

  @rec """
  session echo := rec X. recv (b : Bit) on (recv Nat (send Nat X)) end
  """

  @bounded """
  session upto (n : Nat) := recv (k : Nat) {k ≤ n} (send Nat end)
  """

  describe "every session example" do
    test "lowers to a checked IR that is the labelled image" do
      books = session_books()
      assert length(books) >= 20

      for {path, book, image} <- books do
        assert {:ok, ir} = Session.lower(book, path, []), path
        assert Check.check(ir) == :ok, path
        assert ir.sessions == image.sessions
        assert ir.duals == image.duals
        assert ir.decls == image.decls
        assert ir.reprs == image.reprs
        assert ir.runs == image.runs
      end
    end

    test "every machine either checks or is refused with a backend reason" do
      results =
        for {path, book, _image} <- session_books(),
            {:ok, ir} = Session.lower(book, path, []),
            sess <- ir.sessions,
            opts <- [rust_opts(ir), go_opts()] do
          lowered = Session.lower_machine(sess, opts)

          if lowered.errors == [] and lowered.start_error == nil do
            assert Check.check_machine(lowered.machine) == :ok, "#{path} #{sess.name}"
            :ok
          else
            for {reason, msg} <- lowered.errors do
              assert reason in [:unsupported_protocol, :dual_jump, :run_case, :payload]
              refute msg =~ "session IR"
            end

            :refused
          end
        end

      assert Enum.count(results, &(&1 == :ok)) >= 40
    end
  end

  describe "machines" do
    test "a ping is two states that end" do
      m = machine!(@ping, "ping")
      assert m.start == {:at, 0}
      assert [%{label: "Recv1", dir: :recv, dest: {:at, 1, []}}, s1] = m.states
      assert %{label: "Send1", dir: :send, dest: {:done, []}} = s1
      assert Session.back_edges(m) == []
    end

    test "a recursion has a back-edge to its head" do
      m = machine!(@rec, "echo")
      assert m.start == {:at, 0}
      assert {2, 0} in Session.back_edges(m)
      assert Enum.map(m.states, & &1.kind) == [:irecv, :recv, :send]
    end

    test "a bound reads a parameter" do
      m = machine!(@bounded, "upto")
      assert [%{kind: :erecv, bound: bound} | _] = m.states
      assert bound != nil
      assert Check.check_machine(m) == :ok
    end

    test "a dual jump is followed with templates and refused under self jumps" do
      ping = {:recv, "r", :nat, {:end, "e"}}
      dual = {:send, "r", :nat, {:end, "e"}}

      sess = %{
        name: "again",
        params: [],
        proto: {:send, "a", :nat, {:sjump, {:dual, "ping"}, []}}
      }

      assert {:ok, m} =
               Session.machine(sess,
                 prefix: "rust",
                 templates: %{"ping" => {[], ping}},
                 duals: %{"ping" => {[], dual}}
               )

      assert [%{kind: :send, dest: {:at, 1, [{[], []}]}}, %{kind: :send, dest: {:done, []}}] =
               m.states

      lowered = Session.lower_machine(sess, go_opts())
      assert lowered.errors == [{:dual_jump, "go: dual jump"}]
      assert lowered.start_error == "go: dual jump"
      assert {:error, "go: dual jump"} = Session.machine(sess, go_opts())
    end

    test "a payload hook runs before the state is allocated and can refuse" do
      sess = %{name: "s", params: [], proto: {:send, "a", :nat, {:recv, "b", :bit, {:end, "e"}}}}

      lowered =
        Session.lower_machine(sess,
          user: [],
          on_payload: fn ty, seen -> {:ok, ty, seen ++ [ty]} end
        )

      assert lowered.user == [:nat, :bit]
      assert lowered.machine.notes == %{0 => :nat, 1 => :bit}

      refused =
        Session.lower_machine(sess, prefix: "x", on_payload: fn _, _ -> {:error, "x: no"} end)

      assert refused.errors == [{:payload, "x: no"}]
      assert refused.start_error == "x: no"
      assert refused.machine.states == []
    end

    test "an unknown node is an unsupported protocol" do
      sess = %{name: "s", params: [], proto: {:send, "a", :nat, {:what}}}
      assert {:error, "rust: unsupported protocol"} = Session.machine(sess, prefix: "rust")

      lowered = Session.lower_machine(sess, prefix: "rust")
      assert [{:unsupported_protocol, _}] = lowered.errors
    end

    test "a case on a run is refused, a named case keeps its arms" do
      run = %{name: "s", params: [], proto: {:case, {:run, "f", []}, [{"a", {:end, "e"}}]}}
      assert {:error, "rust: run case"} = Session.machine(run, prefix: "rust")

      named =
        %{
          name: "s",
          params: ["n"],
          proto:
            {:case, {:name, "n"}, [{:zero, {:end, "e"}}, {:suc, {:send, "a", :nat, {:end, "e"}}}]}
        }

      assert {:ok, m} = Session.machine(named, prefix: "rust")
      assert {:case, "n", [{"zero", {:done, []}}, {"suc", {:at, 0, []}}], []} = m.entry
      assert m.start == :stuck
    end

    test "step keys share a state between two nodes with one label" do
      proto = {:choose, "c", {:send, "a", :nat, {:end, "e"}}, {:send, "a", :bit, {:end, "e"}}}
      sess = %{name: "s", params: [], proto: proto}
      assert {:ok, by_node} = Session.machine(sess, key: :node)
      assert {:ok, by_step} = Session.machine(sess, key: :step)
      assert length(by_node.states) == 3
      assert length(by_step.states) == 2
    end
  end

  describe "Check.check_machine/1 refuses" do
    setup do
      %{m: machine!(@ping, "ping"), r: machine!(@rec, "echo"), b: machine!(@bounded, "upto")}
    end

    defp refuses(m, pattern) do
      assert {:error, errors} = Check.check_machine(m)
      assert Enum.any?(errors, &(&1 =~ pattern)), inspect(errors)
    end

    defp put_state(m, id, fun) do
      %{m | states: Enum.map(m.states, fn st -> if st.id == id, do: fun.(st), else: st end)}
    end

    test "a dangling state target", %{m: m} do
      refuses(put_state(m, 0, &%{&1 | dest: {:at, 7, []}}), "targets missing state 7")
    end

    test "a missing entry state", %{m: m} do
      refuses(%{m | entry: {:at, 9, []}, start: {:at, 9}}, "entry targets missing state 9")
    end

    test "a start that is not the entry", %{m: m} do
      refuses(%{m | start: :done}, "is not the entry")
    end

    test "duplicate state ids", %{m: m} do
      [a, b] = m.states
      refuses(%{m | states: [a, %{b | id: 0}]}, "duplicate state id 0")
    end

    test "state ids out of order", %{m: m} do
      [a, b] = m.states
      refuses(%{m | states: [%{a | id: 1}, %{b | id: 0}]}, "are not 0..1 in order")
    end

    test "a duplicate or miscounted label", %{m: m} do
      refuses(put_state(m, 1, &%{&1 | label: "Recv1"}), "duplicate label")
      refuses(put_state(m, 1, &%{&1 | label: "Send2"}), "is not Send1")
    end

    test "a bound that reads an unknown name", %{b: b} do
      refuses(put_state(b, 0, &%{&1 | bound: {:var, "ghost"}}), "bound reads unknown name ghost")
    end

    test "a bound on a kind that has none", %{m: m} do
      refuses(put_state(m, 0, &%{&1 | bound: {:lit, 1}}), "has no bound")
    end

    test "a binder the kind does not have, or a missing one", %{m: m, r: r} do
      refuses(put_state(m, 0, &%{&1 | binder: "x"}), "binds nothing")
      refuses(put_state(r, 0, &%{&1 | binder: nil}), "needs a binder")
    end

    test "a wrong direction or kind", %{m: m} do
      refuses(put_state(m, 0, &%{&1 | dir: :send}), "direction")
      refuses(put_state(m, 0, &%{&1 | kind: :shout}), "is not an action")
    end

    test "a payload state with two continuations", %{m: m} do
      refuses(
        put_state(m, 0, &%{&1 | left: {:done, []}, right: {:done, []}}),
        "needs one continuation"
      )
    end

    test "a split state with one continuation", %{r: r} do
      refuses(put_state(r, 0, &%{&1 | left: nil}), "needs two continuations")
    end

    test "a refused transition", %{m: m} do
      refuses(put_state(m, 1, &%{&1 | dest: {:error, "no"}}), "is refused (no)")
    end

    test "an unreachable state", %{m: m} do
      refuses(put_state(m, 0, &%{&1 | dest: {:done, []}}), "state 1 is unreachable")
    end

    test "a malformed jump", %{m: m} do
      refuses(put_state(m, 1, &%{&1 | dest: {:done, [:nope]}}), "jump :nope")
    end

    test "a case with a duplicate tag or an unknown scrutinee", %{m: m} do
      dup = {:case, "ghost", [{"a", {:done, []}}, {"a", {:done, []}}], []}
      bad = put_state(m, 1, &%{&1 | dest: dup})
      refuses(bad, "case tag \"a\"")
      refuses(bad, "case reads unknown name ghost")
      refuses(put_state(m, 1, &%{&1 | dest: {:case, nil, [], []}}), "case with no arm")
    end

    test "something that is not a machine" do
      assert {:error, ["not a session machine"]} = Check.check_machine(%{})
      assert :ok = Check.check_machine(%Machine{})
    end
  end

  describe "Check.check/1 refuses" do
    setup do
      %{ir: ir!(@ping <> "session back := dual ping\n")}
    end

    defp put_proto(ir, name, proto) do
      %{
        ir
        | sessions:
            Enum.map(ir.sessions, &if(&1.name == name, do: %{&1 | proto: proto}, else: &1))
      }
    end

    defp book_refuses(ir, pattern) do
      assert {:error, errors} = Check.check(ir)
      assert Enum.any?(errors, &(&1 =~ pattern)), inspect(errors)
    end

    test "a dangling recursion variable", %{ir: ir} do
      book_refuses(
        put_proto(ir, "ping", {:send, "s", :nat, {:svar, "X"}}),
        "dangling recursion variable X"
      )
    end

    test "a jump to an unknown session", %{ir: ir} do
      book_refuses(put_proto(ir, "ping", {:sjump, "ghost", []}), "jump to unknown session")

      book_refuses(
        put_proto(ir, "ping", {:sjump, {:dual, "ghost"}, []}),
        "jump to unknown session"
      )
    end

    test "a duplicate session", %{ir: ir} do
      book_refuses(%{ir | sessions: ir.sessions ++ [hd(ir.sessions)]}, "duplicate session")
    end

    test "a step that is not a string", %{ir: ir} do
      book_refuses(put_proto(ir, "ping", {:send, :s, :nat, {:end, "e"}}), "is not a string")
    end

    test "a case with no arm or a tag twice", %{ir: ir} do
      book_refuses(put_proto(ir, "ping", {:case, {:name, "n"}, []}), "case with no arm")

      twice = {:case, {:name, "n"}, [{"a", {:end, "e"}}, {"a", {:end, "e"}}]}
      book_refuses(put_proto(ir, "ping", twice), "case tag")
    end

    test "a duplicate parameter and an ill-formed node", %{ir: ir} do
      ir2 = %{ir | sessions: Enum.map(ir.sessions, &%{&1 | params: ["n", "n"]})}
      book_refuses(ir2, "duplicate parameter")
      book_refuses(put_proto(ir, "ping", {:wat}), "ill-formed node")
    end

    test "an ill-formed dual template", %{ir: ir} do
      book_refuses(%{ir | duals: %{"ping" => :broken}}, "ill-formed template")
    end

    test "lowering reports a broken image as a session IR refusal", %{ir: ir} do
      image = Map.from_struct(ir) |> Map.put(:sessions, ir.sessions ++ [hd(ir.sessions)])
      assert {:error, "session IR: duplicate session" <> _} = Session.from_image(image)
    end
  end

  describe "backends read the IR" do
    test "the C and JavaScript template tables are the IR's" do
      ir = ir!(@ping <> "session back := dual ping\n")
      ir = %{ir | duals: %{"ping" => {[], {:end, "e"}}}}
      templates = Session.templates(ir)
      assert Map.has_key?(templates, {:sess, "ping"})
      assert Map.has_key?(templates, {:sess, "back"})
      assert templates[{:dual, "ping"}].file == templates[{:sess, "ping"}].file
      assert templates[{:dual, "ping"}].end_step == templates[{:sess, "ping"}].end_step
      assert Session.protocols(ir)["ping"] == {[], hd(ir.sessions).proto}
      assert Session.end_steps(ir)["ping"] == hd(ir.sessions).end_step
    end

    test "the Rust machine is the IR machine" do
      src = @rec <> @ping
      book = parse!(src)
      out = Muro.Emit.Rust.Session.render(book, "t")
      assert out =~ "pub mod muro__sessions"

      ir = ir!(src)

      for sess <- ir.sessions do
        assert {:ok, m} = Session.machine(sess, rust_opts(ir))
        for st <- m.states, do: assert(out =~ st.label)
      end
    end

    test "the Go states are the IR states with index-only jumps" do
      alias Muro.Emit.Go.Match

      ctx = %{decls: %{}, reprs: [], match: Match.empty(), marked: false, fails: %{}}
      proto = {:send, "s", :nat, {:sjump, "s", [{:var, "n"}]}}

      assert {:ok, image} =
               Muro.Emit.Go.Session.compile(%{name: "s"}, %{params: ["n"], proto: proto}, ctx)

      assert {:ok, m} = Session.machine(%{name: "s", params: ["n"], proto: proto}, go_opts())
      assert [%{dest: {:at, 0, [{["n"], [{:var, "n"}]}]}}] = m.states
      assert [%{dest: {:at, 0, [[{:var, "n"}]]}, match: {_, _}, fail: nil}] = image.states
      assert image.start == {:state, 0}
    end

    test "a book with no session has no IR" do
      assert {:error, msg} = Session.lower(parse!("def x : run Nat := 0\n"), "t.muro", [])
      assert msg =~ "has no session to emit"
    end
  end
end
