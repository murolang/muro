defmodule Muro.IRSessionTest do
  use ExUnit.Case, async: true

  # Loading every session example exceeds the default 60s budget when the
  # suite runs in parallel.
  @moduletag timeout: 300_000

  alias Muro.{Load, Parser, Prelude}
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

  defp v_opts(ir) do
    [
      prefix: "v",
      jumps: :templates,
      key: :node,
      scrut: :named,
      templates: Session.protocols(ir),
      duals: ir.duals
    ]
  end

  defp asm_opts(ir) do
    [
      prefix: "asm",
      scrut: :run,
      templates: Session.protocols(ir),
      duals: ir.duals
    ]
  end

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

  @sib """
  session sib := rec Y. choose (rec Y. send Nat Y) (recv Bit Y)
  """

  @shadow """
  session shadow := rec Z. rec Y. choose (recv Bit Y) (rec Y. send Nat Z)
  """

  @arms """
  session arms := rec Y. recv (b : Bit) (case b
    | b0 => rec Y. send Nat Y
    | b1 => recv Nat Y)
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

    test "a rec in one arm does not rebind the other arm" do
      # The left arm's `Y` is the inner send. The right arm's `Y` is
      # the outer choice. Before the lander restored `recs` per arm,
      # the recv jumped to the send.
      m = machine!(@sib, "sib")
      assert [choose, send, recv] = m.states
      assert choose.kind == :choose
      assert %{kind: :send, dest: {:at, send_id, []}} = send
      assert send.id == send_id
      assert %{kind: :recv, dest: {:at, choose_id, []}} = recv
      assert choose.id == choose_id
      assert {recv.id, choose.id} in Session.back_edges(m)
      refute {recv.id, send.id} in Session.back_edges(m)

      sh = machine!(@shadow, "shadow")
      assert [ch, recv2, send2] = sh.states
      assert ch.kind == :choose and recv2.kind == :recv and send2.kind == :send
      assert recv2.dest == {:at, ch.id, []}
      assert send2.dest == {:at, ch.id, []}

      ir = ir!(@sib)
      sess = Enum.find(ir.sessions, &(&1.name == "sib"))

      for opts <- [rust_opts(ir), go_opts(), v_opts(ir), asm_opts(ir)] do
        assert {:ok, lowered} = Session.machine(sess, opts)
        recv = Enum.find(lowered.states, &(&1.kind == :recv))
        choose = Enum.find(lowered.states, &(&1.kind == :choose))
        assert recv.dest == {:at, choose.id, []}
      end

      {:ok, book} = Parser.parse(@sib)
      {:ok, %{nodes: nodes}} = Muro.Emit.C.Session.positions(Prelude.for_emit(book), "t.muro")

      recv_pos =
        Enum.find(nodes, fn {_id, node} ->
          node.session == "sib" and String.contains?(node.step, "recv Bit")
        end)

      assert {_id, %{recs: recs}} = recv_pos
      assert match?({:choose, _, _, _}, recs[:Y])
    end

    test "a rec in one case arm does not rebind the next arm" do
      # `recv (b : Bit)` is a dependent receive. The `b0` arm rebinds
      # `Y` to the send. The `b1` arm's `Y` is that receive. Before
      # each arm restored `recs`, the second receive jumped to the send.
      m = machine!(@arms, "arms")
      assert [outer, send, inner] = m.states
      assert outer.kind == :drecv
      assert %{kind: :send, dest: {:at, send_id, []}} = send
      assert send.id == send_id
      assert %{kind: :recv, dest: {:at, outer_id, []}} = inner
      assert outer.id == outer_id

      assert outer.dest ==
               {:case, "b", [{"b0", {:at, send.id, []}}, {"b1", {:at, inner.id, []}}], []}

      refute inner.dest == {:at, send.id, []}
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

      # The same session under the Go widen path (`jumps: :templates`,
      # `key: :node`) is a checked machine, like the Rust lowering.
      opts =
        Keyword.merge(go_opts(),
          jumps: :templates,
          key: :node,
          templates: %{"ping" => {[], ping}},
          duals: %{"ping" => {[], dual}}
        )

      assert {:ok, widened} = Session.machine(sess, opts)
      assert Check.check_machine(widened) == :ok

      assert [
               %{kind: :send, dest: {:at, 1, [{[], []}]}},
               %{kind: :send, dest: {:done, []}}
             ] = widened.states
    end

    test "Go templates follow a jump to another session" do
      ping = {:recv, "r", :nat, {:end, "e"}}

      sess = %{
        name: "from",
        params: [],
        proto: {:send, "a", :nat, {:sjump, "ping", []}}
      }

      assert {:error, "go: unsupported protocol"} = Session.machine(sess, go_opts())

      opts =
        Keyword.merge(go_opts(),
          jumps: :templates,
          key: :node,
          templates: %{"ping" => {[], ping}},
          duals: %{}
        )

      assert {:ok, m} = Session.machine(sess, opts)
      assert Check.check_machine(m) == :ok

      assert [
               %{kind: :send, dest: {:at, 1, [{[], []}]}},
               %{kind: :recv, dest: {:done, []}}
             ] = m.states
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

    test "Go :run keeps a single-argument run case and still refuses several fields" do
      sess = %{
        name: "gate",
        params: [],
        proto:
          {:drecv, "r", "m", :nat,
           {:case, {:run, "late", "m"}, [{"true", {:end, "e"}}, {"false", {:end, "e"}}]}}
      }

      assert {:error, "go: run case"} = Session.machine(sess, go_opts())

      assert {:ok, m} = Session.machine(sess, Keyword.merge(go_opts(), scrut: :run))
      assert Check.check_machine(m) == :ok
      assert [%{kind: :drecv, dest: dest}] = m.states

      assert {:case, {:run, "late", "m"}, [{"true", {:done, []}}, {"false", {:done, []}}], []} =
               dest

      many = %{
        name: "gate",
        params: [],
        proto:
          {:drecv, "r", "m", :nat, {:case, {:run, "late", "m", ["x"]}, [{"true", {:end, "e"}}]}}
      }

      assert {:error, "go: run case"} =
               Session.machine(many, Keyword.merge(go_opts(), scrut: :run))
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

    test "a bound cannot read a binder of a later state" do
      st0 = %{
        id: 0,
        label: "Recv1",
        kind: :erecv,
        dir: :recv,
        step: "s0",
        ty: :nat,
        binder: "k",
        bound: {:var, "x"},
        dest: {:at, 1, []},
        left: nil,
        right: nil
      }

      st1 = %{
        id: 1,
        label: "Recv2",
        kind: :drecv,
        dir: :recv,
        step: "s1",
        ty: :nat,
        binder: "x",
        bound: nil,
        dest: {:done, []},
        left: nil,
        right: nil
      }

      m = %Machine{
        name: "s",
        params: [],
        start: {:at, 0},
        entry: {:at, 0, []},
        states: [st0, st1]
      }

      refuses(m, "bound reads unknown name x")
    end

    test "a bound cannot read a binder of an unreachable state" do
      st0 = %{
        id: 0,
        label: "Recv1",
        kind: :erecv,
        dir: :recv,
        step: "s0",
        ty: :nat,
        binder: "k",
        bound: {:var, "x"},
        dest: {:done, []},
        left: nil,
        right: nil
      }

      st1 = %{
        id: 1,
        label: "Recv2",
        kind: :drecv,
        dir: :recv,
        step: "s1",
        ty: :nat,
        binder: "x",
        bound: nil,
        dest: {:done, []},
        left: nil,
        right: nil
      }

      m = %Machine{
        name: "s",
        params: [],
        start: {:at, 0},
        entry: {:at, 0, []},
        states: [st0, st1]
      }

      refuses(m, "bound reads unknown name x")
      refuses(m, "state 1 is unreachable")
    end

    test "a raw case scrutinee {:name, name} is checked in scope" do
      ghost = %Machine{
        name: "s",
        params: [],
        start: :stuck,
        entry: {:case, {:name, "ghost"}, [{"a", {:done, []}}], []},
        states: []
      }

      refuses(ghost, "case reads unknown name ghost")

      st0 = %{
        id: 0,
        label: "Recv1",
        kind: :drecv,
        dir: :recv,
        step: "s0",
        ty: :nat,
        binder: "f",
        bound: nil,
        dest: {:case, {:name, "f"}, [{"a", {:done, []}}], []},
        left: nil,
        right: nil
      }

      ok = %Machine{
        name: "s",
        params: [],
        start: {:at, 0},
        entry: {:at, 0, []},
        states: [st0]
      }

      assert Check.check_machine(ok) == :ok
    end

    test "a case scrutinee is checked after a jump rebinds" do
      ok = %Machine{
        name: "s",
        params: [],
        start: :stuck,
        entry: {:case, "n", [{"z", {:done, []}}], [{["n"], []}]},
        states: []
      }

      assert Check.check_machine(ok) == :ok

      lost = %Machine{
        name: "s",
        params: ["n"],
        start: :stuck,
        entry: {:case, "n", [{"z", {:done, []}}], [{["m"], []}]},
        states: []
      }

      refuses(lost, "case reads unknown name n")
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

    test "a non-map session is refused, not raised" do
      assert {:error, errors} = Check.check(%Session{sessions: [:nope], duals: %{}})
      assert Enum.any?(errors, &(&1 =~ "is not a session")), inspect(errors)
    end

    test "lowering reports a broken image as a session IR refusal", %{ir: ir} do
      image = Map.from_struct(ir) |> Map.put(:sessions, ir.sessions ++ [hd(ir.sessions)])
      assert {:error, "session IR: duplicate session" <> _} = Session.from_image(image)
    end
  end

  @backend_book """
  session ping := recv Nat (send Nat end)
  session echo := rec X. recv (b : Bit) on (recv Nat (send Nat X)) end
  session upto (n : Nat) := recv (k : Nat) {k ≤ n} (send Nat end)
  data Frame : Type where
    bytes : Frame
    trailers : Frame
    headers : Frame
  session hear := recv (f : Frame) case f | bytes => hear | trailers => end | headers => end
  """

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

    test "Rust emitted steps, branches, bounds, back-edges, and refusals follow the machine" do
      book = parse!(@backend_book)
      out = Muro.Emit.Rust.Session.render(book, "t")
      ir = ir!(@backend_book)

      ping = Enum.find(ir.sessions, &(&1.name == "ping"))
      assert {:ok, m} = Session.machine(ping, rust_opts(ir))
      assert m.start == {:at, 0}

      assert [%{label: "Recv1", dest: {:at, 1, []}}, %{label: "Send1", dest: {:done, []}}] =
               m.states

      assert out =~ "pub fn start() -> PingRecv1"
      assert out =~ "pub fn recv(self, value: &u64) -> PingSend1"
      assert out =~ "pub fn send(self, value: &u64) -> PingDone"

      echo = Enum.find(ir.sessions, &(&1.name == "echo"))
      assert {:ok, em} = Session.machine(echo, rust_opts(ir))
      assert Session.back_edges(em) == [{2, 0}]

      assert [
               %{label: "RecvBit1", left: {:at, 1, []}, right: {:done, []}},
               _,
               %{dest: {:at, 0, []}}
             ] =
               em.states

      assert out =~ "pub fn start() -> EchoRecvBit1"
      assert out =~ "pub fn recv(self, bit: Bit) -> EchoRecvBit1Next"
      assert out =~ "Bit::B0 =>"
      assert out =~ "Bit::B1 =>"
      assert out =~ "pub fn recv(self, value: &u64) -> EchoSend1"
      assert out =~ "pub fn send(self, value: &u64) -> EchoRecvBit1"

      upto = Enum.find(ir.sessions, &(&1.name == "upto"))
      assert {:ok, um} = Session.machine(upto, rust_opts(ir))
      assert [%{kind: :erecv, bound: bound, dest: {:at, 1, []}} | _] = um.states
      assert bound == {:var, :n} or bound == {:var, "n"}
      assert out =~ "pub fn start(n: u64) -> UptoRecv1"
      assert out =~ "Refusal::Bound"

      assert out =~
               "pub fn recv(self, value: &u64) -> ::core::result::Result<UptoSend1, Refused<Self>>"

      hear = Enum.find(ir.sessions, &(&1.name == "hear"))
      assert {:ok, hm} = Session.machine(hear, rust_opts(ir))
      assert [%{binder: "f", dest: {:case, "f", arms, []}}] = hm.states
      assert Enum.map(arms, &elem(&1, 0)) == ["bytes", "trailers", "headers"]
      assert out =~ "pub fn recv(self, value: &Frame) -> HearRecv1Next"
      assert out =~ "Frame::Bytes =>"
      assert out =~ "Frame::Trailers =>"
      assert out =~ "Frame::Headers =>"

      omitted =
        Muro.Emit.Rust.Session.render(parse!(File.read!("examples/field-choice.muro")), "t")

      assert omitted =~ "// session gate is not emitted: rust: run case"
    end

    test "Go emitted states, jumps, bounds, cases, and back-edges follow the machine" do
      alias Muro.Emit.Go.Match

      ctx = %{decls: %{}, reprs: [], match: Match.empty(), marked: false, fails: %{}}
      proto = {:send, "s", :nat, {:sjump, "s", [{:var, "n"}]}}

      assert {:ok, image} =
               Muro.Emit.Go.Session.compile(%{name: "s"}, %{params: ["n"], proto: proto}, ctx)

      assert {:ok, m} = Session.machine(%{name: "s", params: ["n"], proto: proto}, go_opts())
      assert [%{dest: {:at, 0, [{["n"], [{:var, "n"}]}]}}] = m.states

      assert [%{dest: {:at, 0, [{["n"], [{:var, "n"}]}]}, match: {_, _}, fail: nil}] =
               image.states

      assert image.start == {:state, 0}

      book = parse!(@backend_book)
      ir = ir!(@backend_book)

      ctx = %{
        decls: Muro.Session.payload_decls(book),
        reprs: [],
        match: Match.empty(),
        marked: false,
        fails: %{}
      }

      for sess <- ir.sessions do
        entry = %{params: sess.params, proto: sess.proto}

        case Muro.Emit.Go.Session.compile(%{name: sess.name}, entry, ctx) do
          {:ok, img} ->
            assert {:ok, machine} = Session.machine(sess, go_opts())
            assert img.start == go_start(machine.start)
            assert length(img.states) == length(machine.states)

            for {st, gst} <- Enum.zip(machine.states, img.states) do
              assert gst.id == st.id
              assert gst.kind == st.kind
              assert gst.binder == st.binder
              assert gst.bound == st.bound
              assert gst.dest == go_dest(st.dest)
              assert gst.left == go_dest(st.left)
              assert gst.right == go_dest(st.right)
            end

          {:error, msg} ->
            lowered = Session.lower_machine(sess, go_opts())
            assert lowered.start_error == msg or Enum.any?(lowered.errors, &(elem(&1, 1) == msg))
        end
      end

      echo = Enum.find(ir.sessions, &(&1.name == "echo"))
      assert {:ok, em} = Session.machine(echo, go_opts())
      assert Session.back_edges(em) == [{2, 0}]
      assert {:ok, eimg} = Muro.Emit.Go.Session.compile(%{name: "echo"}, echo, ctx)
      assert List.last(eimg.states).dest == {:at, 0, []}

      hear = Enum.find(ir.sessions, &(&1.name == "hear"))
      assert {:ok, himg} = Muro.Emit.Go.Session.compile(%{name: "hear"}, hear, ctx)
      assert {:case, {:name, :f}, arms, []} = hd(himg.states).dest
      assert Enum.map(arms, &elem(&1, 0)) == ["bytes", "trailers", "headers"]
    end

    test "C and JavaScript emitted text follows the checked IR" do
      book = parse!(@backend_book)
      ir = ir!(@backend_book)
      nm = %{ctors: %{}, structs: %{}, atoms: %{}, taken: MapSet.new()}

      assert {:ok, header, source} =
               Muro.Emit.C.Session.fragments(book, "t.muro", nm, [], stem: "t")

      ctext = header <> source

      for sess <- ir.sessions do
        assert ctext =~ sess.name
        assert {:ok, m} = Session.machine(sess, rust_opts(ir))

        for st <- m.states do
          assert ctext =~ st.step
        end
      end

      assert {:ok, js, _dts} = Muro.Emit.JS.render(book, "t", path: "t.muro")

      for sess <- ir.sessions do
        n = length(sess.params)
        word = if n == 1, do: "argument", else: "arguments"
        assert js =~ "export const #{sess.name} ="
        assert js =~ "session #{sess.name}: init requires #{n} nat #{word}"
        assert js =~ sess.end_step

        for st <- Session.machine(sess, rust_opts(ir)) |> then(fn {:ok, m} -> m.states end) do
          assert js =~ st.step
        end
      end

      assert js =~ "s(\"upto\")"
      assert js =~ "a(\"erecv\")"
      assert js =~ "a(\"irecv\")"
    end

    test "a book with no session has no IR" do
      assert {:error, msg} = Session.lower(parse!("def x : run Nat := 0\n"), "t.muro", [])
      assert msg =~ "has no session to emit"
    end
  end

  defp go_start({:at, id}), do: {:state, id}
  defp go_start(:done), do: :done
  defp go_start(:stuck), do: :stuck

  defp go_dest(nil), do: nil
  defp go_dest({:at, id, jumps}), do: {:at, id, go_jump_image(jumps)}
  defp go_dest({tag, jumps}) when tag in [:done, :stuck], do: {tag, go_jump_image(jumps)}

  defp go_dest({:case, scrut, arms, jumps}),
    do: {:case, scrut, Enum.map(arms, fn {tag, d} -> {tag, go_dest(d)} end), go_jump_image(jumps)}

  defp go_jump_image(jumps) do
    Enum.map(jumps, fn {params, args} -> {Enum.map(params, &to_string/1), args} end)
  end
end
