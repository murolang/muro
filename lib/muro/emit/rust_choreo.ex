defmodule Muro.Emit.Rust.Choreo do
  @moduledoc """
  Choreography participants for the Rust backend.

  `Muro.IR.Session.choreographies/2` projects each choreography that
  checks onto every role, and `Muro.IR.Session.machine/2` lowers each
  role to its states, the same lowering the session machines read. Each
  resting position of a participant is its own Rust type. A step
  consumes the state and returns the next one, so a state that was
  already stepped cannot be stepped again. A step whose payload type
  states a bound or a length the value may miss returns `Result`; the
  refusal hands the unchanged state back.

  The machines live in `pub mod muro__choreographies`, beside
  `pub mod muro__sessions`. Every name in that module is flat: the
  roles of choreography `c` are the enum `CRole`, its choices are
  `CChoice1`, `CChoice2`, …, in written order, and role `r` is the
  enum `CR` with one state type per resting position, `CRSend1`,
  `CRRecv1`, `CRChoose1`, `CRBranch1`, and `CRDone`. A module per
  choreography, and one per role inside it, re-export those names
  short: `c::Role`, `c::Choice1`, `c::r::Send1`. Payload types are the
  ones `muro__sessions` writes, written again in this module.

  A choice of more than two arms is one state with one method per arm.
  A nested split of the lowered machine is not a type. A state is
  `Send`, `Sync`, and `'static`, is not `Clone`, and the module has no
  `unsafe`.

  A choreography the module cannot represent is omitted with a comment
  that names the reason. The runs of the book are emitted either way.
  """

  alias Muro.Emit.Name
  alias Muro.Emit.Rust.Session, as: RS
  alias Muro.IR.Session, as: IRSession

  @keywords ~w(
    as async await break const continue crate dyn else enum extern false
    fn for if impl in let loop match mod move mut pub ref return self Self
    static struct super trait true type unsafe use where while abstract
    become box do final macro override priv typeof unsized virtual yield try
    gen union
  )

  # Methods every state may define, so an arm label cannot take one.
  @methods ~w(send recv choose branch finish)

  @must_state "a choreography state is a step the participant still owes"
  @must_end "a finished participant is closed with finish()"

  @doc """
  The `muro__choreographies` module for `book`, or `""` when the book has
  no choreography. `stem` names the book in step labels.
  """
  def render(book, stem) when is_list(book) and is_binary(stem) do
    case IRSession.choreographies(book, stem <> ".muro") do
      [] -> ""
      chors -> build(chors, book, stem)
    end
  end

  defp build(chors, book, stem) do
    ctx = %{decls: book |> Muro.Emit.QuotientRaw.prune(funs: []) |> Muro.Session.payload_decls()}
    reg0 = %{data: [], records: [], vars: MapSet.new()}

    {kept, omitted, reg} =
      Enum.reduce(chors, {[], [], reg0}, fn {name, result}, {kept, om, reg} ->
        with {:ok, ir} <- result,
             {:ok, c} <- compile(ir),
             {:ok, reg} <- register(c, ctx, reg) do
          {kept ++ [c], om, reg}
        else
          {:error, why} -> {kept, om ++ [{name, why}], reg}
        end
      end)

    comments = Enum.map_join(omitted, "\n", fn {n, why} -> omit_line(n, why) end)

    if kept == [] do
      comments
    else
      body = module(kept, reg, ctx, stem)
      if comments == "", do: body, else: comments <> "\n\n" <> body
    end
  end

  defp omit_line(name, why) do
    "// choreography #{RS.one_line(name)} is not emitted: #{RS.one_line(why)}"
  end

  # ---------------------------------------------------------------------
  # Lowering. One machine per role, from the participant's protocol.
  # ---------------------------------------------------------------------

  defp compile(ir) do
    Enum.reduce_while(ir.participants, {:ok, []}, fn part, {:ok, acc} ->
      case IRSession.machine(part, prefix: "rust", jumps: :self) do
        {:ok, m} -> {:cont, {:ok, acc ++ [participant(part.name, m)]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, parts} -> {:ok, %{ir: ir, parts: parts}}
      err -> err
    end
  end

  # The states a participant rests in. The right side of a choice of
  # more than two arms is a nested split, and it is not a resting
  # position: the arm is picked in one step.
  defp participant(role, m) do
    by_id = Map.new(m.states, &{&1.id, &1})

    inner =
      for st <- m.states,
          st.kind in [:choose, :branch],
          length(st.labels) > 2,
          {:at, id, []} <- [st.right],
          into: MapSet.new(),
          do: id

    %{
      role: role,
      start: m.start,
      states: Enum.reject(m.states, &MapSet.member?(inner, &1.id)),
      by_id: by_id
    }
  end

  # The arms of a choice: `{label, transition}` in written order.
  defp arms(%{labels: [l, m], left: left, right: right}, _by_id), do: [{l, left}, {m, right}]

  defp arms(%{labels: [l | _], left: left, right: {:at, id, []}}, by_id),
    do: [{l, left} | arms(Map.fetch!(by_id, id), by_id)]

  # ---------------------------------------------------------------------
  # Payload types, registered once for the module. A choreography's
  # payloads bind no name, so an index that reads one is refused.
  # ---------------------------------------------------------------------

  defp register(c, ctx, reg) do
    tys =
      for p <- c.parts, st <- p.states, st.kind in [:send, :recv], do: st.ty

    if Enum.any?(tys, &free_index?/1) do
      {:error, "rust: unsupported index"}
    else
      RS.register_payloads(tys, ctx, reg)
    end
  end

  defp free_index?({:vec, e, ix}), do: ix_free?(ix) or free_index?(e)
  defp free_index?({:pair, a, b}), do: free_index?(a) or free_index?(b)

  defp free_index?({:rec, fs}) when is_list(fs),
    do: Enum.any?(fs, fn {_, t} -> free_index?(t) end)

  defp free_index?({:dat, _, ts}) when is_list(ts), do: Enum.any?(ts, &free_index?/1)
  defp free_index?(_), do: false

  defp ix_free?({:lit, _}), do: false
  defp ix_free?({:suc, i}), do: ix_free?(i)
  defp ix_free?(_), do: true

  # ---------------------------------------------------------------------
  # Names. The flat names share the module's namespace with the payload
  # types, which are claimed first. Each re-export module has its own.
  # ---------------------------------------------------------------------

  @doc false
  def snake(source) when is_binary(source) do
    parts =
      source
      |> String.split(~r/[^0-9A-Za-z]+/, trim: true)
      |> Enum.map(&String.downcase/1)

    base = if parts == [], do: "x", else: Enum.join(parts, "_")
    if base =~ ~r/^[0-9]/, do: "n" <> base, else: base
  end

  defp keywords, do: MapSet.new(@keywords)

  defp names(chors, used) do
    {named, _used} =
      Enum.map_reduce(chors, used, fn c, used ->
        base = RS.camel(c.ir.name)
        {role_ty, used} = Name.claim(base <> "Role", used)

        {choices, used} =
          c.ir.choices
          |> Enum.with_index(1)
          |> Enum.map_reduce(used, fn {ch, i}, used ->
            {n, used} = Name.claim(base <> "Choice" <> Integer.to_string(i), used)
            {{ch.step, %{type: n, short: "Choice" <> Integer.to_string(i), index: i}}, used}
          end)

        {parts, used} =
          Enum.map_reduce(c.parts, used, fn p, used ->
            {ty, used} = Name.claim(base <> RS.camel(p.role), used)

            {states, used} =
              Enum.map_reduce(p.states, used, fn st, used ->
                {sn, used} = Name.claim(ty <> st.label, used)
                {{st.id, sn}, used}
              end)

            states = Map.new(states)
            {done, used} = Name.claim(ty <> "Done", used)

            {nexts, used} =
              Enum.map_reduce(p.states, used, fn st, used ->
                if st.kind in [:choose, :branch] do
                  {nn, used} = Name.claim(Map.fetch!(states, st.id) <> "Next", used)
                  {{st.id, nn}, used}
                else
                  {{st.id, nil}, used}
                end
              end)

            {{p.role, %{type: ty, states: states, done: done, nexts: Map.new(nexts)}}, used}
          end)

        {mod, used} = Name.claim(snake(c.ir.name), used)

        role_variants = variants(c.ir.roles)

        choice_variants =
          Map.new(c.ir.choices, fn ch -> {ch.step, variants(ch.labels)} end)

        {{c.ir.name,
          %{
            base: base,
            role: role_ty,
            roles: role_variants,
            choices: Map.new(choices),
            choice_variants: choice_variants,
            parts: Map.new(parts),
            mod: mod
          }}, used}
      end)

    Map.new(named)
  end

  # Enum variants for source names, claimed in written order.
  defp variants(names) do
    {pairs, _} =
      Enum.map_reduce(names, MapSet.new(["Self"]), fn n, used ->
        {v, used} = Name.claim(RS.camel(n), used)
        {{n, v}, used}
      end)

    Map.new(pairs)
  end

  # Methods for the arms of one choice, claimed against the names a state
  # already uses.
  defp arm_methods(labels) do
    used = MapSet.union(keywords(), MapSet.new(@methods))

    {pairs, _} =
      Enum.map_reduce(labels, used, fn l, used ->
        {m, used} = Name.claim(snake(l), used)
        {{l, m}, used}
      end)

    Map.new(pairs)
  end

  # ---------------------------------------------------------------------
  # The module.
  # ---------------------------------------------------------------------

  defp module(chors, reg, ctx, stem) do
    {t, used} = RS.type_env(reg, ctx)
    names = names(chors, used)
    checks0 = %{order: [], src: %{}}

    {srcs, checks} =
      Enum.map_reduce(chors, checks0, fn c, checks ->
        chor_src(c, Map.fetch!(names, c.ir.name), t, checks)
      end)

    aliases = Enum.map(chors, &alias_src(&1, Map.fetch!(names, &1.ir.name)))

    parts =
      [
        RS.runtime(),
        RS.env_src(t.names),
        RS.data_src(reg, t),
        RS.record_src(reg, t),
        RS.check_src(checks)
      ] ++ srcs ++ aliases

    inner =
      parts
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n")
      |> RS.indent()

    """
    /// Choreography participants of `#{RS.one_line(stem)}`. Each role of a choreography is its own
    /// machine, and each resting position of a role is its own type. A step consumes the
    /// state and returns the next one, or hands the state back in `Refused` when the
    /// payload misses its type. Every state is `Send`, `Sync`, and `'static`. The host
    /// keeps the transport and carries each message to the role the step names.
    pub mod #{Name.gen("choreographies")} {
    #{inner}}
    """
    |> String.trim_trailing()
  end

  defp chor_src(c, n, t, checks) do
    roles = role_src(c, n)
    choices = Enum.map(c.ir.choices, &choice_src(&1, c, n))

    {parts, checks} =
      Enum.map_reduce(c.parts, checks, fn p, checks -> part_src(p, c, n, t, checks) end)

    assert = assert_src(c, n)
    {Enum.join([roles | choices] ++ parts ++ [assert], "\n"), checks}
  end

  defp role_src(c, n) do
    ty = n.role
    roles = c.ir.roles
    vs = Enum.map(roles, &{&1, Map.fetch!(n.roles, &1)})

    variants = Enum.map_join(vs, "", fn {r, v} -> "    /// `#{RS.one_line(r)}`\n    #{v},\n" end)
    all = Enum.map_join(vs, ", ", fn {_, v} -> "#{ty}::#{v}" end)
    names = Enum.map_join(vs, "", fn {r, v} -> "            #{ty}::#{v} => #{lit(r)},\n" end)

    """
    /// The roles of choreography `#{RS.one_line(c.ir.name)}`.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub enum #{ty} {
    #{variants}}

    impl #{ty} {
        /// Every role, in the order the choreography lists them.
        pub const ALL: [#{ty}; #{length(vs)}] = [#{all}];

        /// The role as it is written.
        pub fn name(self) -> &'static str {
            match self {
    #{names}        }
        }
    }
    """
  end

  defp choice_src(ch, _c, n) do
    %{type: ty} = Map.fetch!(n.choices, ch.step)
    vmap = Map.fetch!(n.choice_variants, ch.step)
    vs = Enum.map(ch.labels, &{&1, Map.fetch!(vmap, &1)})
    chooser = "#{n.role}::#{Map.fetch!(n.roles, ch.chooser)}"

    variants = Enum.map_join(vs, "", fn {l, v} -> "    /// `#{RS.one_line(l)}`\n    #{v},\n" end)
    all = Enum.map_join(vs, ", ", fn {_, v} -> "#{ty}::#{v}" end)
    labels = Enum.map_join(vs, "", fn {l, v} -> "            #{ty}::#{v} => #{lit(l)},\n" end)

    froms =
      Enum.map_join(vs, "", fn {l, v} ->
        "            #{lit(l)} => ::core::option::Option::Some(#{ty}::#{v}),\n"
      end)

    """
    /// The arms of `#{RS.one_line(ch.step)}`. The chooser tells every other role.
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    pub enum #{ty} {
    #{variants}}

    impl #{ty} {
        /// The role that makes this choice.
        pub const CHOOSER: #{n.role} = #{chooser};

        /// Every arm, in written order.
        pub const ALL: [#{ty}; #{length(vs)}] = [#{all}];

        /// The label as it is written.
        pub fn label(self) -> &'static str {
            match self {
    #{labels}        }
        }

        /// The arm a label names, or `None`.
        pub fn from_label(label: &str) -> ::core::option::Option<Self> {
            match label {
    #{froms}            _ => ::core::option::Option::None,
            }
        }
    }
    """
  end

  defp lit(s) do
    escaped =
      s
      |> to_string()
      |> String.replace("\\", "\\\\")
      |> String.replace("\"", "\\\"")

    "\"" <> escaped <> "\""
  end

  # ---------------------------------------------------------------------
  # One participant.
  # ---------------------------------------------------------------------

  defp part_src(p, c, n, t, checks) do
    pn = Map.fetch!(n.parts, p.role)
    s = %{p: p, pn: pn, n: n, c: c, t: t}

    {states, checks} =
      Enum.map_reduce(p.states, checks, fn st, checks -> state_src(st, s, checks) end)

    {Enum.join([part_enum(s), start_src(s)] ++ states ++ [done_src(s)], "\n"), checks}
  end

  defp target_ty({:at, id, []}, s), do: Map.fetch!(s.pn.states, id)
  defp target_ty({:done, []}, s), do: s.pn.done

  defp target_expr({:at, id, []}, s), do: "#{Map.fetch!(s.pn.states, id)} { env }"
  defp target_expr({:done, []}, s), do: "#{s.pn.done} { _end: () }"

  defp role_value(role, s), do: "#{s.n.role}::#{Map.fetch!(s.n.roles, role)}"

  defp state_src(st, s, checks) do
    ty = Map.fetch!(s.pn.states, st.id)

    {consts, methods, checks} =
      case st.kind do
        k when k in [:send, :recv] -> payload_methods(st, s, checks)
        :choose -> {[], choose_methods(st, s), checks}
        :branch -> {branch_consts(st, s), branch_methods(st, s), checks}
      end

    body =
      (consts ++ methods)
      |> Enum.map(&String.trim_trailing/1)
      |> Enum.join("\n\n")
      |> RS.indent()

    src = """
    /// `#{RS.one_line(st.step)}`
    #[must_use = "#{@must_state}"]
    #[derive(Debug)]
    pub struct #{ty} {
        env: Env,
    }

    impl #{ty} {
    #{body}}
    """

    next = next_enum(st, s)
    {if(next == "", do: src, else: src <> "\n" <> next), checks}
  end

  defp payload_methods(st, s, checks) do
    [label] = st.labels
    peer = st.peer
    word = if st.kind == :send, do: "send", else: "recv"

    consts = [
      "/// The role at the other end of this message.\npub const PEER: #{s.n.role} = #{role_value(peer, s)};\n",
      "/// The label of this message.\npub const LABEL: &'static str = #{lit(label)};\n"
    ]

    {chk, checks} =
      if st.ty == :unit,
        do: {nil, checks},
        else: RS.check_expr(st.ty, "value", "&env", s.t, checks, 0)

    fallible = chk != nil

    pre =
      ["let env = self.env;"] ++
        if(chk,
          do: [
            "if !(#{chk}) {",
            "    return Err(Refused { state: self, reason: Refusal::Payload });",
            "}"
          ],
          else: []
        )

    dest = st.dest
    lines = RS.prune_env(pre ++ [RS.wrap(target_expr(dest, s), fallible)])
    out = RS.ret_ty(target_ty(dest, s), fallible)

    doc =
      if st.kind == :send,
        do:
          "Send `#{RS.one_line(label)}` to `#{RS.one_line(peer)}`. The host writes it on its transport.",
        else:
          "Take `#{RS.one_line(label)}` from `#{RS.one_line(peer)}`, as the host read it from its transport."

    args = if st.ty == :unit, do: "self", else: "self, value: &#{RS.rty(st.ty, s.t)}"

    method =
      "/// #{doc}\npub fn #{word}(#{args}) -> #{out} {\n" <> RS.lines_src(lines, 1) <> "}\n"

    {consts, [method], checks}
  end

  defp choice_of(st, s), do: Map.fetch!(s.n.choices, st.step)

  defp choose_methods(st, s) do
    arms = arms(st, s.p.by_id)
    labels = Enum.map(arms, &elem(&1, 0))
    methods = arm_methods(labels)
    %{type: cty} = choice_of(st, s)
    vmap = Map.fetch!(s.n.choice_variants, st.step)
    next = Map.fetch!(s.pn.nexts, st.id)

    each =
      Enum.map(arms, fn {l, d} ->
        lines = RS.prune_env(["let env = self.env;", target_expr(d, s)])

        "/// Choose `#{RS.one_line(l)}`. The host tells every other role.\n" <>
          "pub fn #{Map.fetch!(methods, l)}(self) -> #{target_ty(d, s)} {\n" <>
          RS.lines_src(lines, 1) <> "}\n"
      end)

    rows =
      Enum.map_join(arms, "", fn {l, _} ->
        v = Map.fetch!(vmap, l)
        "        #{cty}::#{v} => #{next}::#{v}(self.#{Map.fetch!(methods, l)}()),\n"
      end)

    by_value =
      "/// Choose an arm by value. The host tells every other role.\n" <>
        "pub fn choose(self, arm: #{cty}) -> #{next} {\n" <>
        "    match arm {\n" <> rows <> "    }\n}\n"

    each ++ [by_value]
  end

  defp branch_consts(st, s) do
    ["/// The role that chooses.\npub const PEER: #{s.n.role} = #{role_value(st.peer, s)};\n"]
  end

  defp branch_methods(st, s) do
    arms = arms(st, s.p.by_id)
    %{type: cty} = choice_of(st, s)
    vmap = Map.fetch!(s.n.choice_variants, st.step)
    next = Map.fetch!(s.pn.nexts, st.id)

    rows =
      Enum.flat_map(arms, fn {l, d} ->
        v = Map.fetch!(vmap, l)
        ["    #{cty}::#{v} => #{next}::#{v}(#{target_expr(d, s)}),"]
      end)

    lines = RS.prune_env(["let env = self.env;", "match arm {"] ++ rows ++ ["}"])

    [
      "/// Take the arm `#{RS.one_line(st.peer)}` chose, as the host read it from its transport.\n" <>
        "pub fn branch(self, arm: #{cty}) -> #{next} {\n" <> RS.lines_src(lines, 1) <> "}\n"
    ]
  end

  defp next_enum(%{kind: k} = st, s) when k in [:choose, :branch] do
    next = Map.fetch!(s.pn.nexts, st.id)
    vmap = Map.fetch!(s.n.choice_variants, st.step)
    arms = arms(st, s.p.by_id)

    variants =
      Enum.map_join(arms, "", fn {l, d} ->
        "    /// `#{RS.one_line(l)}`\n    #{Map.fetch!(vmap, l)}(#{target_ty(d, s)}),\n"
      end)

    froms =
      Enum.map_join(arms, "", fn {l, _} ->
        "            #{next}::#{Map.fetch!(vmap, l)}(s) => ::core::convert::From::from(s),\n"
      end)

    """
    /// Where `#{Map.fetch!(s.pn.states, st.id)}` steps to.
    #[must_use = "#{@must_state}"]
    #[derive(Debug)]
    pub enum #{next} {
    #{variants}}

    impl ::core::convert::From<#{next}> for #{s.pn.type} {
        fn from(next: #{next}) -> Self {
            match next {
    #{froms}        }
        }
    }
    """
  end

  defp next_enum(_st, _s), do: ""

  defp part_enum(s) do
    pn = s.pn
    role = s.p.role

    rows =
      Enum.map(s.p.states, fn st -> {st.label, Map.fetch!(pn.states, st.id), st} end) ++
        [{"Done", pn.done, nil}]

    variants = Enum.map_join(rows, "", fn {v, ty, _} -> "    #{v}(#{ty}),\n" end)

    exp =
      Enum.map_join(rows, "", fn {v, _, st} ->
        "            #{pn.type}::#{v}(_) => \"#{expected(st)}\",\n"
      end)

    peers =
      Enum.map_join(rows, "", fn {v, _, st} ->
        "            #{pn.type}::#{v}(_) => #{peer_opt(st, s)},\n"
      end)

    labels =
      Enum.map_join(rows, "", fn {v, _, st} ->
        "            #{pn.type}::#{v}(_) => #{label_opt(st)},\n"
      end)

    froms =
      Enum.map_join(rows, "\n", fn {v, ty, _} ->
        """
        impl ::core::convert::From<#{ty}> for #{pn.type} {
            fn from(state: #{ty}) -> Self {
                #{pn.type}::#{v}(state)
            }
        }
        """
      end)

    """
    /// Role `#{RS.one_line(role)}` of choreography `#{RS.one_line(s.c.ir.name)}`, at any of its resting positions. A
    /// host that keeps the role in a field stores this enum and matches on it to take the
    /// next step.
    #[must_use = "#{@must_state}"]
    #[derive(Debug)]
    pub enum #{pn.type} {
    #{variants}}

    impl #{pn.type} {
        /// The role this machine plays.
        pub const ROLE: #{s.n.role} = #{role_value(role, s)};

        /// The next event: `send`, `recv`, `choose`, `branch`, or `done`.
        pub fn expected(&self) -> &'static str {
            match self {
    #{exp}        }
        }

        /// The role at the other end of the next step: the receiver of a send, the sender of
        /// a receive, the chooser of a branch. `None` at a choice this role makes, which every
        /// other role is told, and at `done`.
        pub fn peer(&self) -> ::core::option::Option<#{s.n.role}> {
            match self {
    #{peers}        }
        }

        /// The label of the next message, or `None` at a choice and at `done`.
        pub fn label(&self) -> ::core::option::Option<&'static str> {
            match self {
    #{labels}        }
        }

        /// Whether the role has finished its part.
        pub fn is_done(&self) -> bool {
            ::core::matches!(self, #{pn.type}::Done(_))
        }
    }

    #{String.trim_trailing(froms)}
    """
  end

  defp expected(nil), do: "done"
  defp expected(%{kind: k}), do: Atom.to_string(k)

  defp peer_opt(%{kind: k, peer: p}, s) when k in [:send, :recv, :branch],
    do: "::core::option::Option::Some(#{role_value(p, s)})"

  defp peer_opt(_, _s), do: "::core::option::Option::None"

  defp label_opt(%{kind: k, labels: [l]}) when k in [:send, :recv],
    do: "::core::option::Option::Some(#{lit(l)})"

  defp label_opt(_), do: "::core::option::Option::None"

  defp start_src(s) do
    {ty, expr} =
      case s.p.start do
        {:at, id} ->
          {Map.fetch!(s.pn.states, id), "#{Map.fetch!(s.pn.states, id)} { env: Env::default() }"}

        :done ->
          {s.pn.done, "#{s.pn.done} { _end: () }"}
      end

    """
    impl #{s.pn.type} {
        /// Start this role at its first step.
        pub fn start() -> #{ty} {
            #{expr}
        }
    }
    """
  end

  defp done_src(s) do
    """
    /// Role `#{RS.one_line(s.p.role)}` finished its part of the choreography.
    #[must_use = "#{@must_end}"]
    #[derive(Debug)]
    pub struct #{s.pn.done} {
        _end: (),
    }

    impl #{s.pn.done} {
        /// Close the finished role.
        pub fn finish(self) {}
    }
    """
  end

  defp assert_src(c, n) do
    tys =
      Enum.flat_map(c.parts, fn p ->
        pn = Map.fetch!(n.parts, p.role)

        [pn.type] ++
          Enum.map(p.states, &Map.fetch!(pn.states, &1.id)) ++
          (p.states |> Enum.map(&Map.fetch!(pn.nexts, &1.id)) |> Enum.reject(&is_nil/1)) ++
          [pn.done]
      end)

    tys = [n.role | Enum.map(c.ir.choices, &Map.fetch!(n.choices, &1.step).type)] ++ tys
    check = Name.gen("send_sync")
    calls = Enum.map_join(tys, "", &"    #{check}::<#{&1}>();\n")

    """
    const _: fn() = || {
        fn #{check}<T: ::core::marker::Send + ::core::marker::Sync + 'static>() {}
    #{calls}};
    """
  end

  # ---------------------------------------------------------------------
  # The re-export modules: `c::Role`, `c::Choice1`, `c::r::Send1`.
  # ---------------------------------------------------------------------

  defp alias_src(c, n) do
    used = keywords()
    {role_alias, used} = Name.claim("Role", used)

    {choice_aliases, used} =
      Enum.map_reduce(c.ir.choices, used, fn ch, used ->
        %{type: ty, short: short} = Map.fetch!(n.choices, ch.step)
        {a, used} = Name.claim(short, used)
        {{ty, a}, used}
      end)

    {role_mods, _used} =
      Enum.map_reduce(c.parts, used, fn p, used ->
        {m, used} = Name.claim(snake(p.role), used)
        {{p, m}, used}
      end)

    top =
      ["pub use super::#{n.role} as #{role_alias};"] ++
        Enum.map(choice_aliases, fn {ty, a} -> "pub use super::#{ty} as #{a};" end)

    mods = Enum.map(role_mods, fn {p, m} -> role_alias_src(p, m, n) end)

    inner =
      (Enum.join(top, "\n") <> "\n\n" <> Enum.join(mods, "\n"))
      |> RS.indent()

    """
    /// Choreography `#{RS.one_line(c.ir.name)}`: its roles, its choices, and one module per role.
    #[allow(unused_imports)]
    pub mod #{n.mod} {
    #{inner}}
    """
  end

  defp role_alias_src(p, m, n) do
    pn = Map.fetch!(n.parts, p.role)
    used = keywords()

    {states, used} =
      Enum.map_reduce(p.states, used, fn st, used ->
        {a, used} = Name.claim(st.label, used)
        {{Map.fetch!(pn.states, st.id), a}, used}
      end)

    {nexts, used} =
      p.states
      |> Enum.filter(&Map.fetch!(pn.nexts, &1.id))
      |> Enum.map_reduce(used, fn st, used ->
        {a, used} = Name.claim(st.label <> "Next", used)
        {{Map.fetch!(pn.nexts, st.id), a}, used}
      end)

    {done, used} = Name.claim("Done", used)
    {whole, _used} = Name.claim(RS.camel(p.role), used)

    lines =
      Enum.map([{pn.type, whole} | states] ++ nexts ++ [{pn.done, done}], fn {ty, a} ->
        "    pub use super::super::#{ty} as #{a};\n"
      end)

    """
    /// Role `#{RS.one_line(p.role)}`.
    pub mod #{m} {
    #{Enum.join(lines)}}
    """
  end
end
