defmodule Muro.Emit.Go.Family do
  @moduledoc false

  alias Muro.Emit.Name

  @engine_path Path.join(__DIR__, "go_family_engine.go")
  @external_resource @engine_path

  @engine_body (
                 marker = "// Phase is the phase of one live or retained row.\n"

                 [@engine_path |> File.read!() |> String.split(marker, parts: 2) |> Enum.at(1)]
                 |> then(fn [body] -> marker <> body end)
               )

  @doc false
  def engine, do: @engine_body

  @doc false
  # Package-level names, including the members of a const or var group.
  # A field of a struct is not one of those names.
  def engine_idents do
    {names, _} =
      @engine_body
      |> String.split("\n")
      |> Enum.reduce({[], :code}, fn line, {names, mode} ->
        cond do
          name = line_ident(line, ~r/^(?:func|type)\s+([A-Za-z_][A-Za-z0-9_]*)\b/) ->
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

    MapSet.new(names)
  end

  defp group_member(line, :group), do: line_ident(line, ~r/^\t([A-Za-z_][A-Za-z0-9_]*)\b/)
  defp group_member(_line, _mode), do: nil

  defp line_ident(line, regex) do
    case Regex.run(regex, line) do
      [_, name] -> name
      _ -> nil
    end
  end

  @doc false
  def compile(family, book) when is_map(family) and is_list(book) do
    data = Enum.find(book, &(&1[:kind] == :data and &1.name == family.key))

    if data == nil or not is_list(data.ctors) do
      {:error, "go: unsupported family"}
    else
      ctors = Enum.map(data.ctors, & &1.name)
      once = once_steps(family)

      if length(ctors) + length(once) > 255 or not once_ok?(once, ctors) do
        {:error, "go: unsupported family"}
      else
        # A once step is named after the constructors. Its name wins over a
        # constructor of the same name, as `Muro.Family.Step` reads it.
        index =
          ctors
          |> Enum.with_index()
          |> Map.new()
          |> Map.merge(
            once
            |> Enum.with_index(length(ctors))
            |> Map.new(fn {step, i} -> {step.name, i} end)
          )

        by = Map.new(family.rules || [], &{&1.ctor, &1.hold})

        case Enum.reduce_while(ctors, [], fn ctor, acc ->
               case rule_of(Map.get(by, ctor), index) do
                 {:ok, rule} -> {:cont, acc ++ [rule]}
                 {:error, _} = err -> {:halt, err}
               end
             end) do
          {:error, _} = err ->
            err

          rules ->
            one_way =
              Enum.filter(ctors, fn ctor ->
                Enum.any?(family.rules || [], fn rule ->
                  rule.ctor == ctor and Map.get(rule, :one_way) == true
                end)
              end)

            {:ok,
             %{
               name: family.name,
               ctors: ctors,
               rules: rules,
               one_way: one_way,
               once: Enum.map(once, &Map.put(&1, :until, until_index(&1.until, ctors))),
               revert: Map.get(family, :revert, false) == true,
               redeliver: Map.get(family, :redeliver, false) == true
             }}
        end
      end
    end
  end

  # The `for every key` steps in source order. `until` is the kind every
  # member key must resolve, or nil for a step with no hold.
  defp once_steps(family) do
    for %{ctor: name, hold: {:once, %{until: until}}} = rule <- family.rules || [] do
      %{name: name, until: until, one_way: Map.get(rule, :one_way) == true}
    end
  end

  defp once_ok?(once, ctors) do
    names = Enum.map(once, & &1.name)

    Enum.all?(once, fn step -> is_nil(step.until) or step.until in ctors end) and
      length(Enum.uniq(names)) == length(names)
  end

  defp until_index(nil, _ctors), do: nil
  defp until_index(kind, ctors), do: Enum.find_index(ctors, &(&1 == kind))

  defp held_once?(image), do: Enum.any?(Map.get(image, :once, []), &(&1.until != nil))
  defp once?(image), do: Map.get(image, :once, []) != []

  defp once_one_way?(image),
    do: Enum.any?(Map.get(image, :once, []), &(&1.until == nil and &1.one_way))

  # Every constructor, then every once step. A once step's kind index is
  # the number of constructors plus its position.
  defp all_names(image), do: image.ctors ++ Enum.map(Map.get(image, :once, []), & &1.name)

  @doc false
  def package_names(image, base, used) when is_binary(base) and is_struct(used, MapSet) do
    {type, used} = Name.claim(base, used)
    {kind, used} = Name.claim(type <> "Kind", used)
    {new, used} = Name.claim("New" <> type, used)
    prefix = unexport(type)
    {rules, used} = Name.claim(prefix <> "Rules", used)
    {name_fn, used} = Name.claim(prefix <> "Names", used)
    {release, used} = Name.claim(prefix <> "Release", used)
    {mut, used} = Name.claim(prefix <> "Mut", used)
    {consts, invalid, used} = claim_kind_consts(image.ctors, kind, used)
    {one_way_fn, one_way_err, used} = claim_one_way(image, prefix, used)
    {once_consts, used} = claim_once_consts(image, type, used)

    {%{
       type: type,
       kind: kind,
       new: new,
       rules: rules,
       names_fn: name_fn,
       release: release,
       mut: mut,
       consts: consts,
       invalid: invalid,
       one_way_fn: one_way_fn,
       one_way_err: one_way_err,
       once_consts: once_consts
     }, used}
  end

  # One constant per once step, claimed after every other name so a family
  # with no once step claims exactly the names it did before.
  defp claim_once_consts(image, type, used) do
    Enum.reduce(Map.get(image, :once, []), {%{}, used}, fn step, {acc, used} ->
      {const, used} = Name.claim(type <> "Once" <> Macro.camelize(step.name), used)
      {Map.put(acc, step.name, const), used}
    end)
  end

  # Claimed only when a constructor is marked, so an unmarked family's
  # names stay the ones this function already returned.
  defp claim_one_way(%{one_way: kinds}, prefix, used) when is_list(kinds) and kinds != [] do
    {fun, used} = Name.claim(prefix <> "OneWay", used)
    {err, used} = Name.claim(prefix <> "ErrOneWay", used)
    {fun, err, used}
  end

  # A once step with no hold marked never reverted has no kind to test,
  # so it claims the sentinel and no function.
  defp claim_one_way(image, prefix, used) do
    if once_one_way?(image) do
      {err, used} = Name.claim(prefix <> "ErrOneWay", used)
      {nil, err, used}
    else
      {nil, nil, used}
    end
  end

  defp claim_kind_consts([], kind, used) do
    {invalid, used} = Name.claim(kind <> "Invalid", used)
    {%{}, invalid, used}
  end

  defp claim_kind_consts(ctors, kind, used) do
    {pairs, used} =
      Enum.map_reduce(ctors, used, fn ctor, used ->
        {const, used} = Name.claim(kind <> Macro.camelize(ctor), used)
        {{ctor, const}, used}
      end)

    {Map.new(pairs), nil, used}
  end

  @doc false
  def render(image, claimed) when is_map(claimed) do
    go_name = claimed.type
    kind = claimed.kind
    rules = claimed.rules
    names = claimed.names_fn
    new = claimed.new
    release = claimed.release
    mut = claimed.mut
    marked = if image.revert, do: "true", else: "false"

    src = """
    // #{go_name} is the keyed family #{image.name}.
    #{redeliver_comment(image.redeliver)}// Callers own the value. #{go_name} is not safe for concurrent use:
    // synchronize, or give each goroutine its own value.
    // The zero value is not a dispatcher. Call #{new}.
    // Finish does not step a session. Pass sessionDone from that session.
    type #{go_name} struct {
    \tst famState
    }

    // #{kind} is one constructor of the family's key, in declaration order.
    type #{kind} uint8

    const (
    #{kind_consts(image, claimed)})

    #{once_consts(image, claimed)}// String returns the constructor name.
    func (k #{kind}) String() string {
    \tswitch k {
    #{kind_strings(image, claimed)}\tdefault:
    \t\treturn "kind"
    \t}
    }

    // #{new} returns a dispatcher with an empty floor.
    func #{new}() *#{go_name} {
    \treturn &#{go_name}{st: famState{ready: true, floor: -1#{once_init(image)}}}
    }

    func #{rules}() []holdRule {
    \treturn []holdRule{
    #{rule_lines(image.rules)}\t}
    }

    func #{names}() []string {
    \treturn []string{#{name_list(all_names(image))}}
    }

    // Arrive opens or holds one instance. On error the dispatcher is unchanged
    // and the id is -1.
    func (s *#{go_name}) Arrive(key string, kind #{kind}, index int) (Phase, int, error) {
    \tif s == nil {
    \t\treturn 0, -1, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn 0, -1, err
    \t}
    \tnext, phase, id, ferr := muroFamArrive(s.st, key, uint8(kind), index, #{rules}(), #{names}())
    \tif ferr != nil {
    \t\treturn 0, -1, ferr
    \t}
    \ts.st = next
    \treturn phase, id, nil
    }

    // Resolved releases an open row. A family marked may revert keeps the row.
    func (s *#{go_name}) Resolved(id int) ([]Released, error) {
    \treturn #{release}(s, id, true)
    }

    // Withdraw releases a held row and records the departure.
    func (s *#{go_name}) Withdraw(id int) ([]Released, error) {
    \treturn #{release}(s, id, false)
    }

    func #{release}(s *#{go_name}, id int, record bool) ([]Released, error) {
    \tif s == nil {
    \t\treturn nil, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn nil, err
    \t}
    \tvar next famState
    \tvar rel []famRel
    \tvar ferr *FamilyError
    \tif record {
    \t\tnext, rel, ferr = muroFamResolve(s.st, id, #{rules}(), #{marked})
    \t} else {
    \t\tnext, rel, ferr = muroFamWithdraw(s.st, id, #{rules}(), #{marked})
    \t}
    \tif ferr != nil {
    \t\treturn nil, ferr
    \t}
    \ts.st = next
    \treturn muroFamReleased(rel, #{names}()), nil
    }

    // WaitingOn lists the kinds and row ids that keep this row held.
    func (s *#{go_name}) WaitingOn(id int) ([]string, []int, error) {
    \tif s == nil {
    \t\treturn nil, nil, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn nil, nil, err
    \t}
    \tkinds, ids, ferr := muroFamWaiting(s.st, id, #{rules}(), #{names}())
    \tif ferr != nil {
    \t\treturn nil, nil, ferr
    \t}
    \treturn kinds, ids, nil
    }

    // Snapshot lists every retained row in creation order.
    // A held row sets WaitingOn. An empty dispatcher returns a non-nil empty slice.
    // On error the dispatcher is unchanged.
    func (s *#{go_name}) Snapshot() ([]SnapshotRow, error) {
    \tif s == nil {
    \t\treturn nil, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn nil, err
    \t}
    \trows, ferr := muroFamSnapshot(s.st, #{rules}(), #{names}(), #{marked})
    \tif ferr != nil {
    \t\treturn nil, ferr
    \t}
    \treturn rows, nil
    }

    // Skip records a creation index that will not arrive, unless it is live.
    func (s *#{go_name}) Skip(key string, index int) error {
    \treturn #{mut}(s, func(st famState) (famState, *FamilyError) {
    \t\treturn muroFamSkip(st, key, index)
    \t})
    }

    #{drop_key_method(image, go_name, mut, rules, names)}

    // SkipBelow raises the floor. Indexes at or below it have departed.
    func (s *#{go_name}) SkipBelow(index int) error {
    \treturn #{mut}(s, func(st famState) (famState, *FamilyError) {
    \t\treturn muroFamSkipBelow(st, index)
    \t})
    }

    #{revert_method(image, claimed, go_name, mut, rules, marked)}#{once_methods(image, go_name, rules, names)}

    // Rerun checks that the row is open and leaves it there.
    func (s *#{go_name}) Rerun(id int) error {
    \treturn #{mut}(s, func(st famState) (famState, *FamilyError) {
    \t\treturn muroFamRerun(st, id)
    \t})
    }

    func #{mut}(s *#{go_name}, op func(famState) (famState, *FamilyError)) error {
    \tif s == nil {
    \t\treturn famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn err
    \t}
    \tnext, ferr := op(s.st)
    \tif ferr != nil {
    \t\treturn ferr
    \t}
    \ts.st = next
    \treturn nil
    }

    // Finish resolves or reruns an open row after the meeting session is done.
    // It does not step that session.
    func (s *#{go_name}) Finish(id int, sessionDone bool, outcome Outcome) ([]Released, error) {
    \tif s == nil {
    \t\treturn nil, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn nil, err
    \t}
    \tif !sessionDone {
    \t\treturn nil, famErr(ErrUnfinished)
    \t}
    \tswitch outcome {
    \tcase OutcomeResolve:
    \t\tnext, rel, ferr := muroFamResolve(s.st, id, #{rules}(), #{marked})
    \t\tif ferr != nil {
    \t\t\treturn nil, ferr
    \t\t}
    \t\ts.st = next
    \t\treturn muroFamReleased(rel, #{names}()), nil
    \tcase OutcomeRerun:
    \t\tnext, ferr := muroFamRerun(s.st, id)
    \t\tif ferr != nil {
    \t\t\treturn nil, ferr
    \t\t}
    \t\ts.st = next
    \t\treturn []Released{}, nil
    \tdefault:
    \t\treturn nil, famErr(ErrBadState)
    \t}
    }

    // View returns the rows sorted by key, index, then id.
    func (s *#{go_name}) View() []Row {
    \tif s == nil || muroFamReady(s.st) != nil {
    \t\treturn nil
    \t}
    \treturn muroFamView(s.st, #{names}())
    }

    // Floor is the skip_below cursor. A new dispatcher returns -1.
    func (s *#{go_name}) Floor() int {
    \tif s == nil || muroFamReady(s.st) != nil {
    \t\treturn -1
    \t}
    \treturn s.st.floor
    }

    // Departed reports the packed prefix and gaps of one key.
    // A missing key returns prefix -1, no gaps, and false.
    func (s *#{go_name}) Departed(key string) (int, []int, bool) {
    \tif s == nil || muroFamReady(s.st) != nil || s.st.departed == nil {
    \t\treturn -1, nil, false
    \t}
    \trec, ok := s.st.departed[key]
    \tif !ok {
    \t\treturn -1, nil, false
    \t}
    \treturn rec.prefix, muroFamGaps(rec.gaps), true
    }

    // Live reads an open or held row.
    func (s *#{go_name}) Live(id int) (Phase, string, #{kind}, error) {
    \tif s == nil {
    \t\treturn 0, "", 0, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn 0, "", 0, err
    \t}
    \tphase, key, kind, ferr := muroFamLive(s.st, id)
    \tif ferr != nil {
    \t\treturn 0, "", 0, ferr
    \t}
    \treturn phase, key, #{kind}(kind), nil
    }

    """

    {src, MapSet.new([:sort, :family])}
  end

  defp redeliver_comment(true) do
    "// may redeliver is a contract on the graph, not a method.\n"
  end

  defp redeliver_comment(false), do: ""

  # No one-way mark: the method text is the one an unmarked family
  # already emitted. The guards run before `muroFamRevert`, which is
  # where a same-key hold becomes `ErrHeldBy`. A once step with no hold
  # marked never reverted is read from the dispatcher, as it has no kind.
  defp revert_method(image, claimed, go_name, mut, rules, marked) do
    kinds = Map.get(image, :one_way) || []
    once_guard? = once_one_way?(image) and image.revert
    err = claimed.one_way_err

    if kinds == [] and not once_guard? do
      Enum.join(
        [
          "// Revert puts a resolved row back to open when the family may revert.",
          "// An unmarked family returns ErrUnmarked.",
          "func (s *#{go_name}) Revert(id int) error {",
          "\treturn #{mut}(s, func(st famState) (famState, *FamilyError) {",
          "\t\treturn muroFamRevert(st, id, #{rules}(), #{marked})",
          "\t})",
          "}"
        ],
        "\n"
      )
    else
      fun = claimed.one_way_fn

      mark_doc =
        cond do
          kinds != [] and once_guard? ->
            "// A kind or a once step marked never reverted returns #{err} before the hold check."

          kinds != [] ->
            "// A kind marked never reverted returns #{err} before the hold check."

          true ->
            "// A once step marked never reverted returns #{err} before the hold check."
        end

      kind_guard =
        if kinds == [] do
          []
        else
          [
            "\t\tif row, ok := muroFamFind(st.rows, id); ok && row.phase == PhaseResolved && #{fun}(row.kind) {",
            "\t\t\treturn st, famErrID(#{err}, id)",
            "\t\t}"
          ]
        end

      once_guard =
        if once_guard? do
          [
            "\t\tif muroFamOnceNever(st, id) {",
            "\t\t\treturn st, famErrID(#{err}, id)",
            "\t\t}"
          ]
        else
          []
        end

      lines =
        [
          "// Revert puts a resolved row back to open when the family may revert.",
          "// An unmarked family returns ErrUnmarked.",
          mark_doc,
          "func (s *#{go_name}) Revert(id int) error {",
          "\treturn #{mut}(s, func(st famState) (famState, *FamilyError) {"
        ] ++
          kind_guard ++
          once_guard ++
          [
            "\t\treturn muroFamRevert(st, id, #{rules}(), #{marked})",
            "\t})",
            "}",
            "",
            "var #{err} = muroSentinel(ErrFamily, \"muro: one way\")"
          ] ++ one_way_fun(kinds, fun, claimed)

      Enum.join(lines, "\n")
    end
  end

  defp one_way_fun([], _fun, _claimed), do: []

  defp one_way_fun(kinds, fun, claimed) do
    cases = Enum.map_join(kinds, ", ", &Map.fetch!(claimed.consts, &1))

    [
      "",
      "func #{fun}(kind uint8) bool {",
      "\tswitch #{claimed.kind}(kind) {",
      "\tcase #{cases}:",
      "\t\treturn true",
      "\tdefault:",
      "\t\treturn false",
      "\t}",
      "}"
    ]
  end

  # The state a dispatcher starts in. Once steps have the ids 0, 1, ... and
  # the first row follows them. A step with no hold starts open.
  defp once_init(image) do
    case Map.get(image, :once, []) do
      [] ->
        ""

      once ->
        steps =
          Enum.map_join(once, ", ", fn
            %{until: nil, one_way: true} -> "{until: -1, phase: PhaseOpen, never: true}"
            %{until: nil} -> "{until: -1, phase: PhaseOpen}"
            %{until: until} -> "{until: #{until}, phase: PhaseHeld}"
          end)

        ", next: #{length(once)}, once: []famOnce{#{steps}}"
    end
  end

  defp once_consts(image, claimed) do
    case Map.get(image, :once, []) do
      [] ->
        ""

      [first | rest] ->
        first_const = Map.fetch!(claimed.once_consts, first.name)

        "// The ids of the once steps, in declaration order. Rows start after them.\n" <>
          "const (\n" <>
          "\t// #{first_const} is the id of the once step #{first.name}.\n" <>
          "\t#{first_const} = iota\n" <>
          Enum.map_join(rest, "", fn step ->
            const = Map.fetch!(claimed.once_consts, step.name)
            "\t// #{const} is the id of the once step #{step.name}.\n\t#{const}\n"
          end) <> ")\n\n"
    end
  end

  defp drop_key_method(image, go_name, mut, rules, names) do
    if held_once?(image) do
      """
      // DropKey forgets one key that has no live row. A key that has not
      // resolved a held once step's kind keeps that step closed, so dropping it
      // can open the step; DropKey returns the steps it opened. Once a held once
      // step is open or resolved the key set is frozen, and DropKey does nothing.
      func (s *#{go_name}) DropKey(key string) ([]Released, error) {
      \tif s == nil {
      \t\treturn nil, famErr(ErrBadState)
      \t}
      \tif err := muroFamReady(s.st); err != nil {
      \t\treturn nil, err
      \t}
      \tnext, rel, ferr := muroFamDropKeyOnce(s.st, key, len(#{rules}()))
      \tif ferr != nil {
      \t\treturn nil, ferr
      \t}
      \ts.st = next
      \treturn muroFamReleased(rel, #{names}()), nil
      }\
      """
    else
      """
      // DropKey forgets one key that has no live row.
      func (s *#{go_name}) DropKey(key string) error {
      \treturn #{mut}(s, func(st famState) (famState, *FamilyError) {
      \t\treturn muroFamDropKey(st, key)
      \t})
      }\
      """
    end
  end

  # Methods of a family that has a `for every key` step. `CloseKeys` and
  # `WaitingOnce` exist only when some step has a hold. Both start with the
  # separator that follows `Revert`.
  defp once_methods(image, go_name, rules, names) do
    if once?(image) do
      "\n\n" <>
        resolve_once_method(go_name, rules, names) <>
        if(held_once?(image), do: "\n\n" <> held_once_methods(go_name, rules, names), else: "")
    else
      ""
    end
  end

  defp resolve_once_method(go_name, rules, names) do
    """
    // ResolveOnce resolves an open once step by its id, which is one of the
    // constants of the once steps. Resolved accepts that id too. A step that is
    // not open is refused: ErrHeld while it waits, ErrResolved after. An id that
    // is not a once step is ErrUnknown. Rows held on the step open in this call
    // and are returned, key by key in sorted order. The step is not in the list.
    func (s *#{go_name}) ResolveOnce(id int) ([]Released, error) {
    \tif s == nil {
    \t\treturn nil, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn nil, err
    \t}
    \tif id < 0 || id >= len(s.st.once) {
    \t\treturn nil, famErrID(ErrUnknown, id)
    \t}
    \tnext, rel, ferr := muroFamResolveOnce(s.st, id, #{rules}())
    \tif ferr != nil {
    \t\treturn nil, ferr
    \t}
    \ts.st = next
    \treturn muroFamReleased(rel, #{names}()), nil
    }\
    """
  end

  defp held_once_methods(go_name, rules, names) do
    """
    // CloseKeys closes the key set. A new key after that is ErrClosed. A key
    // that already arrived may still arrive. A held once step opens when every
    // member key has resolved its kind, so an empty set opens it at once.
    // CloseKeys returns the steps it opened. A second call changes nothing.
    // There is no reopen.
    func (s *#{go_name}) CloseKeys() ([]Released, error) {
    \tif s == nil {
    \t\treturn nil, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn nil, err
    \t}
    \tnext, rel, ferr := muroFamCloseKeys(s.st, len(#{rules}()))
    \tif ferr != nil {
    \t\treturn nil, ferr
    \t}
    \ts.st = next
    \treturn muroFamReleased(rel, #{names}()), nil
    }

    // WaitingOnce says what a held once step still waits for: whether the key
    // set is closed, and the member keys, sorted, that have not resolved its
    // kind. A step that is open is ErrOpened, and one that is resolved is
    // ErrResolved. WaitingOn of the same id names the kind.
    func (s *#{go_name}) WaitingOnce(id int) (bool, []string, error) {
    \tif s == nil {
    \t\treturn false, nil, famErr(ErrBadState)
    \t}
    \tif err := muroFamReady(s.st); err != nil {
    \t\treturn false, nil, err
    \t}
    \tclosed, keys, ferr := muroFamWaitingOnce(s.st, id)
    \tif ferr != nil {
    \t\treturn false, nil, ferr
    \t}
    \treturn closed, keys, nil
    }\
    """
  end

  defp kind_consts(%{ctors: []}, claimed) do
    "\t// #{claimed.invalid} is the zero kind.\n\t#{claimed.invalid} #{claimed.kind} = iota\n"
  end

  defp kind_consts(%{ctors: ctors}, claimed) do
    [first | rest] = ctors
    first_name = Map.fetch!(claimed.consts, first)

    "\t// #{first_name} is #{first}.\n\t#{first_name} #{claimed.kind} = iota\n" <>
      Enum.map_join(rest, "", fn ctor ->
        const = Map.fetch!(claimed.consts, ctor)
        "\t// #{const} is #{ctor}.\n\t#{const}\n"
      end)
  end

  defp kind_strings(%{ctors: ctors}, claimed) do
    Enum.map_join(ctors, "", fn ctor ->
      "\tcase #{Map.fetch!(claimed.consts, ctor)}:\n\t\treturn #{gq(ctor)}\n"
    end)
  end

  defp rule_lines(rules) do
    Enum.map_join(rules, "", fn rule ->
      "\t\t{mode: #{mode(rule.mode)}#{spans(rule)}},\n"
    end)
  end

  defp mode(:never), do: "holdNever"
  defp mode(:earlier), do: "holdEarlier"
  defp mode(:any), do: "holdAny"
  defp mode(:named), do: "holdNamed"
  defp mode(:missing), do: "holdMissing"

  defp spans(%{mode: :named, while: w, until: u}) do
    Enum.join([slice("while", w), slice("until", u)], "")
  end

  defp spans(_), do: ""

  defp slice(_field, []), do: ""

  defp slice(field, idxs) do
    ", #{field}: []uint8{#{Enum.join(idxs, ", ")}}"
  end

  defp name_list(ctors), do: Enum.map_join(ctors, ", ", &gq/1)

  defp rule_of(nil, _index), do: {:ok, %{mode: :missing, while: [], until: []}}
  defp rule_of(:never, _index), do: {:ok, %{mode: :never, while: [], until: []}}
  defp rule_of(:earlier, _index), do: {:ok, %{mode: :earlier, while: [], until: []}}
  defp rule_of(:any, _index), do: {:ok, %{mode: :any, while: [], until: []}}

  defp rule_of({:named, %{while: w, until: u}}, index) do
    with {:ok, w} <- idxs(w, index),
         {:ok, u} <- idxs(u, index) do
      {:ok, %{mode: :named, while: w, until: u}}
    end
  end

  defp rule_of(_, _), do: {:error, "go: unsupported family"}

  defp idxs(names, index) do
    Enum.reduce_while(names, [], fn name, acc ->
      case Map.fetch(index, name) do
        {:ok, i} -> {:cont, acc ++ [i]}
        :error -> {:halt, {:error, "go: unsupported family"}}
      end
    end)
    |> case do
      {:error, _} = err -> err
      list -> {:ok, list}
    end
  end

  defp unexport(camel) do
    {first, rest} = String.split_at(camel, 1)
    String.downcase(first) <> rest
  end

  defp gq(s), do: Muro.Emit.Go.Match.gq(s)
end
