defmodule Muro.Emit.Lean.Family do
  @moduledoc false

  alias Muro.Emit.Lean.{Machine, Name}

  @engine_path Path.join(__DIR__, "lean_fam.lean")
  @external_resource @engine_path
  @engine_body File.read!(@engine_path)

  @doc false
  def engine, do: @engine_body

  @doc false
  def engine_names do
    @engine_body
    |> String.split("\n")
    |> Enum.flat_map(fn line ->
      case Regex.run(~r/^(?:def|inductive|structure|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/, line) do
        [_, name] -> [name]
        _ -> []
      end
    end)
    |> MapSet.new()
  end

  @doc false
  def render(image, used, ctor_seed)
      when is_map(image) and is_struct(used, MapSet) and is_struct(ctor_seed, MapSet) do
    {ns, used} = Machine.claim(Name.camel(image.name), used)

    inner =
      used
      |> MapSet.union(engine_names())
      |> MapSet.union(Machine.ctor_used())

    {kind_names, inner} = claim_kinds(image.ctors, inner)
    {once_names, inner} = claim_once(image, inner)
    held? = held_once?(image)
    once? = image.once != []

    bases =
      ["holdRules", "kindNames"] ++
        if(image.one_way != [], do: ["oneWayKind"], else: []) ++
        [
          "new",
          "arrive",
          "resolved",
          "withdraw",
          "waiting_on",
          "snapshot",
          "skip",
          "drop_key",
          "skip_below",
          "revert",
          "rerun",
          "live",
          "view",
          "floor",
          "departed",
          "finish"
        ] ++
        if(once?, do: ["resolve_once"], else: []) ++
        ["close_keys"] ++
        if(held?, do: ["waiting_once"], else: []) ++
        ["newFloor", "newNext"]

    {funs, inner} =
      Enum.reduce(bases, {%{}, inner}, fn base, {map, inner} ->
        {ident, inner} = Machine.claim(base, inner)
        {Map.put(map, base, ident), inner}
      end)

    outline = %{
      name: image.name,
      ns: ns,
      revert: image.revert,
      held_once: held?,
      drop_rel: held?,
      kinds:
        image.ctors
        |> Enum.with_index()
        |> Enum.map(fn {ctor, i} ->
          %{name: ctor, index: i, def: Map.fetch!(kind_names, ctor)}
        end),
      once:
        image.once
        |> Enum.with_index()
        |> Enum.map(fn {step, i} ->
          %{name: step.name, id: i, def: Map.fetch!(once_names, step.name)}
        end),
      fns: funs
    }

    ctor_seed =
      Machine.remember(
        ctor_seed,
        [ns] ++ Map.values(kind_names) ++ Map.values(once_names) ++ Map.values(funs)
      )

    {:ok, source(image, ns, kind_names, once_names, funs), outline, inner, ctor_seed}
  end

  defp claim_kinds(ctors, used) do
    Enum.reduce(ctors, {%{}, used}, fn ctor, {map, used} ->
      {ident, used} = Machine.claim(ctor, used)
      {Map.put(map, ctor, ident), used}
    end)
  end

  defp claim_once(image, used) do
    Enum.reduce(image.once, {%{}, used}, fn step, {map, used} ->
      {ident, used} = Machine.claim("once" <> Name.camel(step.name), used)
      {Map.put(map, step.name, ident), used}
    end)
  end

  defp held_once?(image), do: Enum.any?(image.once, &(&1.until != nil))

  defp source(image, ns, kind_names, once_names, f) do
    rules = Enum.map_join(image.rules, ", ", &rule_term/1)
    names = image.ctors ++ Enum.map(image.once, & &1.name)
    marked = if(image.revert, do: "true", else: "false")
    nk = length(image.ctors)

    kind_defs =
      image.ctors
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {ctor, i} ->
        "def #{Map.fetch!(kind_names, ctor)} : Nat := #{i}"
      end)

    once_defs =
      image.once
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {step, i} ->
        "def #{Map.fetch!(once_names, step.name)} : Nat := #{i}"
      end)

    steps = Enum.map_join(image.once, ", ", &boot_step/1)

    boot =
      if steps == "" do
        "muroFamBoot []"
      else
        "muroFamBoot [#{steps}]"
      end

    one_way =
      if image.one_way == [] do
        ""
      else
        indexes =
          image.ctors
          |> Enum.with_index()
          |> Map.new()

        tests =
          image.one_way
          |> Enum.map(&"k == #{Map.fetch!(indexes, &1)}")
          |> Enum.join(" || ")

        "def #{f["oneWayKind"]} (k : Nat) : Bool :=\n  #{tests}\n"
      end

    redeliver =
      if image.redeliver do
        "-- may redeliver is a contract on the graph, not a method.\n"
      else
        ""
      end

    [
      "namespace #{ns}",
      redeliver,
      kind_defs,
      once_defs,
      "def #{f["holdRules"]} : List muroFamHoldRule := [#{rules}]",
      "def #{f["kindNames"]} : List String := [#{Enum.map_join(names, ", ", &Name.string_lit/1)}]",
      one_way,
      "-- #{image.name} is a keyed family. The key set is unbounded, so #{image.name} has no decide theorem over keys.",
      "def #{f["new"]} : muroFamState :=",
      "  #{boot}",
      arrive(f),
      resolved(f, marked),
      withdraw(f, marked),
      waiting_on(f),
      snapshot(f, marked),
      skip(f),
      drop_key(f, held_once?(image)),
      skip_below(f),
      revert(f, image),
      if(image.once != [], do: resolve_once(f), else: ""),
      close_keys(f, held_once?(image), nk),
      if(held_once?(image), do: waiting_once(f), else: ""),
      rerun(f),
      live(f),
      view(f),
      floor_src(f),
      departed(f),
      finish(f, marked),
      "theorem #{f["newFloor"]} : #{f["new"]}.floor = -1 := by rfl",
      "theorem #{f["newNext"]} : #{f["new"]}.next = (#{length(image.once)} : Int) := by rfl",
      "end #{ns}"
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n\n")
    |> Kernel.<>("\n")
  end

  defp rule_term(%{mode: mode, while: w, until: u}) do
    "{ mode := .#{mode}, holdWhile := [#{Enum.join(w, ", ")}], holdUntil := [#{Enum.join(u, ", ")}] }"
  end

  defp boot_step(%{until: nil, one_way: true}) do
    "{ untilKind := -1, phase := .opened, never := true }"
  end

  defp boot_step(%{until: nil}) do
    "{ untilKind := -1, phase := .opened, never := false }"
  end

  defp boot_step(%{until: until}) do
    "{ untilKind := #{until}, phase := .held, never := false }"
  end

  defp arrive(f) do
    """
    def #{f["arrive"]} (st : muroFamState) (key : String) (kind : Nat) (index : Int) : Except muroFamErr (muroFamState × muroFamPhase × Int) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamArrive st key kind index #{f["holdRules"]} #{f["kindNames"]}
    """
    |> String.trim_trailing()
  end

  defp resolved(f, marked) do
    """
    def #{f["resolved"]} (st : muroFamState) (id : Int) : Except muroFamErr (muroFamState × List muroFamRel) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamResolve st id #{f["holdRules"]} #{marked}
    """
    |> String.trim_trailing()
  end

  defp withdraw(f, marked) do
    """
    def #{f["withdraw"]} (st : muroFamState) (id : Int) : Except muroFamErr (muroFamState × List muroFamRel) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamWithdraw st id #{f["holdRules"]} #{marked}
    """
    |> String.trim_trailing()
  end

  defp waiting_on(f) do
    """
    def #{f["waiting_on"]} (st : muroFamState) (id : Int) : Except muroFamErr (List String × List Int) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamWaiting st id #{f["holdRules"]} #{f["kindNames"]}
    """
    |> String.trim_trailing()
  end

  defp snapshot(f, marked) do
    """
    def #{f["snapshot"]} (st : muroFamState) : Except muroFamErr (List muroFamSnap) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamSnapshot st #{f["holdRules"]} #{f["kindNames"]} #{marked}
    """
    |> String.trim_trailing()
  end

  defp skip(f) do
    """
    def #{f["skip"]} (st : muroFamState) (key : String) (index : Int) : Except muroFamErr muroFamState :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamSkip st key index
    """
    |> String.trim_trailing()
  end

  defp drop_key(f, true) do
    """
    def #{f["drop_key"]} (st : muroFamState) (key : String) : Except muroFamErr (muroFamState × List muroFamRel) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamDropKeyOnce st key #{f["holdRules"]}.length
    """
    |> String.trim_trailing()
  end

  defp drop_key(f, false) do
    """
    def #{f["drop_key"]} (st : muroFamState) (key : String) : Except muroFamErr muroFamState :=
      match muroFamReady st with
      | some e => .error e
      | none =>
        match muroFamDropKeyOnce st key 0 with
        | .ok (st, _) => .ok st
        | .error e => .error e
    """
    |> String.trim_trailing()
  end

  defp skip_below(f) do
    """
    def #{f["skip_below"]} (st : muroFamState) (index : Int) : Except muroFamErr muroFamState :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamSkipBelow st index
    """
    |> String.trim_trailing()
  end

  defp revert(f, image) do
    if image.revert do
      row =
        if image.one_way == [] do
          "false"
        else
          "(match muroFamFind st.rows id with | some row => row.phase == .resolved && #{f["oneWayKind"]} row.kind | none => false)"
        end

      """
      def #{f["revert"]} (st : muroFamState) (id : Int) : Except muroFamErr muroFamState :=
        match muroFamReady st with
        | some e => .error e
        | none =>
          let oneWayRow : Bool := #{row}
          if oneWayRow then
            .error (.oneWay id)
          else if muroFamOnceNever st id then
            .error (.oneWay id)
          else
            muroFamRevert st id #{f["holdRules"]} true
      """
      |> String.trim_trailing()
    else
      """
      def #{f["revert"]} (_st : muroFamState) (_id : Int) : Except muroFamErr muroFamState :=
        .error (.unmarked .revert)
      """
      |> String.trim_trailing()
    end
  end

  defp resolve_once(f) do
    """
    def #{f["resolve_once"]} (st : muroFamState) (id : Int) : Except muroFamErr (muroFamState × List muroFamRel) :=
      match muroFamReady st with
      | some e => .error e
      | none =>
        if muroFamOnceId st id then
          muroFamResolveOnce st id.toNat #{f["holdRules"]}
        else
          .error (.unknown id)
    """
    |> String.trim_trailing()
  end

  defp close_keys(f, true, _nk) do
    """
    def #{f["close_keys"]} (st : muroFamState) : Except muroFamErr (muroFamState × List muroFamRel) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamCloseKeys st #{f["holdRules"]}.length
    """
    |> String.trim_trailing()
  end

  defp close_keys(f, false, _nk) do
    """
    def #{f["close_keys"]} (_st : muroFamState) : Except muroFamErr (muroFamState × List muroFamRel) :=
      .error (.unmarked .once)
    """
    |> String.trim_trailing()
  end

  defp waiting_once(f) do
    """
    def #{f["waiting_once"]} (st : muroFamState) (id : Int) : Except muroFamErr (Bool × List String) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamWaitingOnce st id
    """
    |> String.trim_trailing()
  end

  defp rerun(f) do
    """
    def #{f["rerun"]} (st : muroFamState) (id : Int) : Except muroFamErr muroFamState :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamRerun st id
    """
    |> String.trim_trailing()
  end

  defp live(f) do
    """
    def #{f["live"]} (st : muroFamState) (id : Int) : Except muroFamErr (muroFamPhase × String × Nat) :=
      match muroFamReady st with
      | some e => .error e
      | none => muroFamLive st id
    """
    |> String.trim_trailing()
  end

  defp view(f) do
    """
    def #{f["view"]} (st : muroFamState) : List muroFamView :=
      match muroFamReady st with
      | some _ => []
      | none => muroFamViewOf st #{f["kindNames"]}
    """
    |> String.trim_trailing()
  end

  defp floor_src(f) do
    """
    def #{f["floor"]} (st : muroFamState) : Int :=
      match muroFamReady st with
      | some _ => -1
      | none => st.floor
    """
    |> String.trim_trailing()
  end

  defp departed(f) do
    """
    def #{f["departed"]} (st : muroFamState) (key : String) : Option (Int × List Int) :=
      match muroFamReady st with
      | some _ => none
      | none =>
        match muroFamGet st.departed key with
        | some d => some (d.upto, muroFamSortInts d.gaps)
        | none => none
    """
    |> String.trim_trailing()
  end

  defp finish(f, marked) do
    """
    def #{f["finish"]} (st : muroFamState) (id : Int) (sessionDone : Bool) (outcome : muroFamOutcome) : Except muroFamErr (muroFamState × List muroFamRel) :=
      match muroFamReady st with
      | some e => .error e
      | none =>
        if not sessionDone then
          .error .unfinished
        else
          match outcome with
          | .resolve => muroFamResolve st id #{f["holdRules"]} #{marked}
          | .rerun =>
            match muroFamRerun st id with
            | .ok st => .ok (st, [])
            | .error e => .error e
    """
    |> String.trim_trailing()
  end
end
