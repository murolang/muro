defmodule Muro.EmitGoReprTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 600_000

  alias Muro.Emit
  alias Muro.Emit.Go.Session

  # The static checks need no `go` binary. The live checks compile the file
  # and compare every outcome with the Elixir codec of the same book. They are
  # skipped when `go` is not on PATH, including in CI.
  @go System.find_executable("go")

  @go_line (case @go do
              exe when is_binary(exe) ->
                try do
                  task =
                    Task.async(fn -> System.cmd(exe, ["version"], stderr_to_stdout: true) end)

                  case Task.yield(task, 5_000) || Task.shutdown(task, :brutal_kill) do
                    {:ok, {out, 0}} ->
                      if String.contains?(out, "go version"), do: out, else: ""

                    _ ->
                      ""
                  end
                rescue
                  _ -> ""
                end

              _ ->
                ""
            end)

  @have_go @go_line != ""
  @have_race System.find_executable("gcc") != nil or System.find_executable("cc") != nil

  @go_mod (case Regex.run(~r/go(\d+\.\d+)/, @go_line) do
             [_, ver] -> "go #{ver}"
             _ -> "go 1.22"
           end)

  @cache Path.join(Muro.TestTmp.shared_dir(), "muro-go-live-cache")
  @gopath Path.join(Muro.TestTmp.shared_dir(), "muro-go-live-gopath")

  @shapes """
  data Bool : Type where
    true  : Bool
    false : Bool

  data Maybe (A : Type) : Type where
    nothing : Maybe A
    just    : A → Maybe A

  data List (A : Type) : Type where
    nil  : List A
    cons : A → List A → List A

  data Bin : Type where
    bz : Bin
    b1 : Bin → Bin
    b2 : Bin → Bin

  data Key : Type where
    wild   : Key
    named  : Nat → Key
    bnamed : Bin → Key

  data Pt : Type where
    pt : Nat → Bool → Pt

  data Cfg : Type where
    cfg : Maybe Bool → Maybe Nat → List Nat → Cfg

  data Bag : Type where
    bag : List (Nat × Bool) → Bag

  data Open : Type where
    open : Maybe Bool → Nat → Open

  data Pat : Type where
    pat : Key → Bool → Pat

  data Table : Type where
    table : List Pat → Table

  repr Bool := boolean
  repr Pt := tuple { :pt, integer, Bool else false }
  repr Key := wild => "*" | named => interned string | bnamed => tuple { :b, interned string }
  repr Cfg := map { :a => optional nullable Bool, "n" => nullable (integer else 7), "l" => list integer }
  repr Bag := map_of (integer else 0) => Bool
  repr Open := map open { "read" => optional Bool, :id => integer }
  repr Pat := map { "key" => Key, "on" => Bool }
  repr Table := map_of Key => Bool
  """

  @both """
  session ping := recv Nat end

  data Bool : Type where
    true  : Bool
    false : Bool

  data Maybe (A : Type) : Type where
    nothing : Maybe A
    just    : A → Maybe A

  data Entry : Type where
    entry : Nat → Maybe Bool → Entry

  repr Bool := boolean

  repr Entry := map { "id" => integer, "enabled" => optional Bool }

  def bump : run Entry → Entry :=
    λ (e : Entry) →
      match e motive (λ _ → Entry)
        | entry n b => entry (suc n) b
  """

  test "a book of data and repr, with no run and no session, is one Go file" do
    {src, _} = go_src!("shapes.muro", @shapes)
    assert src =~ "package shapes\n"
    assert src =~ "func DecodeCfg(value any, table *ReprTable) (Cfg, *ReprTable, error)"
    assert src =~ "func EncodeCfg(value Cfg, table *ReprTable) (any, error)"
    assert src =~ "type ReprError struct"
    assert src =~ "func (e *ReprError) Unwrap() error"
    refute src =~ "panic("
    refute src =~ "func init("
    {again, _} = go_src!("shapes.muro", @shapes)
    assert again == src
  end

  test "timestamp and evidence helpers are emitted only when a shape uses them" do
    {src, _} = go_src!("shapes.muro", @shapes)
    refute src =~ "muroReprParseTimestamp"
    refute src =~ "muroReprLe"
    refute src =~ "\"time\""

    {ev, _} = go_src!("event.muro", event_book())
    assert ev =~ "func muroReprParseTimestamp"
    refute ev =~ "\"time\""

    {le, _} = go_src!("le.muro", le_book())
    assert le =~ "func muroReprLe("
    refute le =~ "\"time\""
  end

  test "number helpers are emitted only when a shape uses them" do
    {src, _} = go_src!("shapes.muro", @shapes)
    refute src =~ "muroReprDecNum"

    {ev, _} = go_src!("event.muro", event_book())
    refute ev =~ "muroReprDecNum"

    for path <- ["examples/repr.muro", "examples/repr_names.muro"] do
      refute render!(path) =~ "muroReprDecNum"
    end

    {num, _} = go_src!("num.muro", number_book())
    assert num =~ "func muroReprDecNum"
    assert num =~ "func DecodeQty"
    refute num =~ "muroReprDecRounded"
    refute num =~ "muroReprEncRounded"
    refute num =~ "\"math\""
  end

  test "rounded helpers are emitted only for decimal rounded" do
    {round, _} = go_src!("round.muro", round_host_book())
    assert round =~ "func muroReprDecRounded"
    assert round =~ "func muroReprHalfEven"
    assert round =~ "func muroReprEncRounded"
    assert round =~ "\"math\""
  end

  test "a local Le is refused before a Go codec is written" do
    dir = fresh!()

    for {name, body} <- [{"unit.muro", "Unit"}, {"empty.muro", "Empty"}] do
      path = Path.join(dir, name)
      File.write!(path, local_le(body))
      assert {:error, msg} = Muro.Load.file(path)
      assert msg =~ "constructor box has 2 fields but the shape binds 1"

      assert {:ok, book} = Muro.Parser.parse(local_le(body))
      book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      assert {:error, msg} = Emit.Go.render(book, name, [])
      assert msg =~ "constructor box has 2 fields but the shape binds 1"
    end
  end

  test "a suc chain is added before the Le comparison" do
    {src, _} = go_src!("suc.muro", suc_le_book())

    assert src =~
             ~r/muroReprLe\(path, ReprAtom\("box"\), 1, "p", big\.NewInt\(1\), v\d+\)/

    assert src =~
             ~r/muroReprLe\(path, ReprAtom\("right"\), 1, "p", v\d+, big\.NewInt\(2\)\)/

    assert src =~
             ~s|muroReprLe(path, ReprAtom("lead"), 0, "bad", big.NewInt(2), big.NewInt(1))|

    assert src =~
             ~r/muroReprLe\(path, ReprAtom\("two"\), 1, "lo", big\.NewInt\(1\), v\d+\)/

    assert src =~
             ~r/muroReprLe\(path, ReprAtom\("two"\), 2, "hi", v\d+, big\.NewInt\(7\)\)/

    assert src =~
             ~r/muroReprLe\(path, ReprAtom\("gate"\), 1, "p", new\(big\.Int\)\.Add\(v\d+, big\.NewInt\(1\)\), big\.NewInt\(4\)\)/

    assert src =~
             ~r/muroReprLe\(path, ReprAtom\("both"\), 1, "p", new\(big\.Int\)\.Add\(v\d+, big\.NewInt\(1\)\), big\.NewInt\(6\)\)/

    assert src =~
             ~r/muroReprLe\(path, ReprAtom\("lh"\), 2, "p", new\(big\.Int\)\.Add\(v\d+, big\.NewInt\(1\)\), big\.NewInt\(3\)\)/
  end

  test "std Le of two earlier Nat fields is evidence in the Go codec" do
    {src, _} = go_src!("span.muro", span_le_book())
    assert src =~ ~s|muroReprLe(path, ReprAtom("span"), 2, "ord", v2, v4)|
    assert src =~ ~s|muroReprLe(path, ReprAtom("rev"), 2, "ord", v4, v2)|
    assert src =~ ~s|muroReprLe(path, ReprAtom("same"), 1, "ord", v0, v0)|
    assert src =~ ~s|muroReprLe(path, ReprAtom("chain"), 3, "ab", v2, v4)|
    assert src =~ ~s|muroReprLe(path, ReprAtom("chain"), 4, "bc", v4, v6)|
    assert src =~ ~s|muroReprLe(path, ReprAtom("tup"), 2, "ord", v2, v4)|
    assert src =~ ~s|muroReprLe(path, ReprAtom("band"), 2, "ord", v2, v4)|
    assert src =~ "SpanSpan{Lo: v2, Hi: v4, Ord: nil}"
    assert src =~ ~s|map[string]any{"lo": w0, "hi": w1}|
  end

  test "an erased field beside Le evidence emits with non-erased slot positions" do
    {src, _} = go_src!("le_erased.muro", erased_le_book())

    assert src =~ "return BoxMk{N: v0, Ok: nil}, nil"
    assert src =~ "return RecRec{N: v2, M: v4, Ok: nil}, nil"
    assert src =~ "return TupTup{X: v2, Ok: nil, Y: v4}, nil"
    assert src =~ ~s|muroReprLe(path, ReprAtom("mk"), 1, "ok", big.NewInt(1), v0)|
    assert src =~ ~s|muroReprLe(path, ReprAtom("rec"), 2, "ok", big.NewInt(1), v4)|
    assert src =~ ~s|muroReprLe(path, ReprAtom("tup"), 1, "ok", v2, big.NewInt(5))|
    assert src =~ "w0, e0 := muroReprEncNat(x.N)"
  end

  test "a book with no repr emits no codec" do
    src = render!("examples/half_ok.muro")
    refute src =~ "ReprError"
    refute src =~ "encoding/json"
  end

  test "the repr examples emit, and a session payload with a repr is still refused" do
    for path <- ["examples/repr.muro", "examples/repr_names.muro"] do
      src = render!(path)
      assert src =~ "func Decode"
      assert src =~ "func Encode"
    end

    {:ok, book} =
      Muro.Parser.parse("""
      data Bool : Type where
        true  : Bool
        false : Bool

      repr Bool := boolean

      session s := send Bool end
      """)

    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:error, "go: repr payload"} = Emit.Go.render(book, "s.muro", [])
  end

  describe "against the Elixir codec" do
    @describetag skip: if(@have_go, do: false, else: "go is not available")

    test "decimal rounded agrees with the Elixir codec" do
      check(
        {"round.muro", round_host_book()},
        [
          dec("shift", "Shift", 7.5),
          dec("shift", "Shift", 23 / 3),
          dec("shift", "Shift", 0.1 + 0.2),
          dec("tie", "Tie", 1.25),
          dec("cents", "Cents", 1.375),
          dec("cents", "Cents", 1.125),
          dec("whole", "Whole", 2.0),
          dec("shift", "Shift", 2),
          dec("shift", "Shift", "2"),
          dec("shift", "Shift", -0.0),
          dec("dust", "Dust", 1.2345678901234568e-5),
          dec("loose", "Loose", 0.3501),
          dec("money", "Money", -7.5),
          dec("money", "Money", -(23 / 3)),
          dec("sign", "Sign", -1.25),
          dec("sign_cents", "SignCents", -1.375),
          dec("money", "Money", -0.0),
          dec("shift", "Shift", "7.666"),
          dec("shift", "Shift", "0.30"),
          dec("shift", "Shift", "7.50"),
          dec("shift", "Shift", "1e-7"),
          dec("shift", "Shift", true),
          dec("shift", "Shift", -7.5),
          dec("tight", "Tight", 7.5),
          dec("room", "Room", 7.5),
          dec("room", "Room", 23 / 3),
          dec("wide", "Wide", 10000.5)
        ],
        """
        // 0.30000000000000004 is the float64 value of 0.1 + 0.2.
        // A Go constant addition of those two literals is folded to a different bit.
        fine, tab, ferr := DecodeFine(0.30000000000000004, nil)
        if ferr != nil {
        \tt.Fatal(ferr)
        }
        if fine.(FineFine).F0.Cmp(mustBig("300000000000000044")) != 0 {
        \tt.Fatalf("sum %s", fine.(FineFine).F0)
        }
        _, eerr := EncodeFine(fine, tab)
        if eerr == nil {
        \tt.Fatal("encode of the rounded sum should be not_exact_decimal")
        }
        tiny, _, terr := DecodeFine(1.2345678901234568e-5, nil)
        if terr != nil {
        \tt.Fatal(terr)
        }
        if tiny.(FineFine).F0.Cmp(mustBig("12345678901235")) != 0 {
        \tt.Fatalf("tiny %s", tiny.(FineFine).F0)
        }
        _, gerr := EncodeFine(FineFine{F0: mustBig("100000000000000000")}, nil)
        var gre *ReprError
        if !errors.As(gerr, &gre) || gre.Reason != "not_exact_decimal" {
        \tt.Fatalf("grain %v", gerr)
        }
        drift, _, derr := DecodeFine(0.1, nil)
        if derr != nil {
        \tt.Fatal(derr)
        }
        if drift.(FineFine).F0.Cmp(mustBig("100000000000000006")) != 0 {
        \tt.Fatalf("0.1 %s", drift.(FineFine).F0)
        }
        _, cerr := EncodeCoarse(CoarseCoarse{F0: mustBig("76700000000000000")}, nil)
        var cre *ReprError
        if !errors.As(cerr, &cre) || cre.Reason != "not_exact_decimal" {
        \tt.Fatalf("coarse %v", cerr)
        }
        back, _, berr := DecodeCoarse(7.67, nil)
        if berr != nil {
        \tt.Fatal(berr)
        }
        if back.(CoarseCoarse).F0.Cmp(mustBig("76699999999999999")) != 0 {
        \tt.Fatalf("7.67 %s", back.(CoarseCoarse).F0)
        }
        """
      )
    end

    test "suc chains in Le evidence agree with the Elixir codec" do
      check(
        {"suc.muro", suc_le_book()},
        [
          dec("box", "Box", %{"n" => 0}),
          dec("box", "Box", %{"n" => "x"}),
          dec("box", "Box", %{"n" => 1}),
          dec("box", "Box", %{"n" => 8}),
          dec("gate", "Gate", %{"n" => "x"}),
          dec("gate", "Gate", %{"n" => 4}),
          dec("gate", "Gate", %{"n" => 3}),
          dec("gate", "Gate", %{"n" => 0}),
          dec("right", "Right", %{"n" => 3}),
          dec("right", "Right", %{"n" => 2}),
          dec("both", "Both", {6}),
          dec("both", "Both", {5}),
          dec("lead", "Lead", %{"n" => "x"}),
          dec("lead", "Lead", %{"n" => 9}),
          dec("two", "Two", %{"n" => 0}),
          dec("two", "Two", %{"n" => 8}),
          dec("two", "Two", %{"n" => 3}),
          dec("later", "Later", %{"a" => 0, "b" => 3}),
          dec("later", "Later", %{"a" => 7, "b" => 2})
        ],
        ""
      )
    end

    test "examples/repr.muro: shapes, errors, and decode, run, encode" do
      a = {"examples/repr.muro", File.read!("examples/repr.muro")}

      cases =
        [
          dec("bool", "Bool", true),
          dec("bool", "Bool", false),
          dec("bool", "Bool", 1),
          dec("bool", "Bool", nil),
          dec("entry", "Entry", %{"id" => 3, "enabled" => true}),
          dec("entry", "Entry", %{"id" => 3, "enabled" => false}),
          dec("entry", "Entry", %{"id" => 3}),
          dec("entry", "Entry", %{"id" => 3, "enabled" => 1}),
          dec("entry", "Entry", %{"id" => 3, "enabled" => nil}),
          dec("entry", "Entry", %{"id" => -1}),
          dec("entry", "Entry", %{"id" => "x"}),
          dec("entry", "Entry", %{"id" => 2.5}),
          dec("entry", "Entry", %{"enabled" => true}),
          dec("entry", "Entry", %{"id" => 1, "zzz" => 1, "aaa" => 2}),
          dec("entry", "Entry", %{"id" => 123_456_789_012_345_678_901_234_567_890}),
          dec("entry", "Entry", 5),
          dec("entry", "Entry", nil),
          dec("shape", "Shape", %{"kind" => "circle", "r" => 4}),
          dec("shape", "Shape", %{"kind" => "square", "side" => 2}),
          dec("shape", "Shape", nil),
          dec("shape", "Shape", %{"kind" => "tri", "r" => 1}),
          dec("shape", "Shape", %{"kind" => "circle", "r" => -4}),
          dec("shape", "Shape", %{"kind" => "circle"}),
          dec("shape", "Shape", 7),
          dec("outcome", "Outcome", %{"status" => "on", "id" => 1}),
          dec("outcome", "Outcome", %{"status" => "off", "id" => 1}),
          dec("outcome", "Outcome", nil),
          run("entry", "Entry", %{"id" => 3, "enabled" => true}, {"toggle", "Toggle"}, "entry"),
          run("entry", "Entry", %{"id" => 3}, {"toggle", "Toggle"}, "entry"),
          run(
            "entry",
            "Entry",
            %{"id" => 3, "enabled" => true},
            {"describe", "Describe"},
            "outcome"
          ),
          run(
            "entry",
            "Entry",
            %{"id" => 3, "enabled" => false},
            {"describe", "Describe"},
            "outcome"
          ),
          run("entry", "Entry", %{"id" => 3}, {"describe", "Describe"}, "outcome"),
          run("shape", "Shape", %{"kind" => "circle", "r" => 9}, {"widen", "Widen"}, "shape")
        ]

      check(a, cases, "")
    end

    test "examples/repr_names.muro: interned names, preset tables, and map_of" do
      a = {"examples/repr_names.muro", File.read!("examples/repr_names.muro")}

      wire = %{
        "*" => [%{"relation" => "*", "read" => true}],
        "auth" => [%{"relation" => "token", "read" => false}]
      }

      cases =
        [
          dec("template", "Template", wire),
          dec("template", "Template", wire, ["token", "auth"]),
          dec("template", "Template", wire, ["zzz"]),
          dec("template", "Template", %{}),
          dec("template", "Template", %{"auth" => []}),
          dec("template", "Template", %{"" => []}),
          dec("template", "Template", %{"auth" => [%{"relation" => "x", "read" => 1}]}),
          dec("template", "Template", %{"auth" => [%{"relation" => "x"}]}),
          dec("template", "Template", %{"auth" => [%{"relation" => "x", "read" => nil}]}),
          dec("template", "Template", %{"auth" => [%{"relation" => 5}]}),
          dec("template", "Template", %{
            "auth" => [%{"relation" => "x", "read" => true, "z" => 1}]
          }),
          dec("template", "Template", %{"auth" => :bad}),
          dec("template", "Template", %{:a => []}),
          dec("template", "Template", %{1 => [], "a" => []}),
          dec("template", "Template", [1]),
          run("template", "Template", wire, {"reads_off", "ReadsOff"}, "template"),
          run("template", "Template", wire, {"reads_off", "ReadsOff"}, "template", [
            "token",
            "auth"
          ])
        ]

      check(a, cases, "")
    end

    test "every shape: tuple, choice, newtype, optional, nullable, open maps, else, map_of" do
      a = {"shapes.muro", @shapes}

      cases =
        [
          dec("pt", "Pt", {:pt, 3, true}),
          dec("pt", "Pt", {:pt, 3, 99}),
          dec("pt", "Pt", {:pt, 3, nil}),
          dec("pt", "Pt", {:nope, 3, true}),
          dec("pt", "Pt", {:pt, 3}),
          dec("pt", "Pt", {:pt, -3, true}),
          dec("pt", "Pt", [:pt, 3, true]),
          dec("key", "Key", "*"),
          dec("key", "Key", "auth"),
          dec("key", "Key", ""),
          dec("key", "Key", {:b, "auth"}),
          dec("key", "Key", {:b, 5}),
          dec("key", "Key", {:b, "*"}),
          dec("key", "Key", 5),
          dec("key", "Key", "auth", ["x", "auth"]),
          dec("key", "Key", {:b, "auth"}, ["a", "b", "c", "d", "e", "f", "g", "h", "auth"]),
          dec("cfg", "Cfg", %{"n" => 1, "l" => [1, 2, 3]}),
          dec("cfg", "Cfg", %{:a => true, "n" => nil, "l" => []}),
          dec("cfg", "Cfg", %{:a => nil, "n" => "bad", "l" => [1]}),
          dec("cfg", "Cfg", %{:a => 1, "n" => 1, "l" => []}),
          dec("cfg", "Cfg", %{"n" => 1, "l" => [1, -2]}),
          dec("cfg", "Cfg", %{"n" => 1, "l" => :improper}),
          dec("cfg", "Cfg", %{"n" => 1}),
          dec("cfg", "Cfg", %{"n" => 1, "l" => [], "x" => 1}),
          dec("bag", "Bag", %{}),
          dec("bag", "Bag", %{1 => true, 2 => false}),
          dec("bag", "Bag", %{2 => false, 1 => true}),
          dec("bag", "Bag", %{-1 => true, "x" => false}),
          dec("bag", "Bag", %{1 => true, "x" => 5}),
          dec("bag", "Bag", %{1 => true, 1.5 => false}),
          dec("bag", "Bag", [1]),
          dec("open", "Open", %{:id => 1}),
          dec("open", "Open", %{:id => 1, "read" => true}),
          dec("open", "Open", %{:id => 1, "read" => nil}),
          dec("open", "Open", %{:id => 1, "other" => 1, :extra => 2}),
          dec("open", "Open", %{:id => 1, :read => true}),
          dec("open", "Open", %{:id => 1, "read" => true, :read => false}),
          dec("open", "Open", %{"id" => 1}),
          dec("open", "Open", %{"id" => 1, "read" => true}),
          dec("open", "Open", %{}),
          dec("pat", "Pat", %{"key" => "auth", "on" => true}),
          dec("pat", "Pat", %{"key" => {:b, "auth"}, "on" => false}),
          dec("pat", "Pat", %{"key" => "auth", "on" => 1}),
          dec("pat", "Pat", %{"key" => "auth"}),
          dec("table", "Table", %{"*" => true, "a" => false, "b" => true}),
          dec("table", "Table", %{"a" => true}, ["a"]),
          dec("table", "Table", %{"a" => true, "b" => 1}, ["a"]),
          dec("table", "Table", %{"a" => true, 7 => true})
        ]

      check(a, cases, "")
    end

    test "a book with sessions, runs, data, and repr is one package" do
      cases =
        [
          dec("entry", "Entry", %{"id" => 3, "enabled" => true}),
          dec("entry", "Entry", %{"id" => 3}),
          dec("entry", "Entry", %{"id" => "x"}),
          run("entry", "Entry", %{"id" => 3, "enabled" => true}, {"bump", "Bump"}, "entry"),
          run("entry", "Entry", %{"id" => 0}, {"bump", "Bump"}, "entry")
        ]

      check({"both.muro", @both}, cases, "_ = NewPing()\n")
    end

    test "encode refusals, table helpers, and a table that is never changed" do
      extra = """
      t.Run("encode refuses a missing name, a bad table, and a nil nat", func(t *testing.T) {
      \ttab, err := NewReprTable("a")
      \tif err != nil {
      \t\tt.Fatal(err)
      \t}
      \tif _, err := EncodeKey(Named(big.NewInt(1)), tab); err == nil || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("missing name: %v", err)
      \t}
      \tif _, err := EncodeKey(Named(big.NewInt(0)), nil); err == nil || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("nil table: %v", err)
      \t}
      \tif _, err := EncodeKey(Named(nil), tab); err == nil || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("nil nat: %v", err)
      \t}
      \tif _, err := EncodeKey(nil, tab); err == nil || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("nil value: %v", err)
      \t}
      \tif _, err := EncodeKey(Wild(), nil); err != nil {
      \t\tt.Fatalf("wild needs no name: %v", err)
      \t}
      \t// "*" is reserved by the wild arm, so a table that holds it is refused.
      \tstar, _ := NewReprTable("*")
      \tif _, err := EncodeKey(Named(big.NewInt(0)), star); err == nil || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("reserved name: %v", err)
      \t}
      })

      t.Run("a string that is not UTF-8 is not a name", func(t *testing.T) {
      	_, _, err := DecodeKey(string([]byte{255, 254}), nil)
      	var re *ReprError
      	if !errors.As(err, &re) || re.Reason != "not_string" {
      		t.Fatalf("%v", err)
      	}
      })

      t.Run("a table is never changed and a duplicate name is refused", func(t *testing.T) {
      \ttab, err := NewReprTable("a", "b")
      \tif err != nil {
      \t\tt.Fatal(err)
      \t}
      \tgot, next, err := DecodeKey("c", tab)
      \tif err != nil {
      \t\tt.Fatal(err)
      \t}
      \tif tab.Len() != 2 || next.Len() != 3 {
      \t\tt.Fatalf("lens %d %d", tab.Len(), next.Len())
      \t}
      \tif n, ok := got.(KeyNamed); !ok || n.F0.Cmp(big.NewInt(2)) != 0 {
      \t\tt.Fatalf("%T %v", got, got)
      \t}
      \tif i, ok := next.Index("c"); !ok || i != 2 {
      \t\tt.Fatalf("index %d %v", i, ok)
      \t}
      \tif name, ok := next.Name(2); !ok || name != "c" {
      \t\tt.Fatalf("name %q %v", name, ok)
      \t}
      \tif _, ok := next.Name(3); ok {
      \t\tt.Fatal("name 3")
      \t}
      \tif _, err := NewReprTable("a", "a"); err == nil || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("duplicate: %v", err)
      \t}
      \tvar nilTable *ReprTable
      \tif nilTable.Len() != 0 || len(nilTable.Names()) != 0 {
      \t\tt.Fatal("nil table")
      \t}
      \t// A nil table is returned unchanged when the value interns no name.
      \t_, out, err := DecodeBool(true, nil)
      \tif err != nil {
      \t\tt.Fatal(err)
      \t}
      \tif out != nil {
      \t\tt.Fatalf("nil table became %v", out)
      \t}
      \tvar nilErr *ReprError
      \tif nilErr.Error() != "muro: repr" || nilErr.Unwrap() != nil {
      \t\tt.Fatal("nil error")
      \t}
      })

      t.Run("a refusal unwraps to ErrRepr and names the function", func(t *testing.T) {
      \t_, _, err := DecodePt(ReprTuple{ReprAtom("pt"), "x", true}, nil)
      \tvar re *ReprError
      \tif !errors.As(err, &re) || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("%v", err)
      \t}
      \tif re.Fun != "DecodePt" || re.Reason != "not_integer" || len(re.Path) != 1 {
      \t\tt.Fatalf("%+v", re)
      \t}
      \tif re.Error() == "" {
      \t\tt.Fatal("empty message")
      \t}
      })
      """

      check({"shapes.muro", @shapes}, [dec("pt", "Pt", {:pt, 1, true})], extra)
    end

    test "encode of a map_of whose wire key is a tuple is unhashable_key" do
      book = """
      data Bool : Type where
        true  : Bool
        false : Bool

      data List (A : Type) : Type where
        nil  : List A
        cons : A → List A → List A

      data Cell : Type where
        cell : Nat → Nat → Cell

      data Grid : Type where
        grid : List (Cell × Bool) → Grid

      repr Bool := boolean
      repr Cell := tuple { integer, integer }
      repr Grid := map_of Cell => Bool
      """

      extra = """
      t.Run("encode of a map_of with a tuple key is unhashable_key", func(t *testing.T) {
      \tcell := Cell_2(big.NewInt(1), big.NewInt(2))
      \tpair := MuroPair[Cell, Bool]{Fst: cell, Snd: True()}
      \tg := Grid_2(Cons[MuroPair[Cell, Bool]](pair, Nil[MuroPair[Cell, Bool]]()))
      \t_, err := EncodeGrid(g, nil)
      \tvar re *ReprError
      \tif !errors.As(err, &re) || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("%v", err)
      \t}
      \tif re.Reason != "unhashable_key" {
      \t\tt.Fatalf("reason %q", re.Reason)
      \t}
      })
      """

      check({"grid.muro", book}, [], extra)
    end

    test "an else fallback that rolls back interned names returns the original table" do
      book = """
      data Item : Type where
        item  : Nat → Nat → Item
        empty : Item

      data Box : Type where
        box : Item → Box

      repr Item := item => map { "name" => interned string, "n" => integer }
                 | empty => nil

      repr Box := map { "item" => Item else empty }
      """

      extra = """
      t.Run("else rollback keeps the original table pointer", func(t *testing.T) {
      \torig, err := NewReprTable("preset")
      \tif err != nil {
      \t\tt.Fatal(err)
      \t}
      \twire := map[any]any{"item": map[any]any{"name": "alice"}}
      \tgot, tab, err := DecodeBox(wire, orig)
      \tif err != nil {
      \t\tt.Fatal(err)
      \t}
      \tswitch x := got.(type) {
      \tcase BoxBox:
      \t\tif _, ok := x.F0.(ItemEmpty); !ok {
      \t\t\tt.Fatalf("expected empty item, got %T", x.F0)
      \t\t}
      \tdefault:
      \t\tt.Fatalf("expected box, got %T", got)
      \t}
      \tif tab != orig {
      \t\tt.Fatalf("else rollback lost the original table: %p %p", orig, tab)
      \t}
      \tif tab.Len() != 1 {
      \t\tt.Fatalf("len %d", tab.Len())
      \t}
      \t_, tab, err = DecodeBox(wire, nil)
      \tif err != nil {
      \t\tt.Fatal(err)
      \t}
      \tif tab != nil {
      \t\tt.Fatalf("else rollback of a nil table: %v", tab)
      \t}
      })
      """

      check({"box.muro", book}, [], extra)
    end

    test "a cyclic wire value does not overflow Error" do
      extra = """
      t.Run("a cyclic map is a clean ReprError and Error does not overflow", func(t *testing.T) {
      \tm := map[any]any{}
      \tm["self"] = m
      \t_, _, err := DecodeBool(m, nil)
      \tif err == nil {
      \t\tt.Fatal("expected error")
      \t}
      \tvar re *ReprError
      \tif !errors.As(err, &re) || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("%v", err)
      \t}
      \tmsg := err.Error()
      \tif msg == "" {
      \t\tt.Fatal("empty message")
      \t}
      \tif re.Reason != "not_boolean" {
      \t\tt.Fatalf("reason %q message %q", re.Reason, msg)
      \t}
      })

      t.Run("a cyclic list is a clean ReprError and Error does not overflow", func(t *testing.T) {
      \ts := []any{nil}
      \ts[0] = s
      \t_, _, err := DecodeBool(s, nil)
      \tif err == nil {
      \t\tt.Fatal("expected error")
      \t}
      \tvar re *ReprError
      \tif !errors.As(err, &re) || !errors.Is(err, ErrRepr) {
      \t\tt.Fatalf("%v", err)
      \t}
      \tif err.Error() == "" {
      \t\tt.Fatal("empty message")
      \t}
      })
      """

      check({"shapes.muro", @shapes}, [], extra)
    end

    test "an erased field beside Le evidence matches the Elixir codec" do
      check(
        {"le_erased.muro", erased_le_book()},
        [
          dec("box", "Box", 0),
          dec("box", "Box", 3),
          dec("box", "Box", "x"),
          dec("rec", "Rec", %{"n" => 4, "m" => 0}),
          dec("rec", "Rec", %{"n" => 4, "m" => 2}),
          dec("tup", "Tup", {6, 1}),
          dec("tup", "Tup", {5, 1}),
          dec("pick", "Pick", 0),
          dec("pick", "Pick", 2),
          dec("pick", "Pick", {1, 1}),
          dec("pick", "Pick", {1, 2}),
          dec("pick", "Pick", nil),
          dec("sure", "Sure", nil),
          dec("sure", "Sure", 0)
        ],
        ""
      )
    end

    test "Le of two earlier Nat fields matches the Elixir codec" do
      check(
        {"span.muro", span_le_book()},
        [
          dec("span", "Span", %{"lo" => 1, "hi" => 4}),
          dec("span", "Span", %{"lo" => 5, "hi" => 2}),
          dec("span", "Span", %{"lo" => "x", "hi" => 4}),
          dec("rev", "Rev", %{"lo" => 4, "hi" => 1}),
          dec("rev", "Rev", %{"lo" => 1, "hi" => 4}),
          dec("same", "Same", 0),
          dec("same", "Same", 7),
          dec("chain", "Chain", %{"a" => 1, "b" => 2, "c" => 3}),
          dec("chain", "Chain", %{"a" => 2, "b" => 1, "c" => 0}),
          dec("chain", "Chain", %{"a" => 1, "b" => 2, "c" => 0}),
          dec("tup", "Tup", {1, 4}),
          dec("tup", "Tup", {5, 2}),
          dec("pick", "Pick", %{"lo" => 1, "hi" => 4}),
          dec("pick", "Pick", %{"lo" => 5, "hi" => 1}),
          dec("pick", "Pick", nil)
        ],
        ""
      )
    end

    test "Le evidence and the new shapes match the Elixir codec" do
      check(
        {"le.muro", le_book()},
        [
          dec("recipe", "Recipe", %{"baseQuantity" => 0}),
          dec("recipe", "Recipe", %{"baseQuantity" => 360}),
          dec("recipe", "Recipe", %{"baseQuantity" => "x"}),
          dec("wrap", "Wrap", %{"item" => %{"baseQuantity" => 0}}),
          dec("wrap", "Wrap", %{"item" => %{"baseQuantity" => "x"}}),
          dec("wrap", "Wrap", %{"item" => %{"baseQuantity" => 360}}),
          dec("qty", "Qty", 0),
          dec("qty", "Qty", 4),
          dec("trip", "Trip", {5, 7}),
          dec("z", "Z", 0),
          dec("z", "Z", 4),
          dec("sure", "Sure", nil),
          dec("sure", "Sure", %{}),
          dec("never", "Never", %{"n" => 9}),
          dec("ok", "Ok", %{"n" => 9}),
          dec("shape", "Shape", %{"n" => 0}),
          dec("shape", "Shape", %{"n" => 3}),
          dec("shape", "Shape", nil)
        ],
        ""
      )

      stamp = "2026-12-09T23:00:00Z"

      check(
        {"event.muro", event_book()},
        [
          dec("event", "Event", %{"when" => stamp, "qty" => "000360", "mins" => stamp}),
          dec("event", "Event", %{
            "when" => "2026-12-09T23:00:00.000Z",
            "qty" => "00",
            "mins" => "2026-12-09T23:00:00.0Z"
          }),
          dec("event", "Event", %{
            "when" => "2026-12-09T23:00:00.500Z",
            "qty" => "1",
            "mins" => stamp
          }),
          dec("event", "Event", %{"when" => stamp, "qty" => "360.000 ", "mins" => stamp}),
          dec("event", "Event", %{"when" => "2026-12-09T23:00:00", "qty" => "1", "mins" => stamp}),
          dec("event", "Event", %{"when" => "2026-12-09", "qty" => "1", "mins" => stamp}),
          dec("event", "Event", %{"when" => "1969-12-31T23:59:59Z", "qty" => "1", "mins" => stamp}),
          dec("event", "Event", %{
            "when" => "1970-01-01T00:00:00+01:00",
            "qty" => "1",
            "mins" => stamp
          }),
          dec("event", "Event", %{
            "when" => "2026-12-09T23:00:00+02:00",
            "qty" => "1",
            "mins" => "2026-12-09T21:00:00Z"
          }),
          dec("event", "Event", %{
            "when" => "2026-12-09T23:00:00-06:00",
            "qty" => "1",
            "mins" => "2026-12-10T05:00:00Z"
          }),
          dec("event", "Event", %{"when" => stamp, "qty" => "1", "mins" => "2026-12-09T23:00:30Z"}),
          dec("event", "Event", %{
            "when" => "2024-02-29T00:00:00Z",
            "qty" => "1",
            "mins" => "2024-02-29T00:00:00Z"
          }),
          dec("event", "Event", %{
            "when" => "2025-02-29T00:00:00Z",
            "qty" => "1",
            "mins" => stamp
          }),
          dec("nat", "Nat", stamp),
          dec("nat", "Nat", "2026-12-09T23:00:00+02:00"),
          dec("nat", "Nat", "2026-12-09T23:00:00-06:00"),
          dec("nat", "Nat", "1969-12-31T23:00:00-02:00"),
          dec("nat", "Nat", "1970-01-01T00:00:00Z"),
          dec("nat", "Nat", "9999-12-31T23:59:59Z"),
          dec("nat", "Nat", "2026-12-09T23:00:00"),
          dec("mins", "Mins", stamp),
          dec("mins", "Mins", "2026-12-09T23:00:30Z"),
          dec("digits", "Digits", "000360"),
          dec("digits", "Digits", "00"),
          dec("digits", "Digits", "360"),
          dec("digits", "Digits", "360.000 ")
        ],
        ""
      )
    end

    test "wide, decimal, and signed numbers agree with the Elixir codec" do
      check(
        {"num.muro", number_book()},
        [
          dec("plain", "Plain", 1_000_001),
          dec("plain", "Plain", 0),
          dec("wide", "Wide", 1_200_000),
          dec("wide", "Wide", 100_000_000_000_000_000_000),
          dec("wide", "Wide", "x"),
          dec("capped", "Capped", 10),
          dec("capped", "Capped", 11),
          dec("bound", "Bound", 1_000_001),
          dec("bound", "Bound", 1_000_002),
          dec("item", "Item", "48123456"),
          dec("item", "Item", "00"),
          dec("item", "Item", "-3"),
          dec("item", "Item", "-0"),
          dec("old_text", "OldText", "-1"),
          dec("old_text", "OldText", "1000001"),
          dec("qty", "Qty", 0.35),
          dec("qty", "Qty", "0.350"),
          dec("qty", "Qty", "0.3500"),
          dec("qty", "Qty", "0.3501"),
          dec("qty", "Qty", 0.3501),
          dec("qty", "Qty", 2),
          dec("qty", "Qty", "2"),
          dec("qty", "Qty", 1.0),
          dec("qty", "Qty", 1200),
          dec("qty", "Qty", "1e-7"),
          dec("qty", "Qty", " 1"),
          dec("qty", "Qty", "+1"),
          dec("qty", "Qty", "1."),
          dec("qty", "Qty", -1),
          dec("wide_qty", "WideQty", 1200),
          dec("text", "Text", "0.350"),
          dec("text", "Text", "2"),
          dec("text", "Text", "-1"),
          dec("text", "Text", "0.3500"),
          dec("text_only", "TextOnly", 12),
          dec("cents", "Cents", "12.5"),
          dec("sign", "Sign", -3),
          dec("sign", "Sign", 3),
          dec("sign", "Sign", 0),
          dec("sign", "Sign", -0.0),
          dec("sign", "Sign", "-0"),
          dec("sign", "Sign", 1_000_001),
          dec("sign_text", "SignText", "-0"),
          dec("sign_text", "SignText", "-3"),
          dec("sign_text", "SignText", "3"),
          dec("money", "Money", "-12.50"),
          dec("money", "Money", "12.50"),
          dec("money", "Money", "-0.00"),
          dec("money", "Money", -0.0),
          dec("money", "Money", -12.5),
          dec("money", "Money", "-0.000"),
          dec("money_text", "MoneyText", "-12.50"),
          dec("money_text", "MoneyText", "12.5"),
          dec("wide_dec", "WideDec", "900719925474099.3"),
          dec("wide_text", "WideText", "900719925474099.3"),
          dec("signed_wide", "SignedWide", -1_200_000),
          dec("signed_wide", "SignedWide", 1_200_000),
          dec("signed_to", "SignedTo", 12),
          dec("signed_to", "SignedTo", -13),
          dec("cap_qty", "CapQty", 2),
          dec("cap_qty", "CapQty", 3)
        ],
        """
        tiny, _, terr := DecodeTiny(1e-7, nil)
        if terr != nil {
        \tt.Fatal(terr)
        }
        if tiny.(TinyTiny).F0.Cmp(big.NewInt(1)) != 0 {
        \tt.Fatalf("mag %s", tiny.(TinyTiny).F0)
        }
        tw, terr := EncodeTiny(tiny, nil)
        if terr != nil {
        \tt.Fatal(terr)
        }
        tf, tok := tw.(float64)
        if !tok || tf != 1e-7 {
        \tt.Fatalf("wire %v %T", tw, tw)
        }
        back, berr := EncodeSign(SignNeg{F0: big.NewInt(0)}, nil)
        if berr != nil {
        \tt.Fatal(berr)
        }
        if back != int64(0) {
        \tt.Fatalf("enc0 %v %T", back, back)
        }
        _, eerr := EncodeWideDec(WideDecWideDec{F0: mustBig("9007199254740993")}, nil)
        if eerr == nil || !strings.Contains(eerr.Error(), "not_exact_decimal") {
        \tt.Fatalf("exact %v", eerr)
        }
        """
      )
    end
  end

  defp span_le_book do
    """
    import "std:le.muro"
    data Span : Type where
      span : Π (lo : Nat) → Π (hi : Nat) → Π (ord : Le lo hi) → Span
    data Rev : Type where
      rev : Π (lo : Nat) → Π (hi : Nat) → Π (ord : Le hi lo) → Rev
    data Same : Type where
      same : Π (n : Nat) → Π (ord : Le n n) → Same
    data Chain : Type where
      chain : Π (a : Nat) → Π (b : Nat) → Π (c : Nat) → Π (ab : Le a b) → Π (bc : Le b c) → Chain
    data Tup : Type where
      tup : Π (lo : Nat) → Π (hi : Nat) → Π (ord : Le lo hi) → Tup
    data Pick : Type where
      band : Π (lo : Nat) → Π (hi : Nat) → Π (ord : Le lo hi) → Pick
      none : Pick
    repr Span := map { "lo" => integer, "hi" => integer }
    repr Rev := map { "lo" => integer, "hi" => integer }
    repr Same := integer
    repr Chain := map { "a" => integer, "b" => integer, "c" => integer }
    repr Tup := tuple { integer, integer }
    repr Pick := band => map { "lo" => integer, "hi" => integer } | none => nil
    """
  end

  defp local_le(body) do
    """
    def Le : spec Π (m : Nat) → Π (n : Nat) → Type :=
      λ (m : Nat) → λ (n : Nat) → #{body}
    data Box : Type where
      box : Π (n : Nat) → Π (p : Le 1 n) → Box
    repr Box := map { "n" => integer }
    """
  end

  defp suc_le_book do
    """
    import "std:le.muro"
    data Box : Type where
      box : Π (n : Nat) → Π (p : Le (suc 0) n) → Box
    data Gate : Type where
      gate : Π (n : Nat) → Π (p : Le (suc n) 4) → Gate
    data Right : Type where
      right : Π (n : Nat) → Π (p : Le n (suc (suc 0))) → Right
    data Both : Type where
      both : Π (n : Nat) → Π (p : Le (suc n) (suc 5)) → Both
    data Lead : Type where
      lead : Π (bad : Le (suc (suc 0)) (suc 0)) → Π (n : Nat) → Lead
    data Two : Type where
      two : Π (n : Nat) → Π (lo : Le (suc 0) n) → Π (hi : Le n (suc (suc 5))) → Two
    data Later : Type where
      lh : Π (a : Nat) → Π (b : Nat) → Π (p : Le (suc b) 3) → Later
    repr Box := map { "n" => integer }
    repr Gate := map { "n" => integer }
    repr Right := map { "n" => integer }
    repr Both := tuple { integer }
    repr Lead := map { "n" => integer }
    repr Two := map { "n" => integer }
    repr Later := map { "a" => integer, "b" => integer }
    """
  end

  defp le_book do
    """
    import "std:le.muro"
    data Recipe : Type where
      recipe : Π (base : Nat) → Π (pos : Le 1 base) → Recipe
    data Wrap : Type where
      wrap : Π (r : Recipe) → Wrap
    data Qty : Type where
      qty : Π (n : Nat) → Π (ok : Le 1 n) → Qty
    data Trip : Type where
      trip : Π (a : Nat) → Π (ok : Le 0 a) → Π (b : Nat) → Trip
    data Z : Type where
      z : Π (n : Nat) → Π (ok : Le 0 n) → Z
    data Sure : Type where
      yes : Π (ok : Le 0 1) → Sure
    data Never : Type where
      never : Π (n : Nat) → Π (no : Le 5 3) → Never
    data Ok : Type where
      kept : Π (n : Nat) → Π (yes : Le 3 5) → Ok
    data Shape : Type where
      box : Π (n : Nat) → Π (ok : Le 1 n) → Shape
      none : Shape
    repr Recipe := map { "baseQuantity" => integer }
    repr Wrap := map { "item" => Recipe }
    repr Qty := integer
    repr Trip := tuple { integer, integer }
    repr Z := integer
    repr Sure := nil
    repr Never := map { "n" => integer }
    repr Ok := map { "n" => integer }
    repr Shape := box => map { "n" => integer } | none => nil
    """
  end

  defp event_book do
    """
    data Event : Type where
      event : Π (when : Nat) → Π (qty : Nat) → Π (mins : Nat) → Event
    data Mins : Type where
      mins : Nat → Mins
    data Digits : Type where
      digits : Nat → Digits
    repr Event := map { "when" => timestamp, "qty" => integer string, "mins" => timestamp minutes }
    repr Mins := timestamp minutes
    repr Digits := integer string
    repr Nat := timestamp
    """
  end

  defp number_book do
    """
    data Sign : Type where
      neg : Nat → Sign
      pos : Nat → Sign
    data SignText : Type where
      neg_text : Nat → SignText
      pos_text : Nat → SignText
    data Plain : Type where
      plain : Nat → Plain
    data Wide : Type where
      wide_n : Nat → Wide
    data Capped : Type where
      capped : Nat → Capped
    data Bound : Type where
      bound : Nat → Bound
    data Item : Type where
      item : Nat → Item
    data OldText : Type where
      old_text : Nat → OldText
    data Text : Type where
      text : Nat → Text
    data TextOnly : Type where
      text_only : Nat → TextOnly
    data Qty : Type where
      qty : Nat → Qty
    data WideQty : Type where
      wide_qty : Nat → WideQty
    data Cents : Type where
      cents : Nat → Cents
    data Tiny : Type where
      tiny : Nat → Tiny
    data Money : Type where
      owe : Nat → Money
      have : Nat → Money
    data MoneyText : Type where
      owe_text : Nat → MoneyText
      have_text : Nat → MoneyText
    data WideDec : Type where
      wide_dec : Nat → WideDec
    data WideText : Type where
      wide_text : Nat → WideText
    data SignedWide : Type where
      neg_wide : Nat → SignedWide
      pos_wide : Nat → SignedWide
    data SignedTo : Type where
      neg_to : Nat → SignedTo
      pos_to : Nat → SignedTo
    data CapQty : Type where
      cap_qty : Nat → CapQty
    repr Plain := integer
    repr Wide := integer wide
    repr Capped := integer to 10
    repr Bound := integer to 1000001
    repr Item := integer string wide
    repr OldText := integer string
    repr Text := decimal string 3
    repr TextOnly := decimal string 3
    repr Qty := decimal 3
    repr WideQty := decimal 3 wide
    repr Cents := decimal string 2
    repr Tiny := decimal 7
    repr Sign := signed
    repr SignText := signed string
    repr Money := signed decimal 2
    repr MoneyText := signed decimal string 2
    repr WideDec := decimal 1 wide
    repr WideText := decimal string 1 wide
    repr SignedWide := signed wide
    repr SignedTo := signed to 12
    repr CapQty := decimal 3 to 2000
    """
  end

  # -- cases ------------------------------------------------------------------

  defp dec(ex, go, wire, preset \\ nil), do: %{dec: ex, gdec: go, wire: wire, preset: preset}

  defp run(ex, go, wire, {run_ex, run_go}, enc_ex, preset \\ nil) do
    %{
      dec: ex,
      gdec: go,
      wire: wire,
      preset: preset,
      run: {run_ex, run_go},
      enc: enc_ex
    }
  end

  defp check({name, text}, cases, extra) do
    dir = fresh!()
    path = Path.join(dir, Path.basename(name))
    File.write!(path, text)
    {:ok, book} = Muro.Load.file(path)
    mod = Module.concat(__MODULE__, "Book#{System.unique_integer([:positive])}")
    elixir = Emit.emit_module(mod, book)
    compile!(elixir, mod)

    rows =
      Enum.map(cases, fn c ->
        expected = expected(mod, c)
        {c, expected}
      end)

    {src, _} = go_src_of(book, path)
    go_check(src, test_src(rows, extra))
  end

  # The outcome of one case in the Elixir codec, as text both sides share.
  defp expected(mod, c) do
    table =
      if c.preset,
        do: apply(mod, :muro_repr_table_new, [c.preset]),
        else: apply(mod, :muro_repr_table_new, [])

    case apply(mod, :"decode_#{c.dec}", [c.wire, table]) do
      {:ok, v, t} ->
        {enc, v} =
          case Map.get(c, :run) do
            nil -> {c.dec, v}
            {run, _} -> {c.enc, apply(mod, String.to_atom(run), [v])}
          end

        wire = apply(mod, :"encode_#{enc}", [v, t])
        names = apply(mod, :muro_repr_table_names, [t])
        "ok " <> show(wire) <> " " <> show(names)

      {:error, {path, reason}} ->
        "error " <> show(path) <> " " <> reason_text(reason)
    end
  end

  defp reason_text(reason) when is_atom(reason), do: Atom.to_string(reason)

  defp reason_text(reason) when is_tuple(reason) do
    [name | args] = Tuple.to_list(reason)
    Enum.join([Atom.to_string(name) | Enum.map(args, &show/1)], " ")
  end

  # The printing `muroReprShow` does in the emitted file.
  defp show(nil), do: "nil"
  defp show(true), do: "true"
  defp show(false), do: "false"
  defp show(a) when is_atom(a), do: ":" <> Atom.to_string(a)
  defp show(n) when is_integer(n), do: Integer.to_string(n)
  defp show(f) when is_float(f), do: Float.to_string(f)
  defp show(s) when is_binary(s), do: inspect(s)

  defp show(t) when is_tuple(t),
    do: "{" <> Enum.map_join(Tuple.to_list(t), ", ", &show/1) <> "}"

  defp show(l) when is_list(l), do: "[" <> Enum.map_join(l, ", ", &show/1) <> "]"

  defp show(m) when is_map(m) do
    body =
      m
      |> Enum.sort_by(fn {k, _} -> {k, is_float(k)} end)
      |> Enum.map_join(", ", fn {k, v} -> show(k) <> " => " <> show(v) end)

    "%{" <> body <> "}"
  end

  # -- Go side ---------------------------------------------------------------------

  defp go_lit(nil), do: "nil"
  defp go_lit(true), do: "true"
  defp go_lit(false), do: "false"
  defp go_lit(a) when is_atom(a), do: "ReprAtom(#{Session.string_lit(Atom.to_string(a))})"

  defp go_lit(n) when is_integer(n) do
    if abs(n) < 9_000_000_000_000_000_000,
      do: "int64(#{n})",
      else: "mustBig(\"#{n}\")"
  end

  defp go_lit(f) when is_float(f), do: "float64(#{Float.to_string(f)})"
  defp go_lit(s) when is_binary(s), do: Session.string_lit(s)

  defp go_lit(t) when is_tuple(t),
    do: "ReprTuple{" <> Enum.map_join(Tuple.to_list(t), ", ", &go_lit/1) <> "}"

  defp go_lit(l) when is_list(l), do: "[]any{" <> Enum.map_join(l, ", ", &go_lit/1) <> "}"

  defp go_lit(m) when is_map(m) do
    "map[any]any{" <>
      Enum.map_join(m, ", ", fn {k, v} -> go_lit(k) <> ": " <> go_lit(v) end) <> "}"
  end

  defp round_host_book do
    """
    data Shift : Type where
      shift : Nat → Shift
    data Fine : Type where
      fine : Nat → Fine
    data Tie : Type where
      tie : Nat → Tie
    data Cents : Type where
      cents : Nat → Cents
    data Whole : Type where
      whole : Nat → Whole
    data Dust : Type where
      dust : Nat → Dust
    data Loose : Type where
      loose : Nat → Loose
    data Money : Type where
      owe : Nat → Money
      have : Nat → Money
    data Sign : Type where
      down : Nat → Sign
      up : Nat → Sign
    data SignCents : Type where
      owe_c : Nat → SignCents
      have_c : Nat → SignCents
    data Tight : Type where
      tight : Nat → Tight
    data Room : Type where
      room : Nat → Room
    data Wide : Type where
      wide : Nat → Wide
    data Coarse : Type where
      coarse : Nat → Coarse
    repr Shift := decimal 2 rounded
    repr Fine := decimal 18 rounded wide
    repr Tie := decimal 1 rounded
    repr Cents := decimal 2 rounded
    repr Whole := decimal 3 rounded
    repr Dust := decimal 2 rounded
    repr Loose := decimal 3 rounded
    repr Money := signed decimal 2 rounded
    repr Sign := signed decimal 1 rounded
    repr SignCents := signed decimal 2 rounded
    repr Tight := decimal 2 rounded to 100
    repr Room := decimal 2 rounded to 760
    repr Wide := decimal 2 rounded wide
    repr Coarse := decimal 16 rounded wide
    """
  end

  defp erased_le_book do
    """
    import "std:le.muro"
    data Box : Type where
      mk : Π (- p : Nat) → Π (n : Nat) → Π (ok : Le 1 n) → Box
    data Rec : Type where
      rec : Π (n : Nat) → Π (- p : Nat) → Π (m : Nat) → Π (ok : Le 1 m) → Rec
    data Tup : Type where
      tup : Π (- a : Nat) → Π (x : Nat) → Π (- b : Nat) → Π (ok : Le x 5) → Π (y : Nat) → Π (- c : Nat) → Tup
    data Pick : Type where
      some : Π (- p : Nat) → Π (n : Nat) → Π (ok : Le 1 n) → Pick
      pair : Π (n : Nat) → Π (- p : Nat) → Π (m : Nat) → Π (ok : Le 2 m) → Pick
      none : Pick
    data Sure : Type where
      yes : Π (- p : Nat) → Π (ok : Le 0 1) → Sure
    repr Box := integer
    repr Rec := map { "n" => integer, "m" => integer }
    repr Tup := tuple { integer, integer }
    repr Pick := some => integer | pair => tuple { integer, integer } | none => nil
    repr Sure := nil
    """
  end

  defp test_src(rows, extra) do
    body =
      rows
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {{c, expected}, i} -> go_case(c, expected, i) end)

    """
    package placeholder

    import (
    \t"errors"
    \t"math/big"
    \t"strings"
    \t"testing"
    )

    func mustBig(dec string) *big.Int {
    \tn, ok := new(big.Int).SetString(dec, 10)
    \tif !ok {
    \t\tpanic("bad number " + dec)
    \t}
    \treturn n
    }

    func showOutcome(err error, tab *ReprTable, enc func() (any, error)) string {
    \tif err != nil {
    \t\tvar re *ReprError
    \t\tif !errors.As(err, &re) || !errors.Is(err, ErrRepr) {
    \t\t\treturn "not a repr error: " + err.Error()
    \t\t}
    \t\tparts := []string{re.Reason}
    \t\tfor _, arg := range re.Args {
    \t\t\tparts = append(parts, muroReprShow(arg))
    \t\t}
    \t\treturn "error " + muroReprShow(re.Path) + " " + strings.Join(parts, " ")
    \t}
    \twire, eerr := enc()
    \tif eerr != nil {
    \t\treturn "encode failed: " + eerr.Error()
    \t}
    \treturn "ok " + muroReprShow(wire) + " " + muroReprShow(tab.Names())
    }

    func TestRepr(t *testing.T) {
    \t_ = big.NewInt(0)
    \t_ = mustBig
    #{body}
    #{extra}
    }
    """
  end

  defp go_case(c, expected, i) do
    preset =
      case c.preset do
        nil ->
          "var tab#{i} *ReprTable"

        names ->
          args = Enum.map_join(names, ", ", &Session.string_lit/1)

          "tab#{i}, perr#{i} := NewReprTable(#{args})\nif perr#{i} != nil {\n\tt.Fatal(perr#{i})\n}"
      end

    enc =
      case Map.get(c, :run) do
        nil ->
          "return Encode#{c.gdec}(v#{i}, got#{i})"

        {_, go_run} ->
          gout = c.enc |> String.split("_") |> Enum.map_join(&String.capitalize/1)

          "r, rerr := #{go_run}(v#{i})\n\t\tif rerr != nil {\n\t\t\treturn nil, rerr\n\t\t}\n\t\treturn Encode#{gout}(r, got#{i})"
      end

    """
    t.Run(#{inspect("case #{i}")}, func(t *testing.T) {
    \t#{preset}
    \tv#{i}, got#{i}, err#{i} := Decode#{c.gdec}(#{go_lit(c.wire)}, tab#{i})
    \tout := showOutcome(err#{i}, got#{i}, func() (any, error) {
    \t\t#{enc}
    \t})
    \twant := #{Session.string_lit(expected)}
    \tif out != want {
    \t\tt.Fatalf("\\n got: %s\\nwant: %s", out, want)
    \t}
    })
    """
  end

  # -- plumbing ---------------------------------------------------------------------

  defp go_src!(name, text) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.write!(path, text)
    {:ok, book} = Muro.Load.file(path)
    go_src_of(book, path)
  end

  defp go_src_of(book, path) do
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, src} = Emit.Go.render(book, path, [])
    {src, book}
  end

  defp render!(path) do
    {:ok, book} = Muro.Load.file(path)
    {src, _} = go_src_of(book, path)
    src
  end

  defp compile!(source, mod) do
    Code.compiler_options(ignore_module_conflict: true)

    {compiled, diagnostics} =
      Code.with_diagnostics(fn -> Code.compile_string(source) end)

    warnings = for %{severity: :warning, message: message} <- diagnostics, do: message

    if warnings != [],
      do: flunk("generated #{inspect(mod)} warned:\n" <> Enum.join(warnings, "\n"))

    # A book with sessions also compiles the order-check child modules.
    names = Enum.map(compiled, &elem(&1, 0))
    assert mod in names
    prefix = Atom.to_string(mod) <> "."
    assert Enum.all?(names, &(&1 == mod or String.starts_with?(Atom.to_string(&1), prefix)))

    on_exit(fn ->
      for name <- names do
        :code.purge(name)
        :code.delete(name)
      end
    end)
  end

  defp go_check(src, test) do
    File.mkdir_p!(@cache)
    File.mkdir_p!(@gopath)
    dir = fresh!()
    book = Path.join(dir, "book.go")
    File.write!(book, src)
    test = align_package(src, test)
    test_path = Path.join(dir, "book_test.go")
    File.write!(test_path, test)
    File.write!(Path.join(dir, "go.mod"), "module muro_test\n\n#{@go_mod}\n")
    assert {_, 0} = go_cmd(["gofmt", "-w", test_path])
    {listed, 0} = go_cmd(["gofmt", "-l", book])

    if String.trim(listed) != "" do
      {diff, _} = go_cmd(["gofmt", "-d", book])
      flunk(diff)
    end

    {vet, vet_code} = go_cmd(["go", "vet", "./..."], dir)
    assert vet_code == 0, vet

    args =
      if @have_race,
        do: ["go", "test", "-race", "-count=1", "./..."],
        else: ["go", "test", "-count=1", "./..."]

    {out, code} = go_cmd(args, dir)
    assert code == 0, out
  end

  defp align_package(src, test) do
    [_, pkg] = Regex.run(~r/^package ([A-Za-z0-9_]+)/m, src)
    Regex.replace(~r/^package [A-Za-z0-9_]+/m, test, "package #{pkg}", global: false)
  end

  defp go_cmd([bin | args], dir \\ nil) do
    env =
      System.get_env()
      |> Map.merge(%{
        "GOFLAGS" => "-mod=mod",
        "GOPROXY" => "off",
        "GOTOOLCHAIN" => "local",
        "GOCACHE" => @cache,
        "GOPATH" => @gopath,
        "GO111MODULE" => "on",
        "CGO_ENABLED" => "1"
      })
      |> Enum.to_list()

    opts = [env: env, stderr_to_stdout: true]
    opts = if dir, do: Keyword.put(opts, :cd, dir), else: opts
    System.cmd(bin, args, opts)
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-go-repr-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
