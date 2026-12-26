defmodule Muro.ReprConstraintsTest do
  use ExUnit.Case, async: false

  test "erased Le evidence field is checked by repr decoder and buildable by a run via compare-sound (#587, #591)" do
    src = """
    import "std:ord.muro"

    data Span : Type where
      span : Π (start : Nat) → Π (stop : Nat) → Π (- ord : Le (suc start) stop) → Span

    repr Span := map { "start" => integer, "stop" => integer }

    data Made : Type where
      none : Made
      made : Π (s : Span) → Made

    def make : run Π (+ start : Nat) → Π (+ stop : Nat) → Made :=
      λ (+ start : Nat) → λ (+ stop : Nat) →
        (match (compare start stop) motive (λ (o : Ordering) → Π (- h : CompareAt start stop o) → Made)
          | lt => λ (- h : Le (suc start) stop) → made (span start stop h)
          | eq => λ (- h : {start ≡ stop : Nat}) → none
          | gt => λ (- h : Le (suc stop) start) → none) (compare-sound start stop)
    """

    mod = elixir!(src, ReprErasedOrdMod)

    assert mod.decode_span(%{"start" => 5, "stop" => 2}) ==
             {:error, {[], {:constraint, :span, 2, "ord"}}}

    assert mod.decode_span(%{"start" => 2, "stop" => 2}) ==
             {:error, {[], {:constraint, :span, 2, "ord"}}}

    assert {:ok, {:span, 2, 5}, table} = mod.decode_span(%{"start" => 2, "stop" => 5})
    assert mod.encode_span({:span, 2, 5}, table) == %{"start" => 2, "stop" => 5}
    assert mod.make(2, 5) == {:made, {:span, 2, 5}}
    assert mod.make(5, 2) == :none
  end

  test "mixed decimal and timestamp scales in Le are refused at check time, same scale works (#589)" do
    mixed_dec = """
    import "std:le.muro"

    data Band : Type where
      band : Π (low : Nat) → Π (high : Nat) → Π (ord : Le low high) → Band

    repr Band := map { "low" => decimal 2, "high" => decimal 3 }
    """

    assert {:error, msg} = check_src(mixed_dec)
    assert msg =~ "constructor band field ord compares decimal 2 and decimal 3 fields"

    dec_vs_int = """
    import "std:le.muro"

    data Band : Type where
      band : Π (low : Nat) → Π (high : Nat) → Π (- ord : Le low high) → Band

    repr Band := map { "low" => decimal 2, "high" => integer }
    """

    assert {:error, msg} = check_src(dec_vs_int)
    assert msg =~ "constructor band field ord compares decimal 2 and integer fields"

    ts_mix = """
    import "std:le.muro"

    data Window : Type where
      win : Π (a : Nat) → Π (b : Nat) → Π (- ord : Le a b) → Window

    repr Window := map { "a" => timestamp, "b" => timestamp minutes }
    """

    assert {:error, msg} = check_src(ts_mix)
    assert msg =~ "constructor win field ord compares timestamp and timestamp minutes fields"

    same_dec = """
    import "std:le.muro"

    data Band : Type where
      band : Π (low : Nat) → Π (high : Nat) → Π (- ord : Le low high) → Band

    repr Band := map { "low" => decimal 2, "high" => decimal 2 }
    """

    mod = elixir!(same_dec, ReprSameScaleMod)

    assert mod.decode_band(%{"low" => 1.5, "high" => 1.2}) ==
             {:error, {[], {:constraint, :band, 2, "ord"}}}

    assert {:ok, {:band, 120, 150}, table} = mod.decode_band(%{"low" => 1.2, "high" => 1.5})
    assert mod.encode_band({:band, 120, 150}, table) == %{"low" => 1.2, "high" => 1.5}
  end

  test "nullable StopAfter constraint works for erased and non-erased fields (#589)" do
    src = """
    import "std:le.muro"
    import "std:maybe.muro"

    def StopAfter : spec Π (start : Nat) → Π (stop : Maybe Nat) → Type :=
      λ (start : Nat) → λ (stop : Maybe Nat) →
        match stop motive (λ _ → Type)
          | nothing => Unit
          | just s => Le start s

    data Item : Type where
      item : Π (start : Nat) → Π (stop : Maybe Nat) → Π (ord : StopAfter start stop) → Item

    data ItemE : Type where
      itemE : Π (start : Nat) → Π (stop : Maybe Nat) → Π (- ord : StopAfter start stop) → ItemE

    repr Item := map { "start" => integer, "stop" => nullable integer }
    repr ItemE := map { "start" => integer, "stop" => optional integer }
    """

    mod = elixir!(src, ReprNullableMod)
    assert {:ok, {:item, 5, :nothing, :tt}, t1} = mod.decode_item(%{"start" => 5, "stop" => nil})
    assert mod.encode_item({:item, 5, :nothing, :tt}, t1) == %{"start" => 5, "stop" => nil}
    assert {:ok, {:item, 5, {:just, 8}, :tt}, t2} = mod.decode_item(%{"start" => 5, "stop" => 8})
    assert mod.encode_item({:item, 5, {:just, 8}, :tt}, t2) == %{"start" => 5, "stop" => 8}

    assert mod.decode_item(%{"start" => 5, "stop" => 2}) ==
             {:error, {[], {:constraint, :item, 2, "ord"}}}

    assert {:ok, {:itemE, 5, :nothing}, _} = mod.decode_item_e(%{"start" => 5})
    assert {:ok, {:itemE, 5, {:just, 8}}, _} = mod.decode_item_e(%{"start" => 5, "stop" => 8})

    assert mod.decode_item_e(%{"start" => 5, "stop" => 2}) ==
             {:error, {[], {:constraint, :itemE, 2, "ord"}}}
  end

  test "disjunction Or / Either decides left first for erased and non-erased fields (#589)" do
    src = """
    import "std:le.muro"

    data Or (A : Type) (B : Type) : Type where
      left : Π (a : A) → Or A B
      right : Π (b : B) → Or A B

    data Item : Type where
      item : Π (count : Nat) → Π (ok : Or (Le count 0) (Le 10 count)) → Item

    data ItemE : Type where
      itemE : Π (count : Nat) → Π (- ok : Or (Le count 0) (Le 10 count)) → ItemE

    repr Item := map { "count" => integer }
    repr ItemE := map { "count" => integer }
    """

    mod = elixir!(src, ReprDisjMod)
    assert {:ok, {:item, 0, {:left, :tt}}, t1} = mod.decode_item(%{"count" => 0})
    assert mod.encode_item({:item, 0, {:left, :tt}}, t1) == %{"count" => 0}
    assert {:ok, {:item, 12, {:right, :tt}}, t2} = mod.decode_item(%{"count" => 12})
    assert mod.encode_item({:item, 12, {:right, :tt}}, t2) == %{"count" => 12}
    assert mod.decode_item(%{"count" => 5}) == {:error, {[], {:constraint, :item, 1, "ok"}}}

    assert {:ok, {:itemE, 0}, _} = mod.decode_item_e(%{"count" => 0})
    assert {:ok, {:itemE, 10}, _} = mod.decode_item_e(%{"count" => 10})
    assert mod.decode_item_e(%{"count" => 5}) == {:error, {[], {:constraint, :itemE, 1, "ok"}}}
  end

  test "string shape and text constraints (strLen, strEq, Elem membership, prefix) (#589)" do
    src = """
    import "std:le.muro"
    import "std:list.muro"

    def HasPrefix : spec Π (s : String) → Π (n : Nat) → Π (pfx : String) → Type :=
      λ (s : String) → λ (n : Nat) → λ (pfx : String) →
        {sliceEq (slice (strBytes s) (toU64 0) (toU64 n)) (strBytes pfx) ≡ wtrue : WBool}

    data Record : Type where
      rec : Π (code : String) →
            Π (status : String) →
            Π (note : Maybe String) →
            Π (- non_empty : Le 1 (strLen code)) →
            Π (- max_len : Le (strLen code) 10) →
            Π (- prefix_ok : HasPrefix code 3 "sk_") →
            Π (- valid_status : Elem String status (cons "open" (cons "closed" nil))) →
            Π (- note_non_empty : match note motive (λ _ → Type) | nothing => Unit | just s => {strEq s "" ≡ wfalse : WBool}) →
            Record

    repr Record := map { "code" => string, "status" => string, "note" => nullable string }
    """

    mod = elixir!(src, ReprTextMod)

    good = %{"code" => "sk_abc", "status" => "open", "note" => "hi"}
    assert {:ok, {:rec, "sk_abc", "open", {:just, "hi"}}, table} = mod.decode_record(good)
    assert mod.encode_record({:rec, "sk_abc", "open", {:just, "hi"}}, table) == good

    assert {:ok, {:rec, "sk_1", "closed", :nothing}, _} =
             mod.decode_record(%{"code" => "sk_1", "status" => "closed", "note" => nil})

    assert mod.decode_record(%{"code" => "", "status" => "open", "note" => nil}) ==
             {:error, {[], {:constraint, :rec, 3, "non_empty"}}}

    assert mod.decode_record(%{"code" => "sk_1234567890", "status" => "open", "note" => nil}) ==
             {:error, {[], {:constraint, :rec, 4, "max_len"}}}

    assert mod.decode_record(%{"code" => "pk_123", "status" => "open", "note" => nil}) ==
             {:error, {[], {:constraint, :rec, 5, "prefix_ok"}}}

    assert mod.decode_record(%{"code" => "sk_1", "status" => "draft", "note" => nil}) ==
             {:error, {[], {:constraint, :rec, 6, "valid_status"}}}

    assert mod.decode_record(%{"code" => "sk_1", "status" => "open", "note" => ""}) ==
             {:error, {[], {:constraint, :rec, 7, "note_non_empty"}}}

    assert mod.decode_record(%{"code" => 123, "status" => "open", "note" => nil}) ==
             {:error, {["code"], {:not_string, 123}}}
  end

  @node System.find_executable("node") ||
          if(File.regular?("/opt/homebrew/bin/node"), do: "/opt/homebrew/bin/node")
  @python System.find_executable("python3") ||
            if(File.regular?("/opt/homebrew/bin/python3"), do: "/opt/homebrew/bin/python3")
  @go System.find_executable("go") ||
        if(File.regular?("/opt/homebrew/bin/go"), do: "/opt/homebrew/bin/go")

  # The attributes above decide the `skip` tags. The tests look the
  # executable up again when they run: an attribute for a missing one is
  # `nil`, and the type checker refuses `System.cmd(nil, ...)` even in a
  # skipped test.
  defp executable(name) do
    homebrew = "/opt/homebrew/bin/" <> name
    System.find_executable(name) || if(File.regular?(homebrew), do: homebrew)
  end

  defp full_parity_book do
    """
    import "std:ord.muro"
    import "std:list.muro"

    data Span : Type where
      span : Π (start : Nat) → Π (stop : Nat) → Π (- ord : Le (suc start) stop) → Span

    data Made : Type where
      none : Made
      made : Π (s : Span) → Made

    def make : run Π (+ start : Nat) → Π (+ stop : Nat) → Made :=
      λ (+ start : Nat) → λ (+ stop : Nat) →
        (match (compare start stop) motive (λ (o : Ordering) → Π (- h : CompareAt start stop o) → Made)
          | lt => λ (- h : Le (suc start) stop) → made (span start stop h)
          | eq => λ (- h : {start ≡ stop : Nat}) → none
          | gt => λ (- h : Le (suc stop) start) → none) (compare-sound start stop)

    def StopAfter : spec Π (start : Nat) → Π (stop : Maybe Nat) → Type :=
      λ (start : Nat) → λ (stop : Maybe Nat) →
        match stop motive (λ _ → Type)
          | nothing => Unit
          | just s => Le start s

    data Window : Type where
      win : Π (start : Nat) → Π (stop : Maybe Nat) → Π (- ord : StopAfter start stop) → Window

    data Pick : Type where
      pick : Π (count : Nat) → Π (ok : Or (Le count 0) (Le 10 count)) → Pick

    def HasPrefix : spec Π (s : String) → Π (n : Nat) → Π (pfx : String) → Type :=
      λ (s : String) → λ (n : Nat) → λ (pfx : String) →
        {sliceEq (slice (strBytes s) (toU64 0) (toU64 n)) (strBytes pfx) ≡ wtrue : WBool}

    data Rec : Type where
      rec : Π (code : String) →
            Π (status : String) →
            Π (- non_empty : Le 1 (strLen code)) →
            Π (- pfx : HasPrefix code 3 "sk_") →
            Π (- valid : Elem String status (cons "open" (cons "closed" nil))) →
            Rec

    repr Span := map { "start" => integer, "stop" => integer }
    repr Window := map { "start" => integer, "stop" => nullable integer }
    repr Pick := map { "count" => integer }
    repr Rec := map { "code" => string, "status" => string }
    """
  end

  @tag skip: if(@node, do: false, else: "node is not available")
  test "JavaScript runtime parity for erased Le, convoy make, nullable, Or, text constraints, and field names" do
    dir = tmp("js_parity")
    path = Path.join(dir, "parity.muro")
    File.write!(path, full_parity_book())
    assert {:ok, [_mjs, dts, _dmts]} = Muro.emit_js(path)
    assert File.read!(dts) =~ ~s(readonly name: string | null)

    script = Path.join(dir, "_drv.mjs")

    File.write!(script, """
    import * as m from "./parity.mjs";
    function check(cond, msg) { if (!cond) throw new Error(msg); }

    // Convoy make + erased Le
    const made = m.make(2n, 5n);
    check(made.tag === "made" && made.fields[0].tag === "span" && made.fields[0].fields.length === 2, "make ok");
    check(m.make(5n, 2n).tag === "none", "make none");

    const badSpan = m.decode_span({ start: 5, stop: 2 });
    check(badSpan.error.reason.k === "constraint" && badSpan.error.reason.ctor === "span" && badSpan.error.reason.field === 2 && badSpan.error.reason.name === "ord", JSON.stringify(badSpan));
    const okSpan = m.decode_span({ start: 2, stop: 5 });
    check(okSpan.ok.value.fields.length === 2, "erased field omitted");
    check(m.encode_span(okSpan.ok.value, okSpan.ok.table).ok.stop === 5, "encode span");

    // Nullable StopAfter
    check(m.decode_window({ start: 5, stop: null }).ok.value.tag === "win", "win null");
    check(m.decode_window({ start: 5, stop: 8 }).ok.value.tag === "win", "win ok");
    const badWin = m.decode_window({ start: 5, stop: 2 });
    check(badWin.error.reason.name === "ord" && badWin.error.reason.field === 2, "win bad");

    // Or disjunction (non-erased)
    const p0 = m.decode_pick({ count: 0 });
    check(p0.ok.value.fields[1].tag === "yes", "pick left");
    const p12 = m.decode_pick({ count: 12 });
    check(p12.ok.value.fields[1].tag === "no", "pick right");
    check(m.encode_pick(p12.ok.value, p12.ok.table).ok.count === 12, "encode pick");
    const pBad = m.decode_pick({ count: 5 });
    check(pBad.error.reason.name === "ok" && pBad.error.reason.field === 1, "pick bad");

    // Text constraints (strLen, HasPrefix, Elem)
    const rOk = m.decode_rec({ code: "sk_1", status: "open" });
    check(rOk.ok.value.fields.length === 2 && rOk.ok.value.fields[0] === "sk_1", "rec ok");
    check(m.encode_rec(rOk.ok.value, rOk.ok.table).ok.status === "open", "encode rec");
    check(m.decode_rec({ code: "", status: "open" }).error.reason.name === "non_empty", "rec empty");
    check(m.decode_rec({ code: "pk_1", status: "open" }).error.reason.name === "pfx", "rec pfx");
    check(m.decode_rec({ code: "sk_1", status: "bad" }).error.reason.name === "valid", "rec valid");
    """)

    {out, status} = System.cmd(executable("node"), [script], cd: dir, stderr_to_stdout: true)
    assert status == 0, out
  end

  @tag skip: if(@python, do: false, else: "python3 is not available")
  test "Python runtime parity for erased Le, convoy make, nullable, Or, text constraints, and field names" do
    dir = tmp("py_parity")
    path = Path.join(dir, "parity.muro")
    File.write!(path, full_parity_book())
    assert {:ok, [_py, _pyi]} = Muro.emit_python(path)

    script = Path.join(dir, "_drv.py")

    File.write!(script, """
    import parity as m

    assert m.make(2, 5) == ("made", ("span", 2, 5))
    assert m.make(5, 2) == "none"

    bad_span = m.decode_span({"start": 5, "stop": 2})
    assert bad_span["error"]["reason"] == {"k": "constraint", "ctor": "span", "field": 2, "name": "ord"}
    ok_span = m.decode_span({"start": 2, "stop": 5})
    assert ok_span["ok"]["value"] == ("span", 2, 5)
    assert m.encode_span(ok_span["ok"]["value"], ok_span["ok"]["table"]) == {"ok": {"start": 2, "stop": 5}}

    assert m.decode_window({"start": 5, "stop": None})["ok"]["value"] == ("win", 5, "nothing")
    assert m.decode_window({"start": 5, "stop": 8})["ok"]["value"] == ("win", 5, ("just", 8))
    assert m.decode_window({"start": 5, "stop": 2})["error"]["reason"] == {"k": "constraint", "ctor": "win", "field": 2, "name": "ord"}

    p0 = m.decode_pick({"count": 0})
    assert p0["ok"]["value"] == ("pick", 0, ("yes", None))
    p12 = m.decode_pick({"count": 12})
    assert p12["ok"]["value"] == ("pick", 12, ("no", None))
    assert m.encode_pick(p12["ok"]["value"], p12["ok"]["table"]) == {"ok": {"count": 12}}
    assert m.decode_pick({"count": 5})["error"]["reason"] == {"k": "constraint", "ctor": "pick", "field": 1, "name": "ok"}

    r_ok = m.decode_rec({"code": "sk_1", "status": "open"})
    assert r_ok["ok"]["value"] == ("rec", "sk_1", "open")
    assert m.encode_rec(r_ok["ok"]["value"], r_ok["ok"]["table"]) == {"ok": {"code": "sk_1", "status": "open"}}
    assert m.decode_rec({"code": "", "status": "open"})["error"]["reason"]["name"] == "non_empty"
    assert m.decode_rec({"code": "pk_1", "status": "open"})["error"]["reason"]["name"] == "pfx"
    assert m.decode_rec({"code": "sk_1", "status": "bad"})["error"]["reason"]["name"] == "valid"
    """)

    {out, status} = System.cmd(executable("python3"), [script], cd: dir, stderr_to_stdout: true)
    assert status == 0, out
  end

  test "Go emit structure for erased Le, convoy make, nullable, Or, text constraints, and field names" do
    dir = tmp("go_src")
    path = Path.join(dir, "parity.muro")
    File.write!(path, full_parity_book())
    assert {:ok, [go_path]} = Muro.emit_go(path)
    src = File.read!(go_path)

    assert src =~ "func Make(start MuroNat, stop MuroNat) (Made, error)"

    assert src =~
             ~s|muroReprLe(path, ReprAtom("span"), 2, "ord", new(big.Int).Add(v2, big.NewInt(1)), v4)|

    assert src =~ "return SpanSpan{Start: v2, Stop: v4}, nil"
    assert src =~ ~s|muroReprConstraint(path, ReprAtom("win"), 2, "ord", cok|
    assert src =~ "return WindowWin{Start: v2, Stop: v4}, nil"
    assert src =~ ~s|muroReprConstraint(path, ReprAtom("pick"), 1, "ok", cok|
    assert src =~ "return PickPick{Count: v2, Ok: c"

    assert src =~
             ~s|muroReprLe(path, ReprAtom("rec"), 2, "non_empty", big.NewInt(1), muroReprStrLen(v2))|

    assert src =~ ~s|strings.HasPrefix(v2, "sk_")|
    assert src =~ ~s|muroReprConstraint(path, ReprAtom("rec"), 3, "pfx", cok|
    assert src =~ ~s|muroReprConstraint(path, ReprAtom("rec"), 4, "valid", cok|
  end

  @tag skip: if(@go, do: false, else: "go is not available")
  test "Go runtime parity for erased Le, convoy make, nullable, Or, text constraints, and field names" do
    dir = tmp("go_parity")
    path = Path.join(dir, "parity.muro")
    File.write!(path, full_parity_book())
    assert {:ok, [_go]} = Muro.emit_go(path)

    File.write!(Path.join(dir, "go.mod"), "module parity\n\ngo 1.21\n")

    File.write!(Path.join(dir, "parity_test.go"), """
    package parity

    import (
    	"errors"
    	"math/big"
    	"testing"
    )

    func assertConstraint(t *testing.T, err error, ctor string, idx int, name string) {
    	t.Helper()
    	var re *ReprError
    	if !errors.As(err, &re) {
    		t.Fatalf("expected ReprError, got %v", err)
    	}
    	if re.Reason != "constraint" || len(re.Args) != 3 || re.Args[0] != ReprAtom(ctor) || re.Args[1] != idx || re.Args[2] != name {
    		t.Fatalf("unexpected ReprError: %+v", re)
    	}
    }

    func TestParity(t *testing.T) {
    	m, err := Make(big.NewInt(2), big.NewInt(5))
    	if err != nil {
    		t.Fatalf("Make(2, 5) failed: %v", err)
    	}
    	if _, ok := m.(MadeMade); !ok {
    		t.Fatalf("expected MadeMade, got %#v", m)
    	}
    	m2, err := Make(big.NewInt(5), big.NewInt(2))
    	if err != nil {
    		t.Fatalf("Make(5, 2) failed: %v", err)
    	}
    	if _, ok := m2.(MadeNone); !ok {
    		t.Fatalf("expected MadeNone, got %#v", m2)
    	}

    	_, _, err = DecodeSpan(map[string]any{"start": 5, "stop": 2}, nil)
    	assertConstraint(t, err, "span", 2, "ord")
    	sp, tbl, err := DecodeSpan(map[string]any{"start": 2, "stop": 5}, nil)
    	if err != nil {
    		t.Fatalf("DecodeSpan failed: %v", err)
    	}
    	if _, err := EncodeSpan(sp, tbl); err != nil {
    		t.Fatalf("EncodeSpan failed: %v", err)
    	}

    	if _, _, err := DecodeWindow(map[string]any{"start": 5, "stop": nil}, nil); err != nil {
    		t.Fatalf("DecodeWindow nil failed: %v", err)
    	}
    	if _, _, err := DecodeWindow(map[string]any{"start": 5, "stop": 8}, nil); err != nil {
    		t.Fatalf("DecodeWindow ok failed: %v", err)
    	}
    	_, _, err = DecodeWindow(map[string]any{"start": 5, "stop": 2}, nil)
    	assertConstraint(t, err, "win", 2, "ord")

    	p0, t0, err := DecodePick(map[string]any{"count": 0}, nil)
    	if err != nil {
    		t.Fatalf("DecodePick 0 failed: %v", err)
    	}
    	if _, err := EncodePick(p0, t0); err != nil {
    		t.Fatalf("EncodePick failed: %v", err)
    	}
    	if _, _, err := DecodePick(map[string]any{"count": 12}, nil); err != nil {
    		t.Fatalf("DecodePick 12 failed: %v", err)
    	}
    	_, _, err = DecodePick(map[string]any{"count": 5}, nil)
    	assertConstraint(t, err, "pick", 1, "ok")

    	r, tr, err := DecodeRec(map[string]any{"code": "sk_1", "status": "open"}, nil)
    	if err != nil {
    		t.Fatalf("DecodeRec failed: %v", err)
    	}
    	if _, err := EncodeRec(r, tr); err != nil {
    		t.Fatalf("EncodeRec failed: %v", err)
    	}
    	_, _, err = DecodeRec(map[string]any{"code": "", "status": "open"}, nil)
    	assertConstraint(t, err, "rec", 2, "non_empty")
    	_, _, err = DecodeRec(map[string]any{"code": "pk_1", "status": "open"}, nil)
    	assertConstraint(t, err, "rec", 3, "pfx")
    	_, _, err = DecodeRec(map[string]any{"code": "sk_1", "status": "bad"}, nil)
    	assertConstraint(t, err, "rec", 4, "valid")
    }
    """)

    {out, status} =
      System.cmd(executable("go"), ["test", "./..."], cd: dir, stderr_to_stdout: true)

    assert status == 0, out
  end

  defp check_src(src) do
    dir = tmp("chk")
    path = Path.join(dir, "book.muro")
    File.write!(path, src)
    Muro.check_file(path)
  end

  defp elixir!(src, mod) do
    dir = tmp(Atom.to_string(mod))
    path = Path.join(dir, "book.muro")
    File.write!(path, src <> "\ndef zero : run Nat := 0\n")
    assert {:ok, source} = Muro.emit_file(path, mod)

    on_exit(fn ->
      :code.delete(mod)
      :code.purge(mod)
    end)

    [{^mod, _}] = Code.compile_string(source)
    mod
  end

  defp tmp(tag) do
    dir = Path.join(System.tmp_dir!(), "muro_rc_#{tag}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
