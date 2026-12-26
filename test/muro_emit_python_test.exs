defmodule Muro.EmitPythonTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  # MURO_PYTEST_PYTHON names the interpreter when it is set. Otherwise
  # this is python3 on PATH. The live tests run `python3 -m pytest`.
  # A missing pytest skips them locally. CI raises so the job cannot
  # pass without it.
  @python (
            env = System.get_env("MURO_PYTEST_PYTHON")

            cond do
              is_binary(env) and env != "" and File.regular?(env) ->
                env

              is_binary(env) and env != "" ->
                System.find_executable(env)

              true ->
                System.find_executable("python3")
            end
          )

  @have_pytest is_binary(@python) and
                 match?(
                   {_, 0},
                   System.cmd(@python, ["-c", "import pytest"], stderr_to_stdout: true)
                 )

  if (System.get_env("CI") not in [nil, ""] or System.get_env("GITHUB_ACTIONS") not in [nil, ""]) and
       not @have_pytest do
    raise "python3 -m pytest is required in CI and was not found"
  end

  @pytest_skip if(@have_pytest, do: false, else: "python3 -m pytest is not available")
  @python_skip if(is_binary(@python), do: false, else: "python3 is not available")

  # Keywords and the four constants that are not calls. The scanner flags
  # every other builtin name used as a call or as an annotation.
  @builtins (if is_binary(@python) do
               {out, 0} =
                 System.cmd(@python, [
                   "-c",
                   """
                   import builtins, keyword
                   skip = {"True", "False", "None", "Ellipsis", "NotImplemented", "__debug__"}
                   names = [
                       n for n in dir(builtins)
                       if n.isidentifier() and not keyword.iskeyword(n) and n not in skip
                   ]
                   print("\\n".join(sorted(names)))
                   """
                 ])

               out |> String.split("\n", trim: true) |> MapSet.new()
             else
               MapSet.new()
             end)

  @room """
  data Verdict : Type where
    fits : Verdict
    over : Verdict

  def room : run Π (quantity : Nat) → Π (capacity : Nat) → Verdict :=
    λ (quantity : Nat) → λ (capacity : Nat) →
      match quantity motive (λ _ → Verdict)
        | 0 => fits
        | suc a =>
            (match capacity motive (λ _ → Verdict)
              | 0 => over
              | suc b => room a b)

  def g-fits : evidence {room 300 320 ≡ fits : Verdict} := refl
  def g-over : evidence {room 321 320 ≡ over : Verdict} := refl
  """

  @i64 """
  def addI : run Π (x : I64) → Π (y : I64) → I64 :=
    λ (x : I64) → λ (y : I64) → addi x y

  def subI : run Π (x : I64) → Π (y : I64) → I64 :=
    λ (x : I64) → λ (y : I64) → subi x y

  def shrI : run Π (x : I64) → Π (n : Nat) → I64 :=
    λ (x : I64) → λ (n : Nat) → shri x n
  """

  @down """
  data List : Type where
    nil : List
    cons : Nat → List → List

  def down : run Π (k : Nat) → List :=
    λ (k : Nat) →
      match k motive (λ _ → List)
        | 0 => nil
        | suc n => cons (suc 0) (down n)
  """

  @fast """
  def lower : run Π (n : Nat) → Nat :=
    λ (n : Nat) → pred n
  def bump : run Π (n : Nat) → Nat :=
    λ (n : Nat) → plus n (suc 0)
  """

  @f32 """
  def addf : run Π (x : F32) → Π (y : F32) → F32 :=
    λ (x : F32) → λ (y : F32) → fadd x y
  """

  @vocab """
  data Bool : Type where
    true : Bool
    false : Bool
  data Maybe (A : Type) : Type where
    nothing : Maybe A
    just : A → Maybe A
  data List (A : Type) : Type where
    nil : List A
    cons : A → List A → List A
  data Bag : Type where
    bag : List Nat → Bag
  data Pair : Type where
    pair : Nat → Bool → Pair
  data Soft : Type where
    soft : Maybe Nat → Soft
  repr Bool := boolean
  repr Bag := list integer
  repr Pair := tuple { integer, boolean }
  repr Soft := map { "n" => nullable integer }
  """

  # Runs and binders take builtin and codec names. The emitted module
  # still has to evaluate literals, matches, codecs, and recursion.
  @shadow """
  data Bool : Type where
    true : Bool
    false : Bool
  data Box : Type where
    box : Nat → Box
  repr Bool := boolean

  def bytes : run Nat := 0
  def len : run Nat := 1
  def int : run Nat := 2
  def str : run Nat := 3
  def tuple : run Nat := 4
  def isinstance : run Nat := 5
  def ValueError : run Nat := 6
  def object : run Nat := 7
  def type : run Nat := 8
  def _muro_object : run Nat := 9
  def bool : run Nat := 10
  def muro_repr_missing : run Nat := 11
  def muro_repr_table_new : run Nat := 12
  def muro_repr_Atom : run Nat := 13
  def list : run Nat := 14
  def dict : run Nat := 15
  def hash : run Nat := 16
  def RuntimeError : run Nat := 17
  def __builtins__ : run Nat := 18
  def _muro_json : run Nat := 19

  def marks : run Bytes := b"a\\"b\\\\c\\n\\r\\t\\x00\\xFF"
  def blank : run Bytes := b""
  def picture : run Π (bytes : Bytes) → Bytes :=
    λ (bytes : Bytes) → bytesCat bytes b"a\\"b\\\\c\\n\\r\\t\\x00\\xFF"
  def say : run Π (str : String) → String :=
    λ (str : String) → strCat str "say \\"hi\\"\\n"
  def addNamed : run Π (p : Nat × Nat) → Nat :=
    λ (p : Nat × Nat) → let (bytes, len) = p in plus bytes len
  def openBox : run Π (isinstance : Box) → Nat :=
    λ (isinstance : Box) →
      match isinstance motive (λ _ → Nat)
        | box len => len
  def method : run Slice := sliceUntil b"GET /x" (toU8 32)
  def summed : run U64 :=
    sliceFold U64 (toU64 0) (λ (b : U8) → λ (rest : Slice) → λ (n : U64) → addi n (asU64 b)) (b"\\x01\\x02")
  def idInt : run Π (int : Nat) → Nat :=
    λ (int : Nat) → suc int
  def idObj : run Π (object : Nat) → Nat :=
    λ (object : Nat) → object
  def idErr : run Π (ValueError : Nat) → Nat :=
    λ (ValueError : Nat) → ValueError
  def steal : run Π (_muro_len : Nat) → Nat :=
    λ (_muro_len : Nat) → suc _muro_len
  def useBuilt : run Π (__builtins__ : Nat) → Nat :=
    λ (__builtins__ : Nat) → suc __builtins__

  def depth : run Π (n : Nat) → Nat :=
    λ (n : Nat) →
      match n motive (λ _ → Nat)
        | 0 => 0
        | suc m => suc (depth m)
  def tick : run Π (n : Nat) → Nat :=
    λ (n : Nat) →
      match n motive (λ _ → Nat)
        | 0 => 0
        | suc m => tick m
  def even : run Π (n : Nat) → Nat :=
    λ (n : Nat) →
      match n motive (λ _ → Nat)
        | 0 => 0
        | suc m => odd m
  def odd : run Π (n : Nat) → Nat :=
    λ (n : Nat) →
      match n motive (λ _ → Nat)
        | 0 => suc 0
        | suc m => even m
  """

  test "room is a loop, a nullary result is str, and the file does not raise the recursion limit" do
    {dir, path} = book("room.muro", @room)
    file = emit_ok!(path)
    source = File.read!(file)
    assert first_statement(source) == "from __future__ import annotations"
    assert source =~ "def room(quantity: _muro_int, capacity: _muro_int) -> _muro_str:"
    assert source =~ "while True:"
    refute source =~ "setrecursionlimit"
    assert Path.basename(file) == "room.py"

    {:ok, loaded} = Muro.Load.file(path, fuel: Muro.Check.default_fuel())
    erased = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, outline} = Muro.Emit.outline(:python, erased, "room")
    assert "room" in outline.names
    assert Enum.any?(outline.clauses, &String.starts_with?(&1, "def room("))

    if @python do
      py!(dir, ~S"""
      import sys
      import room
      assert sys.getrecursionlimit() <= 1000
      assert "setrecursionlimit" not in open("room.py", encoding="utf-8").read()
      assert room.room(3000, 3000) == "fits"
      assert room.room(3000, 10) == "over"
      assert room.room(10, 3000) == "fits"
      assert room.room(300, 320) == "fits"
      assert room.room(321, 320) == "over"
      assert room.room(0, 5) == "fits"
      assert room.room(1, 0) == "over"
      """)
    end
  end

  @tag skip: @pytest_skip
  test "pytest passes against the emitted module when MURO_IMPL is unset" do
    {dir, path} = book("room.muro", @room)
    emit_ok!(path)

    assert {:ok, %{source: suite, tests: tests}} =
             Muro.emit_pytest(path, root: dir, book: "room.muro")

    assert suite =~ "_MURO_IMPL_DEFAULT = \"room\""
    assert suite =~ "_MURO_IMPL_ENV = \"MURO_IMPL_ROOM\""
    File.write!(Path.join(dir, "room_test.py"), suite)

    {out, code} = pytest(dir, "room_test.py")
    assert code == 0, out
    assert out =~ "#{tests} passed"
  end

  @tag skip: @python_skip
  test "a non-tail plus and half run under the default recursion limit" do
    {dir, path} = copy_example("half_ok.muro")
    source = File.read!(emit_ok!(path))
    assert source =~ "class _muro_go:"
    assert source =~ "while True:"
    refute source =~ "setrecursionlimit"

    py!(dir, ~S"""
    import sys
    import half_ok
    assert sys.getrecursionlimit() <= 1000
    assert half_ok.plus(3000, 7) == 3007
    assert half_ok.plus(4, 3) == 7
    assert half_ok.half(8) == 4
    assert half_ok.half(0) == 0
    assert half_ok.half(1) == 0
    """)
  end

  @tag skip: @python_skip
  test "prelude plus and pred are integer operations" do
    {dir, path} = book("bump.muro", @fast)
    source = File.read!(emit_ok!(path))
    assert source =~ "return a + b" or source =~ ~r/return \w+ \+ \w+/
    refute source =~ "setrecursionlimit"

    py!(dir, ~S"""
    import bump
    assert bump.bump(3000) == 3001
    assert bump.lower(0) == 0
    assert bump.lower(4) == 3
    assert bump.plus(3000, 7) == 3007
    assert bump.pred(0) == 0
    assert bump.pred(4) == 3
    """)
  end

  @tag skip: @python_skip
  test "mutual recursion returns under the default recursion limit" do
    {dir, path} = copy_example("even_odd.muro")
    source = File.read!(emit_ok!(path))
    assert source =~ "class _muro_go:"

    py!(dir, ~S"""
    import sys
    import even_odd
    assert sys.getrecursionlimit() <= 1000
    assert even_odd.even(3000) == 0
    assert even_odd.odd(3000) == 1
    assert even_odd.even(3001) == 1
    assert even_odd.even(2) == 0
    """)
  end

  @tag skip: @python_skip
  test "a cons spine of 5000 cells is built and walked without comparing the spine" do
    {dir, path} = book("down.muro", @down)
    emit_ok!(path)

    py!(dir, ~S"""
    import sys
    import down
    assert sys.getrecursionlimit() <= 1000
    value = down.down(5000)
    count = 0
    while type(value) is tuple and len(value) == 3 and value[0] == "cons":
        assert value[1] == 1
        value = value[2]
        count += 1
    assert value == "nil"
    assert count == 5000
    assert down.down(0) == "nil"
    assert down.down(1) == ("cons", 1, "nil")
    """)
  end

  @tag skip: @python_skip
  test "words, pairs, strings, and bytes match the pytest literals" do
    {dir, word} = copy_example("word_match.muro")
    word_src = File.read!(emit_ok!(word))
    assert word_src =~ "def eqView(s: _muro_bytes) -> _muro_bytes:"
    assert word_src =~ "def oneField(r: _muro_object) -> _muro_int:"
    assert word_src =~ "def seeOk(s: _muro_str) -> _muro_int:"
    refute word_src =~ "def swap("

    py!(dir, ~S"""
    import word_match as w
    assert w.pick("wtrue") == 0
    assert w.pick("wfalse") == 1
    assert w.unwrap(("wsome", 5)) == 5
    assert w.unwrap("wnone") == 0
    assert w.ignore(4) == 0
    assert w.oneField(("rec", 3, 4)) == 3
    assert w.seeOk("ok") == 0
    assert w.seeOk("bad") == 1
    assert w.seeOk("unusedCtor") == 2
    assert w.eqByte(1, 1) == 1
    assert w.eqByte(1, 2) == 0
    assert w.headByte(b"") == 0
    assert w.headByte(b"ab") == 97
    assert w.eqBytes(b"ab", b"ab") == 1
    assert w.eqView(b"a") == b"a"
    assert w.eqView(b"b") == b""
    assert w.dropCR(b"ab", "empty") == b"ab"
    assert w.pickBytes("wtrue") == b"a"
    assert w.nested("wtrue", ("wsome", 9)) == 9
    assert w.nested2(("wsome", "wtrue")) == 1
    assert w.nested2("wnone") == 0
    """)

    {bdir, bytes} = copy_example("bytes.muro")
    emit_ok!(bytes)

    py!(bdir, ~S"""
    import bytes as b
    assert b.hello() == b"hello"
    assert b.sum2() == 3
    assert b.yes() == "wtrue"
    assert b.no() == "wfalse"
    assert b.at0() == ("wsome", 97)
    assert b.miss() == "wnone"
    assert b.n_accent() == 2
    assert b.accent() == b"\xc3\xa9"
    assert b.mid() == b"ell"
    assert b.past() == b""
    assert b.method() == b"GET"
    assert b.path() == b"/x"
    assert b.from_str() == b"hello"
    assert b.n_hello() == 5
    """)

    {pdir, pair} = copy_example("pair.muro")
    pair_src = File.read!(emit_ok!(pair))

    assert pair_src =~
             "def swap(p: _muro_tuple[_muro_int, _muro_int]) -> _muro_tuple[_muro_int, _muro_int]:"

    py!(pdir, ~S"""
    import pair
    assert pair.swap((1, 2)) == (2, 1)
    assert pair.three() == 3
    assert pair.addPair((2, 5)) == 7
    assert pair.plus(4, 3) == 7
    """)

    {idir, i64} = book("i64.muro", @i64)
    emit_ok!(i64)

    py!(idir, ~S"""
    import i64
    assert i64.addI(-1, 1) == 0
    assert i64.addI(2**63 - 1, 1) == -(2**63)
    assert i64.subI(1, 2) == -1
    assert i64.subI(-(2**63), -1) == -(2**63) + 1
    assert i64.shrI(-1, 4) == -1
    assert i64.shrI(-8, 1) == -4
    assert i64.shrI(8, 1) == 4
    """)
  end

  @tag skip: @python_skip
  test "repr codecs use the pytest value and reject bools and floats as integers" do
    {dir, path} = copy_example("repr.muro")
    File.cp!(path, Path.join(dir, "book_repr.muro"))
    File.rm!(path)
    file = emit_ok!(Path.join(dir, "book_repr.muro"))
    assert Path.basename(file) == "book_repr.py"
    source = File.read!(file)

    assert source =~
             ~r/def decode_entry\(value: _muro_object(?:_\d+)?, table: _muro_object(?:_\d+)? = muro_repr_missing\) -> _muro_dict(?:_\d+)?:/

    assert source =~
             ~r/def encode_bool\(value: _muro_object(?:_\d+)?, table: _muro_object(?:_\d+)? = None\) -> _muro_dict(?:_\d+)?:/

    assert source =~ "from __future__ import annotations"

    py!(dir, ~S"""
    import book_repr as m

    dec = m.decode_entry({"id": 3, "enabled": True})
    assert dec["ok"]["value"] == ("entry", 3, ("just", "true")), dec
    flipped = m.toggle(dec["ok"]["value"])
    assert flipped == ("entry", 3, ("just", "false"))
    wire = m.encode_entry(flipped, dec["ok"]["table"])
    assert wire["ok"] == {"id": 3, "enabled": False}, wire

    described = m.encode_outcome(m.describe(dec["ok"]["value"]), dec["ok"]["table"])
    assert described["ok"] == {"status": "on", "id": 3}, described

    missing = m.decode_entry({"id": 3})
    assert missing["ok"]["value"] == ("entry", 3, "nothing"), missing
    absent = m.encode_outcome(m.describe(missing["ok"]["value"]), missing["ok"]["table"])
    assert absent["ok"] is None, absent

    circle = m.decode_shape({"kind": "circle", "r": 3})
    assert circle["ok"]["value"] == ("circle", 3), circle
    wide = m.encode_shape(m.widen(circle["ok"]["value"]), circle["ok"]["table"])
    assert wide["ok"] == {"kind": "circle", "r": 4}, wide

    empty = m.decode_shape(None)
    assert empty["ok"]["value"] == "empty", empty

    def reason(result, path, kind):
        assert "error" in result, result
        assert result["error"]["path"] == path, result
        assert result["error"]["reason"]["k"] == kind, result
        return result["error"]["reason"]

    reason(m.decode_bool(1), [], "not_boolean")
    reason(m.decode_bool(0), [], "not_boolean")
    reason(m.decode_bool(None), [], "not_boolean")
    reason(m.decode_entry({"id": 3, "enabled": 1}), ["enabled"], "not_boolean")
    reason(m.decode_entry({"id": 1.5}), ["id"], "not_integer")
    reason(m.decode_entry({"id": 1.0}), ["id"], "not_integer")
    reason(m.decode_entry({"id": True}), ["id"], "not_integer")
    reason(m.decode_entry({"id": False}), ["id"], "not_integer")
    reason(m.decode_entry({"id": "1"}), ["id"], "not_integer")
    reason(m.decode_entry({"id": None}), ["id"], "not_integer")
    reason(m.decode_entry({"id": -1}), ["id"], "negative_integer")
    reason(m.decode_entry({"id": 1000001}), ["id"], "nat_too_large")
    reason(m.decode_entry(m.muro_repr_atom("yes")), [], "not_map")
    reason(m.decode_entry({"enabled": True}), [], "missing_key")
    reason(m.decode_entry({"id": 1, "enabled": True, "extra": 1}), [], "unexpected_key")
    reason(m.decode_entry({"id": 1, "enabled": None}), ["enabled"], "nil_not_allowed")
    reason(m.decode_shape({"kind": "triangle"}), [], "no_variant")

    bit = m.decode_bool(True)["ok"]["value"]
    assert bit == "true"
    assert m.decode_bool(False)["ok"]["value"] == "false"
    bad = reason(m.encode_bool(bit), [], "bad_table")
    assert bad["message"] == "encode_bool table must be %{by_name: %{}, by_index: %{}}"
    bad = reason(m.decode_bool(True, None), [], "bad_table")
    assert bad["message"] == "decode_bool table must be %{by_name: %{}, by_index: %{}}"

    def throws(fn, message):
        try:
            fn()
        except RuntimeError as exc:
            assert str(exc) == message, str(exc)
            return
        raise AssertionError("did not throw, want " + message)

    yes = m.muro_repr_atom("yes")
    throws(lambda: m.muro_repr_table_new(yes), 'muro_repr_table_new expects a list of binaries, got: {"atom":"yes"}')
    throws(lambda: m.muro_repr_table_new(["a", "a"]), 'muro_repr_table_new duplicate name "a"')
    throws(lambda: m.muro_repr_table_new([1]), "muro_repr_table_new expects a binary, got: 1")
    throws(lambda: m.muro_repr_table_names({}), "muro_repr_table_names table must be %{by_name: %{}, by_index: %{}}")

    known = m.muro_repr_table_new(["b", "a"])
    assert known["by_name"]["b"] == 0 and known["by_name"]["a"] == 1
    assert known["by_index"]["0"] == "b" and known["by_index"]["1"] == "a"
    """)
  end

  @tag skip: @python_skip
  test "list, tuple, and nullable codecs decode to the book value" do
    {dir, path} = book("vocab.muro", @vocab)
    emit_ok!(path)

    py!(dir, ~S"""
    import vocab as m
    bag = m.decode_bag([1, 2])
    assert bag["ok"]["value"] == ("bag", ("cons", 1, ("cons", 2, "nil"))), bag
    pair = m.decode_pair([1, True])
    assert pair["ok"]["value"] == ("pair", 1, "true"), pair
    soft = m.decode_soft({"n": None})
    assert soft["ok"]["value"] == ("soft", "nothing"), soft
    just = m.decode_soft({"n": 4})
    assert just["ok"]["value"] == ("soft", ("just", 4)), just
    bad = m.decode_bag([True])
    assert bad["error"]["reason"]["k"] == "not_integer", bad
    encoded = m.encode_pair(pair["ok"]["value"], pair["ok"]["table"])
    assert encoded["ok"] == [1, True], encoded
    """)
  end

  @tag skip: @python_skip
  test "builtin names on runs and binders do not capture literals, codecs, or trampolines" do
    {dir, path} = book("shadow.muro", @shadow)
    file = emit_ok!(path)
    source = File.read!(file)

    assert bare_builtins(source) == []
    assert source =~ "_muro_len = len"
    assert source =~ "_muro_object_2 = object"
    assert source =~ "muro_repr_missing_2 = _muro_object_2()"
    assert source =~ "import json as _muro_json_2"
    assert source =~ "def muro_repr_missing("
    assert source =~ "def _muro_json("
    assert source =~ "def steal("
    assert source =~ "_muro_len_2"
    assert source =~ "\\x00"
    assert source =~ "\\xff"
    assert source =~ "b\"\""

    py!(dir, ~S"""
    import re
    import pathlib
    import shadow as m

    expect = b'a"b\\c\n\r\t\x00\xff'
    assert m.marks() == expect
    assert m.picture(b"") == expect
    assert m.picture(b"Z") == b"Z" + expect
    assert m.blank() == b""
    assert m.say("") == 'say "hi"\n'
    assert m.addNamed((2, 5)) == 7
    assert m.openBox(("box", 8)) == 8
    assert m.method() == b"GET"
    assert m.summed() == 3
    assert m.idInt(4) == 5
    assert m.idObj(6) == 6
    assert m.idErr(7) == 7
    assert m.steal(4) == 5
    assert m.useBuilt(3) == 4
    assert m.__builtins__() == 18
    assert m.bytes() == 0
    assert m.len() == 1
    assert m.int() == 2
    assert m.str() == 3
    assert m.tuple() == 4
    assert m.isinstance() == 5
    assert m.ValueError() == 6
    assert m.object() == 7
    assert m.type() == 8
    assert m._muro_object() == 9
    assert m.bool() == 10
    assert m.muro_repr_missing() == 11
    assert m.muro_repr_table_new() == 12
    assert m.muro_repr_Atom() == 13
    assert m.list() == 14
    assert m.dict() == 15
    assert m.hash() == 16
    assert m.RuntimeError() == 17
    assert m._muro_json() == 19
    assert m.depth(2000) == 2000
    assert m.tick(2000) == 0
    assert m.even(2000) == 0
    assert m.odd(2000) == 1
    assert m.odd(2001) == 0

    dec = m.decode_bool(True)
    assert dec["ok"]["value"] == "true", dec
    enc = m.encode_bool("true", dec["ok"]["table"])
    assert enc["ok"] is True, enc
    bad = m.decode_bool(1)
    assert bad["error"]["reason"]["k"] == "not_boolean", bad

    atom = m.muro_repr_atom("z")
    assert {atom: 1}[atom] == 1

    src = pathlib.Path("shadow.py").read_text(encoding="utf-8")
    helper = re.search(r"^def (muro_repr_table_new_\w*)\(", src, re.M).group(1)
    try:
        getattr(m, helper)(["a", "a"])
        raise SystemExit("duplicate name did not raise")
    except Exception as exc:
        assert 'duplicate name "a"' in str(exc), exc
    """)
  end

  @tag skip: @python_skip
  test "the builtin scan ignores alias lines, attributes, and def heads" do
    clean = """
    _muro_len = len
    _muro_object_2 = object
    def len():
        return _muro_len(b"ab")
    def picture(bytes):
        return b"a\\"b\\\\c"
    value = obj.append(1)
    """

    assert bare_builtins(clean) == []

    dirty = """
    def picture(bytes):
        return bytes([1, 2])
    def room(quantity: int) -> str:
        return str(quantity)
    """

    assert bare_builtins(dirty) == ["bytes", "str", "int", "str"]

    user = """
    def len(n):
        return len(n)
    def _muro_btil(s, b):
        return len(s)
    """

    assert bare_builtins(user) == ["len"]
  end

  test "a session, a stream, a machine run, and a cross are refused" do
    assert emit_example("nats.muro") == {:error, "c:stream in natsFrom (stream)"}
    assert emit_example("ping.muro") == {:error, "c:session in ping (session)"}

    assert emit_example("may-fail-send.muro") ==
             {:error, "c:mayfail\nmay fail is checked and not emitted"}

    assert {:ok, [names_py, names_pyi]} = emit_example("repr_names.muro")
    names = File.read!(names_py)
    stub = File.read!(names_pyi)
    assert names =~ "muro_repr_map_of_decode"
    assert names =~ "muro_repr_decode_interned"
    assert stub =~ "dict[str,"
    assert emit_example("place.muro") == {:error, "c:host (cross)"}
    assert emit_example("release-rollout.muro") == {:error, "c:session in plan (choreography)"}

    assert {:error, keyed} = emit_example("keyed-release.muro")
    assert keyed =~ "c:session in task-work (session)"

    {fdir, f32} = book("f32.muro", @f32)
    assert Muro.emit_python(f32) == {:error, "c:machine in addf (F32)"}
    refute File.regular?(Path.join(fdir, "f32.py"))

    {hdir, hold} =
      book("hold.muro", "def hold : run Π (x : F32) → F32 := λ (x : F32) → x\n")

    assert Muro.emit_python(hold) == {:error, "c:machine in hold (F32)"}
    refute File.regular?(Path.join(hdir, "hold.py"))

    {bdir, both} =
      book("both.muro", """
      data Box : Type where
        box : Nat → Box
      def addf : run Π (x : F32) → Π (y : F32) → F32 :=
        λ (x : F32) → λ (y : F32) → fadd x y
      """)

    assert Muro.emit_python(both) == {:error, "c:machine in addf (F32)"}
    refute File.regular?(Path.join(bdir, "both.py"))

    {_, addt} =
      book("addt.muro", """
      def addT : run Π (- n : I64) → Π (+ t : Tensor I64 n) → Tensor I64 n :=
        λ (- n : I64) → λ (+ t : Tensor I64 n) → addt t t
      """)

    assert Muro.emit_python(addt) == {:error, "c:machine in addT (Tensor)"}

    assert Muro.Emit.Python.render([%{kind: :family, name: "rollout"}], "roll") ==
             {:error, "c:unsupported in rollout (family)"}

    assert Muro.Emit.Python.render([%{kind: :temporal, name: "freed"}], "freed") ==
             {:error, "c:unsupported in freed (temporal)"}
  end

  @tag skip: @pytest_skip
  test "a session book is refused by python and its pytest order checker does not import that module" do
    {dir, path} = copy_example("ping.muro")
    assert Muro.emit_python(path) == {:error, "c:session in ping (session)"}
    refute File.regular?(Path.join(dir, "ping.py"))
    refute File.regular?(Path.join(dir, "ping.pyi"))

    assert {:ok, %{source: suite}} = Muro.emit_pytest(path, root: dir, book: "ping.muro")
    assert suite =~ "def trace("
    assert suite =~ "muro_module"
    File.write!(Path.join(dir, "ping_test.py"), suite)

    {out, code} = pytest(dir, "ping_test.py")
    assert code == 1, out
    assert out =~ "implementation module ping could not be imported"

    assert {:ok, checker} = Muro.emit_pytest_checker(path, root: dir, book: "ping.muro")
    File.write!(Path.join(dir, "ping_order.py"), checker)

    py!(dir, ~S"""
    import ping_order
    assert callable(ping_order.trace)
    """)
  end

  test "a hyphenated stem is the folded module pytest imports" do
    {dir, path} =
      book("word-kind.muro", "def n : run Nat := 0\ndef n-ok : evidence {n ≡ 0 : Nat} := refl\n")

    out = mix_emit([path, "--backend", "python"])
    assert out =~ "word_kind.py"
    assert out =~ "word_kind.pyi"
    assert File.regular?(Path.join(dir, "word_kind.py"))
    assert File.regular?(Path.join(dir, "word_kind.pyi"))
    refute File.regular?(Path.join(dir, "word-kind.py"))
    refute File.regular?(Path.join(dir, "word-kind.pyi"))

    assert {:ok, %{source: suite}} = Muro.emit_pytest(path, root: dir, book: "word-kind.muro")
    assert suite =~ "_MURO_IMPL_DEFAULT = \"word_kind\""
    assert suite =~ "_MURO_IMPL_ENV = \"MURO_IMPL_WORD_KIND\""

    assert_raise Mix.Error, ~r/unknown backend: no-such/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "no-such"])
    end

    assert_raise Mix.Error, ~r/--imports is only valid/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "python", "--imports"])
    end

    assert_raise Mix.Error, ~r/--impl is only valid/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "python", "--impl", "host.mod"])
    end

    assert_raise Mix.Error, ~r/--node writes the placement calls/, fn ->
      Mix.Tasks.Muro.Emit.run([path, "--backend", "python", "--node", "a"])
    end
  end

  test "muro gen writes a python target and gen --check compares it" do
    dir = tmp()
    File.mkdir_p!(Path.join(dir, "priv/muro"))
    File.cp!("examples/half_ok.muro", Path.join(dir, "priv/muro/half.muro"))
    version = Mix.Tasks.Muro.version()

    File.write!(Path.join(dir, "muro.exs"), """
    [
      muro: "#{version}",
      modules: [
        {"priv/muro/half.muro", "lib/half.py", [kind: :python]}
      ]
    ]
    """)

    out = gen!(dir, [])
    assert out =~ "written lib/half.py\n"
    assert out =~ "written lib/half.pyi\n"
    file = File.read!(Path.join(dir, "lib/half.py"))
    assert String.starts_with?(file, "# Generated by Muro ")
    assert first_statement(file) == "from __future__ import annotations"
    stub = File.read!(Path.join(dir, "lib/half.pyi"))
    assert String.starts_with?(stub, "# Generated by Muro ")
    assert first_statement(stub) == "from __future__ import annotations"
    assert file =~ "def half("
    assert gen!(dir, ["--check"]) == "ok\n"

    File.write!(Path.join(dir, "lib/half.py"), file <> "# touched\n")
    assert gen_error(dir) =~ "hand-edited target"
  end

  test "a standard-library stem and a hard keyword are <name>_muro" do
    assert Muro.Emit.Python.module_name("json") == "json_muro"
    assert Muro.Emit.Python.module_name("os") == "os_muro"
    assert Muro.Emit.Python.module_name("types") == "types_muro"
    assert Muro.Emit.Python.module_name("copy") == "copy_muro"
    assert Muro.Emit.Python.module_name("string") == "string_muro"
    assert Muro.Emit.Python.module_name("class") == "class_muro"
    assert Muro.Emit.Python.module_name("lambda") == "lambda_muro"
    assert Muro.Emit.Python.module_name("import") == "import_muro"
    assert Muro.Emit.Python.module_name("rounding") == "rounding"
    assert Muro.Emit.Python.module_name("word-kind") == "word_kind"
    assert Muro.Emit.Python.module_name("list") == "list"
    assert Muro.Emit.Python.module_name("match") == "match"
    assert Muro.Emit.Python.module_name("case") == "case"
    assert Muro.Emit.Python.module_name("type") == "type"
    assert Muro.Emit.Pytest.python_base("class") == "class_"
    assert Muro.Emit.Python.reserved_module?("string")
    assert Muro.Emit.Python.reserved_module?("class")
    refute Muro.Emit.Python.reserved_module?("rounding")
    refute Muro.Emit.Python.reserved_module?("list")
    refute Muro.Emit.Python.reserved_module?("match")
    refute Muro.Emit.Python.reserved_module?("string_muro")
  end

  test "a normal stem emits <stem>.py and pytest imports that module" do
    {dir, path} =
      book("plain.muro", "def n : run Nat := 0\ndef n-ok : evidence {n ≡ 0 : Nat} := refl\n")

    assert Path.basename(emit_ok!(path)) == "plain.py"
    refute File.regular?(Path.join(dir, "plain_muro.py"))

    assert {:ok, %{source: suite}} = Muro.emit_pytest(path, root: dir, book: "plain.muro")
    assert suite =~ "_MURO_IMPL_DEFAULT = \"plain\""
    assert suite =~ "_MURO_IMPL_ENV = \"MURO_IMPL_PLAIN\""
  end

  @tag skip: @pytest_skip
  test "a book named string.muro emits string_muro.py and its pytest passes" do
    {dir, path} =
      book(
        "string.muro",
        "def n : run Nat := suc 0\ndef n-ok : evidence {n ≡ suc 0 : Nat} := refl\n"
      )

    file = emit_ok!(path)
    assert Path.basename(file) == "string_muro.py"
    refute File.regular?(Path.join(dir, "string.py"))

    assert {:ok, %{source: suite, tests: tests}} =
             Muro.emit_pytest(path, root: dir, book: "string.muro")

    assert tests > 0
    assert suite =~ "_MURO_IMPL_DEFAULT = \"string_muro\""
    assert suite =~ "_MURO_IMPL_ENV = \"MURO_IMPL_STRING\""
    File.write!(Path.join(dir, "string_test.py"), suite)

    {out, code} = pytest(dir, "string_test.py")
    assert code == 0, out
    assert out =~ "#{tests} passed"
    refute out =~ "ImportError"
  end

  @tag skip: @pytest_skip
  test "examples/string.muro emits string_muro.py and pytest imports it" do
    {dir, path} = copy_example("string.muro")
    file = emit_ok!(path)
    assert Path.basename(file) == "string_muro.py"
    refute File.regular?(Path.join(dir, "string.py"))

    assert {:ok, %{source: suite}} = Muro.emit_pytest(path, root: dir, book: "string.muro")
    assert suite =~ "_MURO_IMPL_DEFAULT = \"string_muro\""
    assert suite =~ "_MURO_IMPL_ENV = \"MURO_IMPL_STRING\""
    File.write!(Path.join(dir, "string_test.py"), suite)

    # Those equations reduce to string primitives, so the suite may
    # collect nothing. Pytest still starts. A file named string.py in
    # this directory would shadow the standard library first.
    {out, code} = pytest(dir, "string_test.py")
    refute out =~ "ImportError"
    assert code == 0 or (code == 5 and out =~ "no tests ran"), out

    py!(dir, ~S"""
    import string
    assert hasattr(string, "ascii_lowercase")
    import string_muro as m
    assert m.hello() == "hello"
    assert m.accent() == "é"
    assert m.n() == 1
    assert m.two() == 2
    assert m.wave_n() == 1
    assert m.nul_n() == 1
    assert m.yes() == "wtrue"
    assert m.no() == "wfalse"
    assert m.twice("ab") == "abab"
    assert m.tag() == "hello"
    """)
  end

  @tag timeout: 600_000
  test "every emitted example module keeps the folded name and is not reserved" do
    dir = tmp()
    File.cp_r!("examples", Path.join(dir, "examples"))
    root = Path.join(dir, "examples")

    for path <- root |> Path.join("**/*.muro") |> Path.wildcard() |> Enum.sort() do
      stem = Path.basename(path, ".muro")
      expected = Muro.Emit.Python.module_name(stem)
      refute Muro.Emit.Python.reserved_module?(expected), stem

      case Muro.emit_python(path) do
        {:ok, [file, pyi]} ->
          assert Path.basename(file) == expected <> ".py", stem
          assert Path.basename(pyi) == expected <> ".pyi", stem
          assert File.regular?(file)
          assert File.regular?(pyi)
          hits = bare_builtins(File.read!(file))
          assert hits == [], "#{stem}: #{inspect(hits)}"

          if python_ready?() do
            {out, code} =
              System.cmd(
                @python,
                [
                  "-c",
                  "import ast, pathlib, sys; ast.parse(pathlib.Path(sys.argv[1]).read_text())",
                  pyi
                ],
                stderr_to_stdout: true
              )

            assert code == 0, "#{stem} pyi: #{out}"
          end

        {:error, _reason} ->
          refute File.regular?(Path.join(Path.dirname(path), expected <> ".py")), stem
          refute File.regular?(Path.join(Path.dirname(path), expected <> ".pyi")), stem
      end
    end

    assert File.regular?(Path.join(root, "string_muro.py"))
    refute File.regular?(Path.join(root, "string.py"))
    assert File.regular?(Path.join(root, "half_ok.py"))
    assert File.regular?(Path.join(root, "list.py"))
    refute File.regular?(Path.join(root, "list_muro.py"))
  end

  # A bare builtin is a call `name(` or an annotation (`: name`, `-> name`,
  # `[name`) that is not the right-hand side of an alias line. Attributes,
  # `def` and `class` heads, strings, and comments are not calls. A call of
  # a function this module defines is the book's function when it sits in
  # ordinary user code. The same call inside a `_muro_` or `muro_repr_`
  # helper is still bare: that helper must go through an alias.
  defp python_ready? do
    case System.get_env("MURO_PYTEST_PYTHON") do
      bin when is_binary(bin) and bin != "" ->
        File.regular?(bin) or is_binary(System.find_executable(bin))

      _ ->
        is_binary(System.find_executable("python3"))
    end
  end

  defp bare_builtins(source) do
    cond do
      @builtins == MapSet.new([]) ->
        []

      true ->
        masked = mask_py(source)

        lines =
          masked
          |> String.split("\n")
          |> Enum.map(fn line ->
            case Regex.run(
                   ~r/^[ \t]*[A-Za-z_][A-Za-z0-9_]*[ \t]*=[ \t]*([A-Za-z_][A-Za-z0-9_]*)[ \t]*$/,
                   line
                 ) do
              [_, name] -> if MapSet.member?(@builtins, name), do: "", else: line
              _ -> line
            end
          end)

        defined =
          lines
          |> Enum.flat_map(fn line ->
            case Regex.run(~r/^(?:def|class)[ \t]+([A-Za-z_][A-Za-z0-9_]*)/, line) do
              [_, name] -> [name]
              _ -> []
            end
          end)
          |> MapSet.new()

        {calls, _} =
          Enum.reduce(lines, {[], nil}, fn line, {acc, current} ->
            current =
              case Regex.run(~r/^(?:def|class)[ \t]+([A-Za-z_][A-Za-z0-9_]*)/, line) do
                [_, name] -> name
                _ -> current
              end

            body =
              String.replace(line, ~r/^([ \t]*)(def|class)[ \t]+[A-Za-z_][A-Za-z0-9_]*/, "\\1\\2")

            hits =
              Regex.scan(~r/(?<![A-Za-z0-9_.])([A-Za-z_][A-Za-z0-9_]*)[ \t]*\(/, body)
              |> Enum.flat_map(fn [_, name] ->
                helper? =
                  is_binary(current) and
                    (String.starts_with?(current, "_muro_") or
                       String.starts_with?(current, "muro_repr_"))

                cond do
                  not MapSet.member?(@builtins, name) -> []
                  helper? or current == nil -> [name]
                  MapSet.member?(defined, name) -> []
                  true -> [name]
                end
              end)

            {acc ++ hits, current}
          end)

        notes =
          lines
          |> Enum.join("\n")
          |> then(&Regex.scan(~r/(?:->|:|\[)[ \t]*([A-Za-z_][A-Za-z0-9_]*)/, &1))
          |> Enum.flat_map(fn [_, name] ->
            if MapSet.member?(@builtins, name), do: [name], else: []
          end)

        calls ++ notes
    end
  end

  defp mask_py(source), do: mask_py(source, [])

  defp mask_py(<<>>, acc), do: IO.iodata_to_binary(Enum.reverse(acc))

  defp mask_py(<<"#", rest::binary>>, acc) do
    {line, rest} = take_py_line(rest)
    mask_py(rest, [String.duplicate(" ", String.length(line)), "#" | acc])
  end

  defp mask_py(<<q, rest::binary>>, acc) when q in [?", ?'] do
    {body, rest} = take_py_string(rest, q, [])
    mask_py(rest, [String.duplicate(" ", IO.iodata_length(body)), <<q>> | acc])
  end

  defp mask_py(<<c, rest::binary>>, acc), do: mask_py(rest, [<<c>> | acc])

  defp take_py_line(rest), do: take_py_line(rest, [])

  defp take_py_line(<<"\n", rest::binary>>, acc),
    do: {IO.iodata_to_binary(Enum.reverse(["\n" | acc])), rest}

  defp take_py_line(<<c, rest::binary>>, acc), do: take_py_line(rest, [<<c>> | acc])
  defp take_py_line(<<>>, acc), do: {IO.iodata_to_binary(Enum.reverse(acc)), <<>>}

  defp take_py_string(<<"\\", c, rest::binary>>, q, acc),
    do: take_py_string(rest, q, [<<?\\, c>> | acc])

  defp take_py_string(<<q, rest::binary>>, q, acc),
    do: {IO.iodata_to_binary(Enum.reverse([<<q>> | acc])), rest}

  defp take_py_string(<<c, rest::binary>>, q, acc), do: take_py_string(rest, q, [<<c>> | acc])
  defp take_py_string(<<>>, _q, acc), do: {IO.iodata_to_binary(Enum.reverse(acc)), <<>>}

  defp emit_ok!(path) do
    assert {:ok, [file, pyi]} = Muro.emit_python(path)
    assert String.ends_with?(pyi, ".pyi")
    file
  end

  defp emit_example(name) do
    {_, path} = copy_example(name)
    Muro.emit_python(path)
  end

  defp copy_example(name) do
    dir = tmp()
    path = Path.join(dir, name)
    File.cp!(Path.join("examples", name), path)
    {dir, path}
  end

  defp book(name, source) do
    dir = tmp()
    path = Path.join(dir, name)
    File.write!(path, source)
    {dir, path}
  end

  defp py!(dir, script) do
    File.write!(Path.join(dir, "_probe.py"), script)

    {out, code} =
      System.cmd(@python, ["_probe.py"],
        cd: dir,
        env: py_env(dir),
        stderr_to_stdout: true
      )

    assert code == 0, out
    out
  end

  defp pytest(dir, file) do
    System.cmd(
      @python,
      ["-m", "pytest", "-q", "--tb=short", "-p", "no:cacheprovider", file],
      cd: dir,
      env: py_env(dir),
      stderr_to_stdout: true
    )
  end

  defp py_env(dir) do
    System.get_env()
    |> Enum.reject(fn {key, _} -> String.starts_with?(key, "MURO_IMPL_") end)
    |> Map.new()
    |> Map.merge(%{"PYTHONPATH" => dir, "PYTHONDONTWRITEBYTECODE" => "1"})
  end

  defp mix_emit(args) do
    parent = self()

    out =
      capture_io(fn ->
        send(parent, {:result, Mix.Tasks.Muro.Emit.run(args)})
      end)

    assert_received {:result, :ok}
    out
  end

  defp gen!(dir, args) do
    in_dir(dir, fn ->
      parent = self()

      out =
        capture_io(fn ->
          send(parent, {:result, Mix.Tasks.Muro.Gen.run(args)})
        end)

      assert_received {:result, :ok}
      drop_headers(out)
    end)
  end

  defp gen_error(dir) do
    in_dir(dir, fn ->
      assert_raise Mix.Error, fn -> Mix.Tasks.Muro.Gen.run(["--check"]) end
    end).message
  end

  defp in_dir(dir, fun), do: File.cd!(dir, fun)

  defp drop_headers(text), do: Muro.Test.MixOutput.drop_project_headers(text)

  defp first_statement(source) do
    source
    |> String.split("\n")
    |> Enum.find(fn line -> line != "" and not String.starts_with?(line, "#") end)
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_python_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
