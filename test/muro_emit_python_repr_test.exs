defmodule Muro.EmitPythonReprTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  # MURO_PYTEST_PYTHON names the interpreter when it is set. Otherwise
  # this is python3 on PATH. The live tests run that interpreter.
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

  @python_skip if(is_binary(@python), do: false, else: "python3 is not available")

  # Python and Elixir refuse 1.0 as an integer. JavaScript's Number is
  # both, so 1.0 decodes as 1. Duplicate encode is an error dict in
  # Python and JavaScript, and ArgumentError in Elixir. A list or a
  # tuple key is unhashable_key in Python. Elixir maps and JavaScript
  # Map values can hold that key.

  test "evidence and map_of sources name the same checks as the other codecs" do
    dir = tmp("src")
    {le_py, le_pyi} = emit_py!(dir, "le", le_book())
    {book_py, book_pyi} = emit_py!(dir, "book", book_book())

    assert le_py =~ ~s|muro_repr_le(path, "mkSpan", 2, f0, f1, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "gap", 2, (f0 + 1), f1, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "room", 2, f0, (f1 + 1), "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "chain", 3, f0, f1, "ab")|
    assert le_py =~ ~s|muro_repr_le(path, "chain", 4, f1, f2, "bc")|
    assert le_py =~ ~s|muro_repr_le(path, "gate", 1, (f0 + 1), 4, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "box", 1, 1, f0, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "deep", 1, (f0 + 2), 4, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "lead", 0, 2, 1, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "head", 0, 0, 1, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "yes", 0, 1, 2, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "never", 0, 5, 3, "ok")|
    assert le_py =~ ~s|muro_repr_le(path, "pad", 2, f0, f1, "ord")|
    refute le_py =~ "_muro_float"
    refute le_py =~ "muro_repr_decode_num"
    assert le_py =~ "def decode_span(value: _muro_object"
    assert le_py =~ "-> _muro_dict:"

    assert le_pyi =~ "class Span_mkSpan"
    assert le_pyi =~ "ok: None"
    assert le_pyi =~ ~s|tuple[Literal["mkSpan"], int, int, None]|
    assert le_pyi =~ "class Wire_Span_mkSpan"
    assert le_pyi =~ "total=False"
    assert le_pyi =~ "from __future__ import annotations"
    assert le_pyi =~ "@dataclass(frozen=True)"

    assert book_py =~ "muro_repr_map_of_decode"
    assert book_py =~ ~s|lambda k, v: ("binding", k, v)|
    assert book_py =~ "lambda k, v: (k, v)"
    assert book_py =~ ~s|lambda k, v: ("item", k, v)|
    refute book_py =~ "_muro_float"
    refute book_py =~ "muro_repr_decode_num"
    assert book_py =~ "muro_repr_keep_nat = True"

    assert book_pyi =~ "class Book_book"
    assert book_pyi =~ "class Entry_entry"
    assert book_pyi =~ "dict[str, list[Wire_Entry_entry]]"
    assert book_pyi =~ "dict[int, bool]"
    assert book_pyi =~ "dict[Any, bool]"
    assert book_pyi =~ ~s|Literal["k_a"]|
    assert book_pyi =~ ~s|Literal["a"]|
    assert book_pyi =~ "Wire_Entry_entry"

    if python_ready?() do
      assert_parses!(le_py)
      assert_parses!(le_pyi)
      assert_parses!(book_py)
      assert_parses!(book_pyi)
    end
  end

  test "a bool module still emits the le and map_of helpers" do
    dir = tmp("bool")

    src = """
    data Bool : Type where
      true : Bool
      false : Bool
    repr Bool := boolean
    """

    {py, pyi} = emit_py!(dir, "flags", src)
    assert py =~ "def muro_repr_le("
    assert py =~ "def muro_repr_map_of_decode("
    assert pyi =~ "def decode_bool("
    refute py =~ "_muro_float"
  end

  test "timestamp, timestamp minutes, integer string, and interned emit, and the stub types them" do
    dir = tmp("text-shapes")

    books = [
      {"ts.muro", "repr Nat := timestamp\n", "muro_repr_decode_timestamp",
       "decode_nat(value: str", "encode_nat(value: int"},
      {"mins.muro", "repr Nat := timestamp minutes\n", "muro_repr_decode_timestamp_minutes",
       "decode_nat(value: str", "encode_nat(value: int"},
      {"digits.muro", "repr Nat := integer string\n", "muro_repr_decode_integer_string",
       "decode_nat(value: str", "encode_nat(value: int"},
      {"key.muro",
       """
       data Key : Type where
         named : Nat → Key
       repr Key := interned string
       """, "muro_repr_decode_interned", "decode_key(value: str",
       "encode_key(value: tuple[Literal[\"named\"], int]"}
    ]

    for {name, src, helper, wire, decoded} <- books do
      {py, pyi} = emit_py!(dir, Path.rootname(name), src)
      assert py =~ helper
      assert pyi =~ wire
      assert pyi =~ decoded
    end

    map_src = """
    import "std:list.muro"
    data Key : Type where
      named : Nat → Key
    repr Key := interned string
    data Bag : Type where
      bag : List (Key × Nat) → Bag
    repr Bag := map_of Key => timestamp
    """

    {py, pyi} = emit_py!(dir, "bag", map_src)
    assert py =~ "muro_repr_map_of_decode"
    assert py =~ "muro_repr_decode_interned"
    assert py =~ "muro_repr_decode_timestamp"
    assert pyi =~ "dict[str, str]"
    refute py =~ "muro_repr_bin_from"
    refute py =~ "muro_repr_decode_integer_string"

    bin_src = """
    data Bit : Type where
      d1 : Bit → Bit
      z : Bit
      d2 : Bit → Bit
    data Token : Type where
      token : Bit → Token
    repr Token := interned string
    """

    {py, pyi} = emit_py!(dir, "token", bin_src)
    assert py =~ "muro_repr_bin_from"
    assert pyi =~ "decode_token(value: str"
    assert pyi =~ ~s|Literal["z"]|
    assert pyi =~ ~s|tuple[Literal["d1"], Any]|
    assert pyi =~ ~s|tuple[Literal["d2"], Any]|
    refute py =~ "muro_repr_decode_timestamp"
  end

  test "a closed map that names another type keeps its own wire class" do
    dir = tmp("nested-box")

    # `box-item` and `box_item` are different constructors and one atom.
    # A leaked type name files both TypedDicts under Inner and drops
    # Outer's fields.
    src = """
    data Inner : Type where
      box-item : Π (n : Nat) → Inner
    repr Inner := map { "n" => integer }
    data Outer : Type where
      box_item : Π (inner : Inner) → Π (k : Nat) → Outer
    repr Outer := map { "inner" => Inner, "k" => integer }
    """

    {py, pyi} = emit_py!(dir, "nested", src)
    assert py =~ "def decode_inner("
    assert py =~ "def encode_inner("
    assert py =~ "def decode_outer("
    assert py =~ "def encode_outer("

    assert length(Regex.scan(~r/class Wire_Inner_box_item\b/, pyi)) == 1
    assert length(Regex.scan(~r/class Wire_Outer_box_item\b/, pyi)) == 1
    refute pyi =~ "Wire_Inner_box_item_"
    refute pyi =~ "Wire_Outer_box_item_"

    inner = class_body!(pyi, "Wire_Inner_box_item")
    outer = class_body!(pyi, "Wire_Outer_box_item")
    assert inner =~ "n: int"
    refute inner =~ "inner:"
    assert outer =~ "inner: Wire_Inner_box_item"
    assert outer =~ "k: int"
    refute outer =~ ~r/^    n: /m

    assert pyi =~ "def decode_inner(value: Wire_Inner_box_item,"
    assert pyi =~ "def decode_outer(value: Wire_Outer_box_item,"
    refute pyi =~ "def decode_outer(value: Wire_Inner_box_item,"

    assert pyi =~ "class Inner_box_item:"
    assert pyi =~ "class Outer_box_item:"
    assert class_body!(pyi, "Inner_box_item") =~ "n: int"

    assert class_body!(pyi, "Outer_box_item") =~
             "inner: tuple[Literal[\"box_item\"], int]"

    assert class_body!(pyi, "Outer_box_item") =~ "k: int"

    if python_ready?(), do: assert_parses!(pyi)
  end

  test "a map_of key that is an integer newtype is dict[int, ...]" do
    dir = tmp("int-key")

    wrap = """
    import "std:list.muro"
    import "std:bool.muro"
    data Id : Type where
      id : Nat → Id
    repr Id := integer
    data Bag : Type where
      bag : List (Id × Bool) → Bag
    repr Bag := map_of Id => boolean
    """

    unwrap = """
    import "std:list.muro"
    import "std:bool.muro"
    data Tag : Type where
      tag : Nat → Tag
    repr Tag := tag => integer
    data Bag : Type where
      bag : List (Tag × Bool) → Bag
    repr Bag := map_of Tag => boolean
    """

    for {name, src} <- [{"wrap", wrap}, {"unwrap", unwrap}] do
      {py, pyi} = emit_py!(dir, name, src)
      assert py =~ "def decode_bag(", name
      assert pyi =~ "dict[int, bool]", name
      refute pyi =~ "dict[Any,", name
      assert pyi =~ "def decode_bag(value: dict[int, bool]", name
      if python_ready?(), do: assert_parses!(pyi)
    end
  end

  test "a map_of key with an integer evidence bound is dict[int, ...]" do
    dir = tmp("le-key")

    src = """
    import "std:le.muro"
    import "std:list.muro"
    import "std:bool.muro"
    data Qty : Type where
      qty : Π (n : Nat) → Π (ok : Le 1 n) → Qty
    repr Qty := integer
    data Bag : Type where
      bag : List (Qty × Bool) → Bag
    repr Bag := map_of Qty => boolean
    """

    {py, pyi} = emit_py!(dir, "qty", src)
    assert py =~ "def decode_bag("
    assert py =~ "muro_repr_le("
    assert pyi =~ "dict[int, bool]"
    refute pyi =~ "dict[Any,"
    assert pyi =~ "def decode_bag(value: dict[int, bool]"
    assert pyi =~ "ok: None"
    if python_ready?(), do: assert_parses!(pyi)
  end

  @tag skip: @python_skip
  test "python, javascript, and elixir agree on evidence fields and map_of" do
    dir = tmp("live")
    write!(dir, "le.muro", le_book())
    write!(dir, "book.muro", book_book())
    assert {:ok, [le_py, _]} = Muro.emit_python(Path.join(dir, "le.muro"))
    assert {:ok, [book_py, _]} = Muro.emit_python(Path.join(dir, "book.muro"))
    assert {:ok, _} = Muro.emit_js(Path.join(dir, "le.muro"))
    assert {:ok, _} = Muro.emit_js(Path.join(dir, "book.muro"))

    le = compile_file!(Path.join(dir, "le.muro"), MuroPyReprLe)
    book = compile_file!(Path.join(dir, "book.muro"), MuroPyReprBook)
    assert_le!(le)
    assert_book!(book)

    le_ops = le_ops()
    book_ops = book_ops()
    py_le = run_py!(dir, "le", le_ops)
    py_book = run_py!(dir, "book", book_ops)
    ex_le = run_elixir(le, le_ops)
    ex_book = run_elixir(book, book_ops)
    assert_agree(py_le, ex_le, le_ops)

    # Elixir raises on a duplicate key and can store a tuple key. A plain
    # integer has no cap there. Python returns those as error dicts, and
    # it refuses an integer above 1_000_000.
    host_gap = ["pairs-enc", "book-dup", "coll-big"]

    assert_agree(py_book, ex_book, Enum.reject(book_ops, &(&1["id"] in host_gap)))

    probe = run_probe!(dir)
    assert probe["short"] == "bad_value"
    assert probe["float"] == "encode_bag: duplicate map key 1.0"
    assert probe["bool"] == "encode_bag: duplicate map key 1"
    assert probe["atom"] == "encode_bag: duplicate map key :yes"
    assert probe["list_k"] == "unhashable_key"
    assert probe["list"] == "encode_pairs: unhashable map key [0, 1]"
    assert probe["pairs_k"] == "unhashable_key"
    assert probe["pairs"] == "encode_pairs: unhashable map key [0, 1]"
    assert probe["violate"] == %{"lo" => 9, "hi" => 1}

    pairs = result!(py_book, "pairs-enc")
    assert pairs["status"] == "error"
    assert pairs["reason"]["k"] == "unhashable_key"
    ex_pairs = result!(ex_book, "pairs-enc")
    assert ex_pairs["status"] == "ok"

    dup = result!(py_book, "book-dup")
    assert dup["status"] == "error"
    assert dup["reason"]["k"] == "duplicate_key"
    assert dup["reason"]["message"] == ~s(encode_book: duplicate map key "a")

    big = result!(py_book, "coll-big")
    assert big["status"] == "error"
    assert big["reason"]["k"] == "nat_too_large"
    assert big["reason"]["value"] == 1_000_001

    case System.find_executable("node") do
      node when is_binary(node) ->
        js_le = run_js!(dir, "le", le_ops, node)
        js_book = run_js!(dir, "book", book_ops, node)
        # 1.0 is an integer in JavaScript and not_integer in Python and Elixir.
        # JavaScript shares Python's integer cap. Elixir does not.
        js_le_ops = Enum.reject(le_ops, &(&1["id"] == "span-one"))
        py_js_book = Enum.reject(book_ops, &(&1["id"] in ["pairs-enc", "book-dup"]))
        ex_js_book = Enum.reject(book_ops, &(&1["id"] in host_gap))
        assert_agree(py_le, js_le, js_le_ops)
        assert_agree(ex_le, js_le, js_le_ops)
        assert_agree(py_book, js_book, py_js_book)
        assert_agree(ex_book, js_book, ex_js_book)

        js_dup = result!(js_book, "book-dup")
        assert js_dup["reason"] == dup["reason"]
        js_pairs = result!(js_book, "pairs-enc")
        assert js_pairs["status"] == "ok"
        assert canon(js_pairs["wire"]) == canon(ex_pairs["wire"])

        node!(node, dir, """
        import * as le from "./le.mjs";
        const got = le.decode_span({ lo: 1.0, hi: 2 });
        if (got.error) {
          console.log(JSON.stringify(got));
          process.exit(1);
        }
        const v = got.ok.value;
        const ok = v.tag === "mkSpan" && v.fields[0] === 1n && v.fields[1] === 2n && v.fields[2] === null;
        if (!ok) {
          console.log(JSON.stringify(v, (_k, x) => typeof x === "bigint" ? String(x) : x));
          process.exit(1);
        }
        console.log("ok");
        """)

      _ ->
        :ok
    end

    assert Path.basename(le_py) == "le.py"
    assert Path.basename(book_py) == "book.py"
  end

  defp assert_le!(mod) do
    empty = mod.muro_repr_table_new()

    {:ok, {:mkSpan, 1, 4, :tt}, _} = mod.decode_span(%{"lo" => 1, "hi" => 4})
    {:ok, {:mkSpan, 1, 4, :tt}, _} = mod.decode_span(%{"lo" => 1, "hi" => 4, "note" => "x"})
    {:ok, {:mkSpan, 2, 2, :tt}, _} = mod.decode_span(%{"lo" => 2, "hi" => 2})
    assert mod.encode_span({:mkSpan, 1, 4, :tt}, empty) == %{"lo" => 1, "hi" => 4}
    assert mod.encode_span({:mkSpan, 9, 1, :tt}, empty) == %{"lo" => 9, "hi" => 1}

    assert mod.decode_span(%{"lo" => 5, "hi" => 2}) ==
             {:error, {[], {:constraint, :mkSpan, 2, "ok"}}}

    assert mod.decode_span(%{"lo" => -1, "hi" => 0}) ==
             {:error, {["lo"], {:negative_integer, -1}}}

    assert mod.decode_span(%{"lo" => "x", "hi" => 1}) == {:error, {["lo"], {:not_integer, "x"}}}
    assert mod.decode_span(%{"lo" => true, "hi" => 1}) == {:error, {["lo"], {:not_integer, true}}}
    assert mod.decode_span(%{"lo" => 1.0, "hi" => 2}) == {:error, {["lo"], {:not_integer, 1.0}}}
    assert mod.decode_span(%{"lo" => 1.5, "hi" => 2}) == {:error, {["lo"], {:not_integer, 1.5}}}
    assert mod.decode_span(%{"lo" => 1}) == {:error, {[], {:missing_key, "hi"}}}
    assert mod.decode_span("no") == {:error, {[], {:not_map, "no"}}}
    assert mod.decode_span(nil) == {:error, {[], {:not_map, nil}}}
    assert mod.decode_span([1]) == {:error, {[], {:not_map, [1]}}}

    assert_raise FunctionClauseError, fn ->
      mod.encode_span({:mkSpan, 1, 2}, empty)
    end

    {:ok, {:gap, 1, 2, :tt}, _} = mod.decode_gap(%{"lo" => 1, "hi" => 2})
    {:ok, {:gap, 0, 1, :tt}, _} = mod.decode_gap(%{"lo" => 0, "hi" => 1})
    assert mod.decode_gap(%{"lo" => 2, "hi" => 2}) == {:error, {[], {:constraint, :gap, 2, "ok"}}}
    {:ok, {:room, 3, 2, :tt}, _} = mod.decode_room(%{"lo" => 3, "hi" => 2})

    assert mod.decode_room(%{"lo" => 4, "hi" => 2}) ==
             {:error, {[], {:constraint, :room, 2, "ok"}}}

    {:ok, {:chain, 1, 2, 3, :tt, :tt}, _} = mod.decode_chain(%{"a" => 1, "b" => 2, "c" => 3})

    assert mod.decode_chain(%{"a" => 2, "b" => 1, "c" => 0}) ==
             {:error, {[], {:constraint, :chain, 3, "ab"}}}

    assert mod.decode_chain(%{"a" => 1, "b" => 2, "c" => 0}) ==
             {:error, {[], {:constraint, :chain, 4, "bc"}}}

    {:ok, {:same, 7, :tt}, _} = mod.decode_same(7)
    assert mod.encode_same({:same, 7, :tt}, empty) == 7
    assert mod.decode_qty(0) == {:error, {[], {:constraint, :qty, 1, "ok"}}}
    {:ok, {:qty, 1, :tt}, _} = mod.decode_qty(1)
    {:ok, {:qty, 4, :tt}, _} = mod.decode_qty(4)
    {:ok, {:gate, 3, :tt}, _} = mod.decode_gate(3)
    assert mod.decode_gate(4) == {:error, {[], {:constraint, :gate, 1, "ok"}}}
    assert mod.decode_box(0) == {:error, {[], {:constraint, :box, 1, "ok"}}}
    {:ok, {:box, 1, :tt}, _} = mod.decode_box(1)
    {:ok, {:deep, 2, :tt}, _} = mod.decode_deep(2)
    assert mod.decode_deep(3) == {:error, {[], {:constraint, :deep, 1, "ok"}}}

    {:ok, {:head, :tt, 4}, _} = mod.decode_head(%{"n" => 4})
    assert mod.encode_head({:head, :tt, 4}, empty) == %{"n" => 4}
    assert mod.decode_lead(%{"n" => 3}) == {:error, {[], {:constraint, :lead, 0, "ok"}}}
    assert mod.decode_lead(%{"n" => -1}) == {:error, {["n"], {:negative_integer, -1}}}
    {:ok, {:yes, :tt}, _} = mod.decode_yes(nil)
    assert mod.encode_yes({:yes, :tt}, empty) == nil
    assert mod.decode_never(nil) == {:error, {[], {:constraint, :never, 0, "ok"}}}

    {:ok, {:pad, 1, 4, :tt, 9}, _} = mod.decode_pad(%{"lo" => 1, "hi" => 4, "k" => 9})

    assert mod.decode_pad(%{"lo" => 5, "hi" => 1, "k" => 0}) ==
             {:error, {[], {:constraint, :pad, 2, "ord"}}}

    {:ok, {:tup, 1, 4, :tt}, _} = mod.decode_tup({1, 4})
    assert mod.decode_tup({5, 2}) == {:error, {[], {:constraint, :tup, 2, "ord"}}}
    {:ok, {:rev, 4, 1, :tt}, _} = mod.decode_rev(%{"lo" => 4, "hi" => 1})

    assert mod.decode_rev(%{"lo" => 1, "hi" => 4}) ==
             {:error, {[], {:constraint, :rev, 2, "ord"}}}

    {:ok, {:band, 1, 4, :tt}, _} = mod.decode_pick(%{"lo" => 1, "hi" => 4})
    {:ok, :none, _} = mod.decode_pick(nil)
    assert mod.decode_pick(3) == {:error, {[], {:no_variant, [:band, :none], 3}}}

    assert mod.decode_pick(%{"lo" => 5, "hi" => 1}) ==
             {:error, {[], {:constraint, :band, 2, "ord"}}}

    assert mod.decode_closed(%{"lo" => 1, "hi" => 2, "z" => 0}) ==
             {:error, {[], {:unexpected_key, "z"}}}

    good = %{"lo" => 1, "hi" => 2}
    bad = %{"lo" => 5, "hi" => 1}
    assert mod.decode_nest({bad, good}) == {:error, {[0], {:constraint, :mkSpan, 2, "ok"}}}
    assert mod.decode_nest({good, bad}) == {:error, {[1], {:constraint, :mkSpan, 2, "ok"}}}

    {:ok, {:nest, {:mkSpan, 1, 2, :tt}, {:mkSpan, 0, 0, :tt}}, _} =
      mod.decode_nest({good, %{"lo" => 0, "hi" => 0}})
  end

  defp assert_book!(mod) do
    empty = mod.muro_repr_table_new()
    wire = %{"a" => [%{"n" => 2}, %{"n" => 1}], "b" => []}

    {:ok, got, table} = mod.decode_book(wire)

    assert got ==
             {:book,
              {:cons, {:binding, :k_a, {:cons, {:entry, 2}, {:cons, {:entry, 1}, nil}}},
               {:cons, {:binding, :k_b, nil}, nil}}}

    assert mod.encode_book(got, table) == wire
    assert mod.decode_book(%{}) == {:ok, {:book, nil}, empty}
    assert mod.encode_book({:book, nil}, empty) == %{}
    assert mod.decode_book("no") == {:error, {[], {:not_map, "no"}}}

    assert mod.decode_book(%{"c" => []}) ==
             {:error, {[{:key, "c"}], {:no_variant, [:k_a, :k_b], "c"}}}

    assert mod.decode_book(%{"a" => "x"}) == {:error, {["a"], {:not_list, "x"}}}

    assert mod.decode_book(%{"a" => [%{"n" => -1}]}) ==
             {:error, {["a", 0, "n"], {:negative_integer, -1}}}

    assert mod.decode_book(%{"a" => [%{}]}) == {:error, {["a", 0], {:missing_key, "n"}}}

    unsorted =
      {:book,
       {:cons, {:binding, :k_b, nil}, {:cons, {:binding, :k_a, {:cons, {:entry, 1}, nil}}, nil}}}

    assert mod.encode_book(unsorted, empty) == %{"a" => [%{"n" => 1}], "b" => []}

    dup = {:book, {:cons, {:binding, :k_a, nil}, {:cons, {:binding, :k_a, nil}, nil}}}

    assert_raise ArgumentError, ~s(encode_book: duplicate map key "a"), fn ->
      mod.encode_book(dup, empty)
    end

    {:ok, {:bag, nil}, _} = mod.decode_bag(%{})

    {:ok, {:bag, {:cons, {0, false}, {:cons, {1, true}, nil}}}, _} =
      mod.decode_bag(%{1 => true, 0 => false})

    assert mod.decode_bag("no") == {:error, {[], {:not_map, "no"}}}
    assert mod.decode_bag(%{1.0 => true}) == {:error, {[{:key, 1.0}], {:not_integer, 1.0}}}
    assert mod.decode_bag(%{1 => "x"}) == {:error, {[1], {:not_boolean, "x"}}}
    assert mod.decode_bag(%{"x" => true}) == {:error, {[{:key, "x"}], {:not_integer, "x"}}}
    {:ok, {:rows, {:cons, {:item, 0, true}, nil}}, _} = mod.decode_rows(%{0 => true})

    assert mod.decode_coll(%{0 => true, "x" => false}) ==
             {:error, {[], {:keys_collide, 0, "x"}}}

    assert mod.decode_coll(%{-1 => true, 0 => false}) ==
             {:error, {[], {:keys_collide, -1, 0}}}

    assert mod.decode_coll(%{0 => false, 1.5 => true}) ==
             {:error, {[], {:keys_collide, 0, 1.5}}}

    {:ok, {:coll, {:cons, {0, true}, nil}}, _} = mod.decode_coll(%{-1 => true})
    {:ok, {:coll, {:cons, {0, true}, nil}}, _} = mod.decode_coll(%{"x" => true})
    {:ok, {:coll, {:cons, {0, true}, nil}}, _} = mod.decode_coll(%{1.5 => true})

    {:ok, {:coll, {:cons, {1_000_001, true}, nil}}, _} = mod.decode_coll(%{1_000_001 => true})

    assert mod.encode_pairs({:pairs, {:cons, {{:pair, 0, 1}, true}, nil}}, empty) ==
             %{{0, 1} => true}

    outer = %{"a" => %{"a" => 1, "b" => 2}, "b" => %{}}
    {:ok, nested, ntable} = mod.decode_outer(outer)
    assert mod.encode_outer(nested, ntable) == outer

    {:ok, {:inner, {:cons, {:k_a, 2}, {:cons, {:k_b, 1}, nil}}}, _} =
      mod.decode_inner(%{"b" => 1, "a" => 2})
  end

  defp le_ops do
    span = fn lo, hi -> m([{"lo", lo}, {"hi", hi}]) end

    [
      round("span-ok", "decode_span", "encode_span", span.(1, 4), "all"),
      round("span-eq", "decode_span", "encode_span", span.(2, 2), "all"),
      round(
        "span-open",
        "decode_span",
        "encode_span",
        m([{"lo", 1}, {"hi", 4}, {"note", "x"}]),
        "all"
      ),
      dec("span-hi", "decode_span", span.(5, 2)),
      dec("span-neg", "decode_span", span.(-1, 0)),
      dec("span-str", "decode_span", span.("x", 1)),
      dec("span-bool", "decode_span", span.(true, 1)),
      dec("span-frac", "decode_span", span.({:f, "1.5"}, 2)),
      dec("span-miss", "decode_span", m([{"lo", 1}])),
      dec("span-nomap", "decode_span", "no"),
      dec("span-null", "decode_span", nil),
      dec("span-list", "decode_span", l([1])),
      enc("span-bad-enc", "encode_span", ["c", "mkSpan", 9, 1, ["ev"]]),
      round("gap-ok", "decode_gap", "encode_gap", span.(1, 2), "all"),
      round("gap-one", "decode_gap", "encode_gap", span.(0, 1), "all"),
      dec("gap-eq", "decode_gap", span.(2, 2)),
      round("room-ok", "decode_room", "encode_room", span.(3, 2), "all"),
      dec("room-bad", "decode_room", span.(4, 2)),
      round("chain-ok", "decode_chain", "encode_chain", m([{"a", 1}, {"b", 2}, {"c", 3}]), "all"),
      dec("chain-ab", "decode_chain", m([{"a", 2}, {"b", 1}, {"c", 0}])),
      dec("chain-bc", "decode_chain", m([{"a", 1}, {"b", 2}, {"c", 0}])),
      round("same-7", "decode_same", "encode_same", 7, "all"),
      dec("qty-0", "decode_qty", 0),
      round("qty-1", "decode_qty", "encode_qty", 1, "all"),
      round("qty-4", "decode_qty", "encode_qty", 4, "all"),
      round("gate-3", "decode_gate", "encode_gate", 3, "all"),
      dec("gate-4", "decode_gate", 4),
      dec("box-0", "decode_box", 0),
      round("box-1", "decode_box", "encode_box", 1, "all"),
      round("deep-2", "decode_deep", "encode_deep", 2, "all"),
      dec("deep-3", "decode_deep", 3),
      round("head-4", "decode_head", "encode_head", m([{"n", 4}]), "all"),
      dec("lead-3", "decode_lead", m([{"n", 3}])),
      dec("lead-neg", "decode_lead", m([{"n", -1}])),
      round("yes", "decode_yes", "encode_yes", nil, "all"),
      dec("never", "decode_never", nil),
      round("pad-ok", "decode_pad", "encode_pad", m([{"lo", 1}, {"hi", 4}, {"k", 9}]), "all"),
      dec("pad-bad", "decode_pad", m([{"lo", 5}, {"hi", 1}, {"k", 0}])),
      round("tup-ok", "decode_tup", "encode_tup", t([1, 4]), "all"),
      dec("tup-bad", "decode_tup", t([5, 2])),
      round("rev-ok", "decode_rev", "encode_rev", span.(4, 1), "all"),
      dec("rev-bad", "decode_rev", span.(1, 4)),
      round("pick-band", "decode_pick", "encode_pick", span.(1, 4), "all"),
      round("pick-none", "decode_pick", "encode_pick", nil, "all"),
      dec("pick-int", "decode_pick", 3),
      dec("pick-bad", "decode_pick", span.(5, 1)),
      dec("closed-extra", "decode_closed", m([{"lo", 1}, {"hi", 2}, {"z", 0}])),
      round("closed-ok", "decode_closed", "encode_closed", span.(1, 2), "all"),
      round(
        "nest-ok",
        "decode_nest",
        "encode_nest",
        t([span.(1, 2), span.(0, 0)]),
        "all"
      ),
      dec("nest-0", "decode_nest", t([span.(5, 1), span.(1, 2)])),
      dec("nest-1", "decode_nest", t([span.(1, 2), span.(5, 1)])),
      dec("span-one", "decode_span", m([{"lo", {:f, "1.0"}}, {"hi", 2}]))
    ]
  end

  defp book_ops do
    entry = fn n -> m([{"n", n}]) end

    full =
      m([
        {"a", l([entry.(2), entry.(1)])},
        {"b", l([])}
      ])

    [
      round("book-full", "decode_book", "encode_book", full, "all"),
      round("book-empty", "decode_book", "encode_book", m([]), "all"),
      dec("book-nomap", "decode_book", "no"),
      dec("book-key", "decode_book", m([{"c", l([])}])),
      dec("book-val", "decode_book", m([{"a", "x"}])),
      dec("book-neg", "decode_book", m([{"a", l([entry.(-1)])}])),
      dec("book-miss", "decode_book", m([{"a", l([m([])])}])),
      enc(
        "book-unsorted",
        "encode_book",
        [
          "c",
          "book",
          [
            "c",
            "cons",
            ["c", "binding", ["a", "k_b"], ["a", "nil"]],
            [
              "c",
              "cons",
              ["c", "binding", ["a", "k_a"], ["c", "cons", ["c", "entry", 1], ["a", "nil"]]],
              ["a", "nil"]
            ]
          ]
        ]
      ),
      enc(
        "book-dup",
        "encode_book",
        [
          "c",
          "book",
          [
            "c",
            "cons",
            ["c", "binding", ["a", "k_a"], ["a", "nil"]],
            ["c", "cons", ["c", "binding", ["a", "k_a"], ["a", "nil"]], ["a", "nil"]]
          ]
        ]
      ),
      round("bag-sorted", "decode_bag", "encode_bag", m([{1, true}, {0, false}]), "all"),
      round("bag-empty", "decode_bag", "encode_bag", m([]), "all"),
      dec("bag-nomap", "decode_bag", "no"),
      dec("bag-key", "decode_bag", m([{"x", true}])),
      dec("bag-val", "decode_bag", m([{1, "x"}])),
      dec("bag-frac", "decode_bag", m([{{:f, "1.5"}, true}])),
      round("rows-0", "decode_rows", "encode_rows", m([{0, true}]), "all"),
      dec("coll-sx", "decode_coll", m([{0, true}, {"x", false}])),
      dec("coll-neg", "decode_coll", m([{-1, true}, {0, false}])),
      dec("coll-frac", "decode_coll", m([{0, false}, {{:f, "1.5"}, true}])),
      round("coll-else-neg", "decode_coll", "encode_coll", m([{-1, true}]), "all"),
      round("coll-else-str", "decode_coll", "encode_coll", m([{"x", true}]), "all"),
      round("coll-else-frac", "decode_coll", "encode_coll", m([{{:f, "1.5"}, true}]), "all"),
      dec("coll-big", "decode_coll", m([{1_000_001, true}])),
      round(
        "outer",
        "decode_outer",
        "encode_outer",
        m([{"a", m([{"a", 1}, {"b", 2}])}, {"b", m([])}]),
        "wire"
      ),
      round("inner", "decode_inner", "encode_inner", m([{"b", 1}, {"a", 2}]), "wire"),
      round("inner-empty", "decode_inner", "encode_inner", m([]), "wire"),
      enc(
        "pairs-enc",
        "encode_pairs",
        [
          "c",
          "pairs",
          [
            "c",
            "cons",
            ["p", ["c", "pair", 0, 1], ["a", "true"]],
            ["a", "nil"]
          ]
        ]
      )
    ]
  end

  defp dec(id, fun, wire),
    do: %{"id" => id, "op" => "decode", "fun" => fun, "wire" => tag(wire), "cmp" => "term"}

  defp enc(id, fun, term),
    do: %{"id" => id, "op" => "encode", "fun" => fun, "term" => term, "cmp" => "wire"}

  defp round(id, dec, enc, wire, cmp) do
    %{"id" => id, "op" => "round", "dec" => dec, "enc" => enc, "wire" => tag(wire), "cmp" => cmp}
  end

  defp m(pairs), do: {:m, pairs}
  defp l(xs), do: {:l, xs}
  defp t(xs), do: {:t, xs}

  defp tag({:m, pairs}) do
    %{"$" => "map", "e" => Enum.map(pairs, fn {k, v} -> [tag(k), tag(v)] end)}
  end

  defp tag({:l, xs}), do: %{"$" => "list", "e" => Enum.map(xs, &tag/1)}
  defp tag({:t, xs}), do: %{"$" => "tuple", "e" => Enum.map(xs, &tag/1)}
  defp tag({:f, s}), do: %{"$" => "float", "e" => s}
  defp tag(other), do: other

  defp assert_agree(left, right, ops) do
    for op <- ops do
      a = result!(left, op["id"])
      b = result!(right, op["id"])
      va = canon(view(a, op["cmp"]))
      vb = canon(view(b, op["cmp"]))

      assert va == vb, """
      #{op["id"]}
      #{Jason.encode!(va)}
      #{Jason.encode!(vb)}
      """
    end
  end

  defp result!(rows, id) do
    case Enum.find(rows, &(&1["id"] == id)) do
      nil -> flunk("missing #{id}")
      row -> row
    end
  end

  defp view(%{"status" => "ok"} = row, "all"), do: Map.take(row, ["status", "term", "wire"])
  defp view(%{"status" => "ok"} = row, "term"), do: Map.take(row, ["status", "term"])
  defp view(%{"status" => "ok"} = row, "wire"), do: Map.take(row, ["status", "wire"])
  defp view(row, _), do: Map.take(row, ["status", "path", "reason", "class", "message"])

  defp canon(%{"$" => "map", "e" => pairs}) when is_list(pairs) do
    entries =
      pairs
      |> Enum.map(fn [k, v] -> [canon(k), canon(v)] end)
      |> Enum.sort_by(&sort_key(hd(&1)))

    %{"$" => "map", "e" => entries}
  end

  defp canon(%{"$" => kind, "e" => xs} = row)
       when kind in ["seq", "list", "tuple"] and is_list(xs) do
    %{row | "e" => Enum.map(xs, &canon/1)}
  end

  defp canon(list) when is_list(list), do: Enum.map(list, &canon/1)
  defp canon(%{} = map), do: Map.new(map, fn {k, v} -> {k, canon(v)} end)
  defp canon(other), do: other

  defp sort_key(v) when is_integer(v), do: {0, 0, v, ""}
  defp sort_key(v) when is_float(v), do: {0, 1, v, ""}
  defp sort_key(true), do: {1, 0, 1, ""}
  defp sort_key(false), do: {1, 0, 0, ""}
  defp sort_key(nil), do: {1, 1, 0, ""}
  defp sort_key(v) when is_binary(v), do: {4, 0, 0, v}
  defp sort_key(%{"$" => "atom", "e" => e}), do: {1, 2, 0, to_string(e)}
  defp sort_key(%{"$" => "float", "e" => e}), do: {0, 1, 0, to_string(e)}
  defp sort_key(other), do: {9, 0, 0, Jason.encode!(other)}

  defp run_elixir(mod, ops) do
    Enum.map(ops, fn op ->
      row =
        try do
          run_op(mod, op)
        rescue
          e in [ArgumentError, FunctionClauseError] ->
            %{
              "status" => "raise",
              "class" => e.__struct__ |> Module.split() |> List.last(),
              "message" => Exception.message(e)
            }
        end

      Map.put(row, "id", op["id"])
    end)
  end

  defp run_op(mod, %{"op" => "decode", "fun" => fun, "wire" => wire}) do
    case apply(mod, String.to_atom(fun), [inflate(wire)]) do
      {:ok, value, _} -> %{"status" => "ok", "term" => dump_term(value)}
      {:error, {path, reason}} -> dump_error(path, reason)
    end
  end

  defp run_op(mod, %{"op" => "encode", "fun" => fun, "term" => term}) do
    wire = apply(mod, String.to_atom(fun), [build_term(term), mod.muro_repr_table_new()])
    %{"status" => "ok", "wire" => dump_wire(wire)}
  end

  defp run_op(mod, %{"op" => "round", "dec" => dec, "enc" => enc, "wire" => wire}) do
    case apply(mod, String.to_atom(dec), [inflate(wire)]) do
      {:error, {path, reason}} ->
        dump_error(path, reason)

      {:ok, value, table} ->
        encoded = apply(mod, String.to_atom(enc), [value, table])

        case apply(mod, String.to_atom(dec), [encoded]) do
          {:ok, again, _} ->
            %{"status" => "ok", "term" => dump_term(again), "wire" => dump_wire(encoded)}

          {:error, {path, reason}} ->
            dump_error(path, reason)
        end
    end
  end

  defp dump_error(path, reason) do
    %{"status" => "error", "path" => dump_path(path), "reason" => dump_reason(reason)}
  end

  defp inflate(%{"$" => "map", "e" => pairs}) do
    Map.new(pairs, fn [k, v] -> {inflate(k), inflate(v)} end)
  end

  defp inflate(%{"$" => "list", "e" => xs}), do: Enum.map(xs, &inflate/1)

  defp inflate(%{"$" => "tuple", "e" => xs}) do
    xs |> Enum.map(&inflate/1) |> List.to_tuple()
  end

  defp inflate(%{"$" => "float", "e" => s}) when is_binary(s), do: String.to_float(s)
  defp inflate(other), do: other

  defp build_term(n) when is_integer(n), do: n
  defp build_term(["ev"]), do: :tt
  defp build_term(["a", "nil"]), do: nil
  defp build_term(["a", "true"]), do: true
  defp build_term(["a", "false"]), do: false
  defp build_term(["a", name]) when is_binary(name), do: String.to_atom(name)

  defp build_term(["c", name | fields]) do
    List.to_tuple([build_atom(name) | Enum.map(fields, &build_term/1)])
  end

  defp build_term(["p" | fields]) do
    List.to_tuple(Enum.map(fields, &build_term/1))
  end

  defp build_atom("nil"), do: nil
  defp build_atom("true"), do: true
  defp build_atom("false"), do: false
  defp build_atom(name), do: String.to_atom(name)

  defp dump_term(nil), do: ["a", "nil"]
  defp dump_term(:tt), do: ["ev"]
  defp dump_term(true), do: ["a", "true"]
  defp dump_term(false), do: ["a", "false"]
  defp dump_term(n) when is_integer(n), do: n
  defp dump_term(n) when is_float(n), do: ["f", Float.to_string(n)]
  defp dump_term(a) when is_atom(a), do: ["a", Atom.to_string(a)]

  defp dump_term(t) when is_tuple(t) do
    [h | rest] = Tuple.to_list(t)

    if is_atom(h) and h not in [true, false, nil] do
      ["c", Atom.to_string(h) | Enum.map(rest, &dump_term/1)]
    else
      ["p" | Enum.map(Tuple.to_list(t), &dump_term/1)]
    end
  end

  defp dump_wire(nil), do: nil
  defp dump_wire(true), do: true
  defp dump_wire(false), do: false
  defp dump_wire(n) when is_integer(n), do: n
  defp dump_wire(n) when is_float(n), do: n
  defp dump_wire(b) when is_binary(b), do: b
  defp dump_wire(a) when is_atom(a), do: %{"$" => "atom", "e" => Atom.to_string(a)}

  defp dump_wire(t) when is_tuple(t) do
    %{"$" => "seq", "e" => t |> Tuple.to_list() |> Enum.map(&dump_wire/1)}
  end

  defp dump_wire(l) when is_list(l), do: %{"$" => "seq", "e" => Enum.map(l, &dump_wire/1)}

  defp dump_wire(m) when is_map(m) do
    %{"$" => "map", "e" => Enum.map(m, fn {k, v} -> [dump_wire(k), dump_wire(v)] end)}
  end

  defp dump_path(path) when is_list(path) do
    Enum.map(path, fn
      {:key, k} -> %{"k" => "key", "key" => dump_shown(k)}
      other -> dump_shown(other)
    end)
  end

  defp dump_shown(a) when is_atom(a) and a not in [nil, true, false] do
    %{"$" => "atom", "e" => Atom.to_string(a)}
  end

  defp dump_shown(other), do: dump_wire(other)

  defp dump_reason({:constraint, ctor, idx, name}) do
    %{"k" => "constraint", "ctor" => atom_name(ctor), "field" => idx, "name" => name}
  end

  defp dump_reason({:keys_collide, a, b}) do
    %{"k" => "keys_collide", "a" => dump_shown(a), "b" => dump_shown(b)}
  end

  defp dump_reason({:no_variant, names, value}) do
    %{"k" => "no_variant", "names" => Enum.map(names, &atom_name/1), "value" => dump_wire(value)}
  end

  defp dump_reason({:missing_key, key}), do: %{"k" => "missing_key", "key" => dump_shown(key)}

  defp dump_reason({:unexpected_key, key}),
    do: %{"k" => "unexpected_key", "key" => dump_shown(key)}

  defp dump_reason({:expected, lit, got}) do
    %{"k" => "expected", "literal" => dump_shown(lit), "value" => dump_wire(got)}
  end

  defp dump_reason({k, v}) when is_atom(k) do
    %{"k" => Atom.to_string(k), "value" => dump_wire(v)}
  end

  defp atom_name(nil), do: "nil"
  defp atom_name(true), do: "true"
  defp atom_name(false), do: "false"
  defp atom_name(a) when is_atom(a), do: Atom.to_string(a)

  defp run_py!(dir, mod, ops),
    do: run_json!(dir, @python, ["_py.py", mod, ops_path!(dir, mod, ops)], py_env(dir))

  defp run_js!(dir, mod, ops, node) do
    run_json!(dir, node, ["_js.mjs", mod, ops_path!(dir, mod, ops)], %{})
  end

  defp ops_path!(dir, mod, ops) do
    path = Path.join(dir, mod <> "-ops.json")
    File.write!(path, Jason.encode!(ops))
    path
  end

  defp run_json!(dir, bin, args, env) do
    File.write!(Path.join(dir, "_py.py"), py_driver())
    File.write!(Path.join(dir, "_js.mjs"), js_driver())
    {out, code} = System.cmd(bin, args, cd: dir, env: env, stderr_to_stdout: true)
    assert code == 0, out
    Jason.decode!(out)
  end

  defp run_probe!(dir) do
    File.write!(Path.join(dir, "_probe.py"), probe_driver())

    {out, code} =
      System.cmd(@python, ["_probe.py"], cd: dir, env: py_env(dir), stderr_to_stdout: true)

    assert code == 0, out
    Jason.decode!(out)
  end

  defp node!(node, dir, script) do
    path = Path.join(dir, "_one.mjs")
    File.write!(path, script)
    {out, code} = System.cmd(node, [path], cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    out
  end

  defp python_ready? do
    case System.get_env("MURO_PYTEST_PYTHON") do
      bin when is_binary(bin) and bin != "" ->
        File.regular?(bin) or is_binary(System.find_executable(bin))

      _ ->
        is_binary(System.find_executable("python3"))
    end
  end

  defp py_env(dir) do
    System.get_env()
    |> Enum.reject(fn {key, _} -> String.starts_with?(key, "MURO_IMPL_") end)
    |> Map.new()
    |> Map.merge(%{"PYTHONPATH" => dir, "PYTHONDONTWRITEBYTECODE" => "1"})
  end

  defp emit_py!(dir, name, src) do
    path = write!(dir, name <> ".muro", src)
    assert {:ok, [file, pyi]} = Muro.emit_python(path)
    {File.read!(file), File.read!(pyi)}
  end

  defp class_body!(pyi, name) do
    case Regex.run(~r/class #{name}\b[^\n]*\n((?:    .*\n)*)/, pyi) do
      [_, body] -> body
      _ -> flunk("missing class #{name}")
    end
  end

  defp compile_file!(path, mod) do
    assert {:ok, source} = Muro.emit_file(path, mod)
    compile_source(source, mod)
  end

  defp compile_source(source, mod) do
    Code.compiler_options(ignore_module_conflict: true)

    {compiled, diagnostics} =
      Code.with_diagnostics(fn ->
        Code.compile_string(source)
      end)

    warnings = for %{severity: :warning, message: message} <- diagnostics, do: message

    if warnings != [] do
      flunk("generated #{inspect(mod)} warned:\n" <> Enum.join(warnings, "\n"))
    end

    [{^mod, _bin}] = compiled

    on_exit(fn ->
      :code.purge(mod)
      :code.delete(mod)
    end)

    mod
  end

  defp assert_parses!(source) do
    path =
      Path.join(System.tmp_dir!(), "muro-py-parse-#{System.unique_integer([:positive])}.py")

    File.write!(path, source)

    try do
      {out, code} =
        System.cmd(
          @python,
          [
            "-c",
            "import ast, pathlib, sys; ast.parse(pathlib.Path(sys.argv[1]).read_text())",
            path
          ],
          stderr_to_stdout: true
        )

      assert code == 0, out
    after
      File.rm(path)
    end
  end

  defp tmp(name) do
    dir =
      Path.join(System.tmp_dir!(), "muro-py-repr-#{name}-#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp write!(dir, name, src) do
    path = Path.join(dir, name)
    File.write!(path, src)
    path
  end

  defp le_book do
    """
    import "std:le.muro"
    data Span : Type where
      mkSpan : Π (lo : Nat) → Π (hi : Nat) → Π (ok : Le lo hi) → Span
    repr Span := map open { "lo" => integer, "hi" => integer }
    data Gap : Type where
      gap : Π (lo : Nat) → Π (hi : Nat) → Π (ok : Le (suc lo) hi) → Gap
    repr Gap := map { "lo" => integer, "hi" => integer }
    data Room : Type where
      room : Π (lo : Nat) → Π (hi : Nat) → Π (ok : Le lo (suc hi)) → Room
    repr Room := map { "lo" => integer, "hi" => integer }
    data Chain : Type where
      chain : Π (a : Nat) → Π (b : Nat) → Π (c : Nat) → Π (ab : Le a b) → Π (bc : Le b c) → Chain
    repr Chain := map { "a" => integer, "b" => integer, "c" => integer }
    data Same : Type where
      same : Π (n : Nat) → Π (ok : Le n n) → Same
    repr Same := integer
    data Qty : Type where
      qty : Π (n : Nat) → Π (ok : Le 1 n) → Qty
    repr Qty := integer
    data Gate : Type where
      gate : Π (n : Nat) → Π (ok : Le (suc n) 4) → Gate
    repr Gate := integer
    data Box : Type where
      box : Π (n : Nat) → Π (ok : Le (suc 0) n) → Box
    repr Box := integer
    data Deep : Type where
      deep : Π (n : Nat) → Π (ok : Le (suc (suc n)) 4) → Deep
    repr Deep := integer
    data Lead : Type where
      lead : Π (ok : Le 2 1) → Π (n : Nat) → Lead
    repr Lead := map { "n" => integer }
    data Head : Type where
      head : Π (ok : Le 0 1) → Π (n : Nat) → Head
    repr Head := map { "n" => integer }
    data Yes : Type where
      yes : Π (ok : Le 1 2) → Yes
    repr Yes := nil
    data Never : Type where
      never : Π (ok : Le 5 3) → Never
    repr Never := nil
    data Pad : Type where
      pad : Π (lo : Nat) → Π (hi : Nat) → Π (ord : Le lo hi) → Π (k : Nat) → Pad
    repr Pad := map { "lo" => integer, "hi" => integer, "k" => integer }
    data Tup : Type where
      tup : Π (lo : Nat) → Π (hi : Nat) → Π (ord : Le lo hi) → Tup
    repr Tup := tuple { integer, integer }
    data Rev : Type where
      rev : Π (lo : Nat) → Π (hi : Nat) → Π (ord : Le hi lo) → Rev
    repr Rev := map { "lo" => integer, "hi" => integer }
    data Pick : Type where
      band : Π (lo : Nat) → Π (hi : Nat) → Π (ord : Le lo hi) → Pick
      none : Pick
    repr Pick := band => map { "lo" => integer, "hi" => integer } | none => nil
    data Closed : Type where
      closed : Π (lo : Nat) → Π (hi : Nat) → Π (ok : Le lo hi) → Closed
    repr Closed := map { "lo" => integer, "hi" => integer }
    data Nest : Type where
      nest : Span → Span → Nest
    repr Nest := tuple { Span, Span }
    """
  end

  defp book_book do
    """
    import "std:list.muro"
    repr Bool := boolean
    data K : Type where
      k-a : K
      k-b : K
    repr K := k-a => "a" | k-b => "b"
    data Entry : Type where
      entry : Nat → Entry
    repr Entry := map { "n" => integer }
    data Binding : Type where
      binding : K → List Entry → Binding
    data Book : Type where
      book : List Binding → Book
    repr Book := map_of K => list Entry
    data Bag : Type where
      bag : List (Nat × Bool) → Bag
    repr Bag := map_of integer => boolean
    data Item : Type where
      item : Nat → Bool → Item
    data Rows : Type where
      rows : List Item → Rows
    repr Rows := map_of integer => boolean
    data Coll : Type where
      coll : List (Nat × Bool) → Coll
    repr Coll := map_of (integer else 0) => boolean
    data Pair : Type where
      pair : Nat → Nat → Pair
    repr Pair := tuple { integer, integer }
    data Pairs : Type where
      pairs : List (Pair × Bool) → Pairs
    repr Pairs := map_of Pair => boolean
    data Inner : Type where
      inner : List (K × Nat) → Inner
    repr Inner := map_of K => integer
    data Outer : Type where
      outer : List (K × Inner) → Outer
    repr Outer := map_of K => Inner
    """
  end

  defp py_driver do
    ~S"""
    import importlib, json, sys
    mod = importlib.import_module(sys.argv[1])
    with open(sys.argv[2], encoding="utf-8") as fh:
        ops = json.load(fh)

    def inflate(v):
        if isinstance(v, dict) and "$" in v:
            kind = v["$"]
            if kind == "map":
                return {inflate(k): inflate(val) for k, val in v["e"]}
            if kind in ("list", "tuple"):
                return [inflate(x) for x in v["e"]]
            if kind == "float":
                return float(v["e"])
            raise AssertionError(kind)
        return v

    def dump_wire(v):
        if v is None or v is True or v is False:
            return v
        if type(v) is int:
            return v
        if type(v) is float:
            return v
        if type(v) is str:
            return v
        if type(v).__name__ == "muro_repr_Atom":
            return {"$": "atom", "e": v.atom}
        if type(v) is list or type(v) is tuple:
            return {"$": "seq", "e": [dump_wire(x) for x in v]}
        if type(v) is dict:
            return {"$": "map", "e": [[dump_wire(k), dump_wire(val)] for k, val in v.items()]}
        return {"$": "?", "e": type(v).__name__}

    def dump_shown(v):
        if type(v) is dict and set(v.keys()) == {"atom"} and type(v.get("atom")) is str:
            return {"$": "atom", "e": v["atom"]}
        return dump_wire(v)

    def dump_term(v):
        if v is None:
            return ["ev"]
        if type(v) is bool:
            return ["b", v]
        if type(v) is int:
            return v
        if type(v) is float:
            return ["f", repr(v)]
        if type(v) is str:
            return ["a", v]
        if type(v) is tuple:
            if len(v) >= 1 and type(v[0]) is str:
                return ["c", v[0]] + [dump_term(x) for x in v[1:]]
            return ["p"] + [dump_term(x) for x in v]
        if type(v).__name__ == "muro_repr_Atom":
            return ["a", v.atom]
        return ["?", type(v).__name__]

    def dump_path(p):
        out = []
        for seg in p:
            if type(seg) is dict and seg.get("k") == "key":
                out.append({"k": "key", "key": dump_shown(seg.get("key"))})
            else:
                out.append(dump_shown(seg))
        return out

    def dump_reason(r):
        if type(r) is not dict:
            return dump_wire(r)
        out = {}
        for k, v in r.items():
            if k in ("value", "a", "b", "key", "literal"):
                out[k] = dump_shown(v)
            else:
                out[k] = v
        return out

    def pack_error(err):
        return {"status": "error", "path": dump_path(err["path"]), "reason": dump_reason(err["reason"])}

    def build_term(v):
        if type(v) is bool:
            raise AssertionError("bool")
        if type(v) is int:
            return v
        if type(v) is list and v and v[0] == "ev":
            return None
        if type(v) is list and v and v[0] == "a":
            return v[1]
        if type(v) is list and v and v[0] == "c":
            return tuple([v[1]] + [build_term(x) for x in v[2:]])
        if type(v) is list and v and v[0] == "p":
            return tuple(build_term(x) for x in v[1:])
        raise AssertionError(repr(v))

    def run(op):
        kind = op["op"]
        try:
            if kind == "decode":
                got = getattr(mod, op["fun"])(inflate(op["wire"]))
                if "error" in got:
                    return pack_error(got["error"])
                return {"status": "ok", "term": dump_term(got["ok"]["value"])}
            if kind == "encode":
                got = getattr(mod, op["fun"])(build_term(op["term"]), mod.muro_repr_table_new())
                if "error" in got:
                    return pack_error(got["error"])
                return {"status": "ok", "wire": dump_wire(got["ok"])}
            if kind == "round":
                got = getattr(mod, op["dec"])(inflate(op["wire"]))
                if "error" in got:
                    return pack_error(got["error"])
                wired = getattr(mod, op["enc"])(got["ok"]["value"], got["ok"]["table"])
                if "error" in wired:
                    return pack_error(wired["error"])
                again = getattr(mod, op["dec"])(wired["ok"])
                if "error" in again:
                    return pack_error(again["error"])
                return {"status": "ok", "term": dump_term(again["ok"]["value"]), "wire": dump_wire(wired["ok"])}
            return {"status": "crash", "message": kind}
        except Exception as err:
            return {"status": "crash", "message": type(err).__name__ + ": " + str(err)}

    out = []
    for op in ops:
        row = run(op)
        row["id"] = op["id"]
        out.append(row)
    json.dump(out, sys.stdout)
    sys.stdout.write("\n")
    """
  end

  defp js_driver do
    ~S"""
    import { readFileSync } from "node:fs";
    const mod = await import("./" + process.argv[2] + ".mjs");
    const ops = JSON.parse(readFileSync(process.argv[3], "utf8"));

    function emptyTable() {
      return { by_name: Object.create(null), by_index: Object.create(null) };
    }
    function inflate(v) {
      if (v && typeof v === "object" && !Array.isArray(v) && typeof v.$ === "string") {
        if (v.$ === "map") {
          const m = new Map();
          for (const pair of v.e) m.set(inflate(pair[0]), inflate(pair[1]));
          return m;
        }
        if (v.$ === "list" || v.$ === "tuple") return v.e.map(inflate);
        if (v.$ === "float") return Number(v.e);
        throw new Error(v.$);
      }
      return v;
    }
    function dumpWire(v) {
      if (typeof v === "bigint") return Number(v);
      if (v === null || typeof v === "boolean" || typeof v === "string") return v;
      if (typeof v === "number") return v;
      if (Array.isArray(v)) return { $: "seq", e: v.map(dumpWire) };
      if (v instanceof Map) {
        const e = [];
        for (const [k, val] of v) e.push([dumpWire(k), dumpWire(val)]);
        return { $: "map", e };
      }
      if (v && typeof v === "object" && typeof v.atom === "string" && Object.keys(v).length === 1) {
        return { $: "atom", e: v.atom };
      }
      if (v && typeof v === "object") {
        const e = [];
        for (const k of Object.keys(v)) e.push([k, dumpWire(v[k])]);
        return { $: "map", e };
      }
      return { $: "?", e: String(v) };
    }
    function dumpShown(v) {
      if (v && typeof v === "object" && !Array.isArray(v) && typeof v.atom === "string" && Object.keys(v).length === 1) {
        return { $: "atom", e: v.atom };
      }
      return dumpWire(v);
    }
    function dumpTerm(v) {
      if (v === null) return ["ev"];
      if (typeof v === "bigint") return Number(v);
      if (typeof v === "number") return Number.isInteger(v) ? v : ["f", String(v)];
      if (typeof v === "boolean") return ["b", v];
      if (Array.isArray(v)) return ["p"].concat(v.map(dumpTerm));
      if (v && typeof v === "object" && typeof v.tag === "string" && Array.isArray(v.fields)) {
        if (v.fields.length === 0) return ["a", v.tag];
        return ["c", v.tag].concat(v.fields.map(dumpTerm));
      }
      if (v && typeof v === "object" && typeof v.atom === "string") return ["a", v.atom];
      return ["?", String(v)];
    }
    function dumpPath(p) {
      return p.map((seg) => {
        if (seg && typeof seg === "object" && seg.k === "key") return { k: "key", key: dumpShown(seg.key) };
        return dumpShown(seg);
      });
    }
    function dumpReason(r) {
      if (!r || typeof r !== "object") return dumpWire(r);
      const out = {};
      for (const k of Object.keys(r)) {
        if (k === "value" || k === "a" || k === "b" || k === "key" || k === "literal") out[k] = dumpShown(r[k]);
        else out[k] = r[k];
      }
      return out;
    }
    function packError(err) {
      return { status: "error", path: dumpPath(err.path), reason: dumpReason(err.reason) };
    }
    function buildTerm(v) {
      if (typeof v === "number") return BigInt(v);
      if (Array.isArray(v) && v[0] === "ev") return null;
      if (Array.isArray(v) && v[0] === "a") return { tag: v[1], fields: [] };
      if (Array.isArray(v) && v[0] === "c") return { tag: v[1], fields: v.slice(2).map(buildTerm) };
      if (Array.isArray(v) && v[0] === "p") return v.slice(1).map(buildTerm);
      throw new Error(JSON.stringify(v));
    }
    function run(op) {
      try {
        if (op.op === "decode") {
          const got = mod[op.fun](inflate(op.wire));
          if (got.error) return packError(got.error);
          return { status: "ok", term: dumpTerm(got.ok.value) };
        }
        if (op.op === "encode") {
          const got = mod[op.fun](buildTerm(op.term), emptyTable());
          if (got.error) return packError(got.error);
          return { status: "ok", wire: dumpWire(got.ok) };
        }
        if (op.op === "round") {
          const got = mod[op.dec](inflate(op.wire));
          if (got.error) return packError(got.error);
          const wired = mod[op.enc](got.ok.value, got.ok.table);
          if (wired.error) return packError(wired.error);
          const again = mod[op.dec](wired.ok);
          if (again.error) return packError(again.error);
          return { status: "ok", term: dumpTerm(again.ok.value), wire: dumpWire(wired.ok) };
        }
        return { status: "crash", message: op.op };
      } catch (err) {
        return { status: "crash", message: String(err && err.stack ? err.stack : err) };
      }
    }
    const out = ops.map((op) => Object.assign(run(op), { id: op.id }));
    process.stdout.write(JSON.stringify(out) + "\n");
    """
  end

  defp probe_driver do
    ~S"""
    import json
    import sys
    import le
    import book

    def reason(got):
        return got["error"]["reason"]

    out = {}
    short = le.encode_span(("mkSpan", 1, 2), le.muro_repr_table_new())
    out["short"] = reason(short)["k"]

    bag = {}
    book.muro_repr_map_put(bag, 1, True, "encode_bag")
    floated = book.muro_repr_map_put(bag, 1.0, False, "encode_bag")
    out["float"] = reason(floated)["message"]

    flag = {}
    book.muro_repr_map_put(flag, True, 1, "encode_bag")
    bumped = book.muro_repr_map_put(flag, 1, 2, "encode_bag")
    out["bool"] = reason(bumped)["message"]

    atoms = {}
    book.muro_repr_map_put(atoms, book.muro_repr_atom("yes"), 1, "encode_bag")
    again = book.muro_repr_map_put(atoms, book.muro_repr_atom("yes"), 2, "encode_bag")
    out["atom"] = reason(again)["message"]

    listed = book.muro_repr_map_put({}, [0, 1], True, "encode_pairs")
    out["list_k"] = reason(listed)["k"]
    out["list"] = reason(listed)["message"]

    term = ("pairs", ("cons", (("pair", 0, 1), "true"), "nil"))
    encoded = book.encode_pairs(term, book.muro_repr_table_new())
    out["pairs_k"] = reason(encoded)["k"]
    out["pairs"] = reason(encoded)["message"]

    violated = le.encode_span(("mkSpan", 9, 1, None), le.muro_repr_table_new())
    out["violate"] = violated["ok"]
    json.dump(out, sys.stdout)
    """
  end
end
