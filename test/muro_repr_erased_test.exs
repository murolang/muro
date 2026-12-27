defmodule Muro.ReprErasedTest do
  use ExUnit.Case, async: false

  alias Muro.{Check, Emit, Parser, Repr}

  test "an erased field is not a host field, in every position" do
    assert :ok = sig(first_erased())
    assert :ok = sig(last_erased())
    assert :ok = sig(middle_erased())
    assert :ok = sig(several_erased())
    assert :ok = sig(mixed_qty())

    for src <- [first_erased(), last_erased(), middle_erased(), several_erased(), mixed_qty()] do
      book = parsed(src)
      assert {:ok, _} = Repr.plans(book, Emit.elixir_names(book))
      assert {:ok, _} = Emit.Go.Repr.plans(book)
    end
  end

  test "a grade pair stays a field, because the host value keeps it" do
    src = """
    data Box : Type where
      mk : Π (n : (0, 0) Nat) → Π (+ v : Nat) → Box
    repr Box := integer
    """

    msg = "3:1: repr Box: constructor mk has 2 fields but the shape binds 1"
    assert sig(src) == {:error, msg}
    book = parsed(src)
    assert Repr.plans(book, Emit.elixir_names(book)) == {:error, msg}
  end

  test "a later field still names the erased field it depends on" do
    src = """
    data Hold (n : Nat) : Type where
      hold : Hold n
    data Box : Type where
      mk : Π (- n : Nat) → Π (+ v : Hold n) → Box
    repr Box := integer
    """

    assert {:error, msg} = sig(src)
    assert msg =~ "constructor mk field 0 has type Hold n"
    refute msg =~ "field 1"

    book = parsed(src)
    assert {:error, plans} = Repr.plans(book, Emit.elixir_names(book))
    assert plans =~ "field 0 has type Hold n"
  end

  test "decode and encode use the live fields only" do
    mod = elixir!(first_erased(), ReprErasedFirst)
    assert {:ok, {:mk, 4}, table} = mod.decode_box(4)
    assert mod.encode_box({:mk, 4}, table) == 4

    mod = elixir!(middle_erased(), ReprErasedMiddle)
    assert {:ok, {:mk, 1, true}, table} = mod.decode_box({1, true})
    assert mod.encode_box({:mk, 1, true}, table) == {1, true}

    mod = elixir!(mixed_qty(), ReprErasedMixed)
    assert {:ok, {:mk, 2, false}, table} = mod.decode_box({2, false})
    assert mod.encode_box({:mk, 2, false}, table) == {2, false}
  end

  test "JavaScript repr checks one live field" do
    dir = tmp("js")
    path = Path.join(dir, "box.muro")
    File.write!(path, first_erased() <> "\ndef zero : run Nat := 0\n")
    assert {:ok, [mjs, _dts, _dmts]} = Muro.emit_js(path)
    source = File.read!(mjs)
    assert source =~ ~s|muro_repr_is_ctor(value, "mk", 1)|
    assert source =~ "value.fields[0]"
    refute source =~ ~s|muro_repr_is_ctor(value, "mk", 2)|
  end

  test "an erased proof does not stop List from being a host list" do
    dir = tmp("list")
    path = Path.join(dir, "elist.muro")

    File.write!(path, """
    data Bool : Type where
      true : Bool
      false : Bool

    data List (A : Type) : Type where
      nil : List A
      cons : Π (x : A) → Π (- p : Nat) → Π (xs : List A) → List A

    def keep : run Π (xs : List Bool) → List Bool :=
      λ (xs : List Bool) → xs
    """)

    assert {:ok, [_mjs, dts, _dmts]} = Muro.emit_js(path)

    assert File.read!(dts) =~
             "export function keep__js(xs: readonly boolean[]): readonly boolean[];"
  end

  test "an erased field beside Le evidence keeps the non-erased slot positions" do
    mod = elixir!(erased_le(), ReprErasedLe)

    assert mod.decode_box(0) == {:error, {[], {:constraint, :mk, 1, "ok"}}}
    assert mod.decode_box("x") == {:error, {[], {:not_integer, "x"}}}
    assert {:ok, {:mk, 3, :tt}, table} = mod.decode_box(3)
    assert mod.encode_box({:mk, 3, :tt}, table) == 3
    assert {:ok, {:mk, 3, :tt}, _} = mod.decode_box(mod.encode_box({:mk, 3, :tt}, table))

    assert mod.decode_rec(%{"n" => 4, "m" => 0}) == {:error, {[], {:constraint, :rec, 2, "ok"}}}
    assert {:ok, {:rec, 4, 2, :tt}, table} = mod.decode_rec(%{"n" => 4, "m" => 2})
    assert mod.encode_rec({:rec, 4, 2, :tt}, table) == %{"n" => 4, "m" => 2}

    assert mod.decode_tup({6, 1}) == {:error, {[], {:constraint, :tup, 1, "ok"}}}
    assert {:ok, {:tup, 5, :tt, 1}, table} = mod.decode_tup({5, 1})
    assert mod.encode_tup({:tup, 5, :tt, 1}, table) == {5, 1}

    assert mod.decode_pick(0) == {:error, {[], {:constraint, :some, 1, "ok"}}}
    assert {:ok, {:some, 2, :tt}, table} = mod.decode_pick(2)
    assert mod.encode_pick({:some, 2, :tt}, table) == 2
    assert mod.decode_pick({1, 1}) == {:error, {[], {:constraint, :pair, 2, "ok"}}}
    assert {:ok, {:pair, 1, 2, :tt}, table} = mod.decode_pick({1, 2})
    assert mod.encode_pick({:pair, 1, 2, :tt}, table) == {1, 2}
    assert {:ok, :none, _} = mod.decode_pick(nil)

    assert {:ok, {:yes, :tt}, table} = mod.decode_sure(nil)
    assert mod.encode_sure({:yes, :tt}, table) == nil
    assert mod.decode_sure(0) == {:error, {[], {:expected, nil, 0}}}
  end

  test "JavaScript emits an erased field beside Le with non-erased slot positions" do
    dir = tmp("js_le")
    path = Path.join(dir, "le_erased.muro")
    File.write!(path, erased_le() <> "\ndef zero : run Nat := 0\n")
    assert {:ok, [mjs, _dts, _dmts]} = Muro.emit_js(path)
    source = File.read!(mjs)
    assert source =~ ~s|muro_repr_is_ctor(value, "mk", 2)|
    assert source =~ ~s|muro_repr_is_ctor(value, "rec", 3)|
    assert source =~ ~s|const hostValue = { tag: "mk", fields: [value.fields[0]] };|

    assert source =~
             ~s|const hostValue = { tag: "rec", fields: [value.fields[0], value.fields[1]] };|
  end

  @node System.find_executable("node") ||
          if(File.regular?("/opt/homebrew/bin/node"), do: "/opt/homebrew/bin/node")

  @tag skip: if(@node, do: false, else: "node is not available")
  test "JavaScript decodes and encodes an erased field beside Le" do
    dir = tmp("js_le_run")
    path = Path.join(dir, "le_erased.muro")
    File.write!(path, erased_le() <> "\ndef zero : run Nat := 0\n")
    assert {:ok, [_mjs, _dts, _dmts]} = Muro.emit_js(path)

    script = Path.join(dir, "_drv.mjs")

    File.write!(script, """
    import * as m from "./le_erased.mjs";
    function check(cond, msg) { if (!cond) throw new Error(msg); }
    function dump(v) {
      if (typeof v === "bigint") return v.toString() + "n";
      if (Array.isArray(v)) return "[" + v.map(dump).join(",") + "]";
      if (v && typeof v === "object") return "{" + Object.keys(v).map((k) => k + ":" + dump(v[k])).join(",") + "}";
      return JSON.stringify(v);
    }
    function refused(r, ctor, field) {
      check(r && r.error && r.error.reason.k === "constraint", "expected constraint, got " + dump(r));
      check(r.error.reason.ctor === ctor && r.error.reason.field === field, "constraint " + dump(r.error.reason));
    }
    function ok(r) {
      check(r && r.ok && "value" in r.ok, "expected ok, got " + dump(r));
      return r.ok;
    }
    function fields(v) { return dump(v.fields); }

    refused(m.decode_box(0), "mk", 1);
    const box = ok(m.decode_box(3));
    check(box.value.tag === "mk" && fields(box.value) === "[3n,null]", dump(box.value));
    check(m.encode_box(box.value, box.table).ok === 3, "encode box");
    check(fields(ok(m.decode_box(m.encode_box(box.value, box.table).ok)).value) === "[3n,null]", "box round trip");

    refused(m.decode_rec({ n: 4, m: 0 }), "rec", 2);
    const rec = ok(m.decode_rec({ n: 4, m: 2 }));
    check(fields(rec.value) === "[4n,2n,null]", dump(rec.value));
    check(dump(m.encode_rec(rec.value, rec.table).ok) === "{n:4,m:2}", "encode rec");

    refused(m.decode_tup([6, 1]), "tup", 1);
    const tup = ok(m.decode_tup([5, 1]));
    check(fields(tup.value) === "[5n,null,1n]", dump(tup.value));
    check(dump(m.encode_tup(tup.value, tup.table).ok) === "[5,1]", "encode tup");

    refused(m.decode_pick(0), "some", 1);
    const some = ok(m.decode_pick(2));
    check(fields(some.value) === "[2n,null]", dump(some.value));
    check(m.encode_pick(some.value, some.table).ok === 2, "encode some");
    refused(m.decode_pick([1, 1]), "pair", 2);
    const pair = ok(m.decode_pick([1, 2]));
    check(fields(pair.value) === "[1n,2n,null]", dump(pair.value));
    check(dump(m.encode_pick(pair.value, pair.table).ok) === "[1,2]", "encode pair");
    check(ok(m.decode_pick(null)).value.tag === "none", "none");

    const sure = ok(m.decode_sure(null));
    check(fields(sure.value) === "[null]", dump(sure.value));
    check(m.encode_sure(sure.value, sure.table).ok === null, "encode sure");
    """)

    {out, status} = System.cmd(@node, [script], cd: dir, stderr_to_stdout: true)
    assert status == 0, out
  end

  defp erased_le do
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

  defp first_erased do
    """
    data Box : Type where
      mk : Π (- n : Nat) → Π (+ v : Nat) → Box
    repr Box := integer
    """
  end

  defp last_erased do
    """
    data Box : Type where
      mk : Π (+ v : Nat) → Π (- p : Nat) → Box
    repr Box := integer
    """
  end

  defp middle_erased do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data Box : Type where
      mk : Π (+ a : Nat) → Π (- p : Nat) → Π (+ b : Bool) → Box
    repr Bool := boolean
    repr Box := tuple { integer, boolean }
    """
  end

  defp several_erased do
    """
    data Box : Type where
      mk : Π (- a : Nat) → Π (- b : Nat) → Π (+ v : Nat) → Box
    repr Box := integer
    """
  end

  defp mixed_qty do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data Box : Type where
      mk : Π (%1 x : Nat) → Π (- p : Nat) → Π (+ y : Bool) → Box
    repr Bool := boolean
    repr Box := tuple { integer, boolean }
    """
  end

  defp parsed(src) do
    assert {:ok, book} = Parser.parse(src)
    book
  end

  defp sig(src), do: Check.check_sig(parsed(src))

  defp elixir!(src, mod) do
    dir = tmp(Atom.to_string(mod))
    path = Path.join(dir, "box.muro")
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
    dir = Path.join(System.tmp_dir!(), "muro_re_#{tag}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
