defmodule Muro.EmitJSReprTest do
  use ExUnit.Case, async: false

  alias Muro.{Emit, Parser, Prelude}

  @moduletag timeout: 180_000

  @node System.find_executable("node") ||
          if(File.regular?("/opt/homebrew/bin/node"), do: "/opt/homebrew/bin/node")

  if System.get_env("CI") && is_nil(@node) do
    raise "node is required when CI is set and was not found on PATH"
  end

  @node_skip if(is_nil(@node), do: "node not on PATH", else: false)

  @harness """
  function dump(v) {
    if (typeof v === "bigint") return v.toString() + "n";
    if (typeof v === "function") return "fn";
    if (typeof v === "symbol") return v.toString();
    if (v instanceof Map) {
      return "Map(" + [...v].map(([k, x]) => dump(k) + "=>" + dump(x)).join(", ") + ")";
    }
    if (Array.isArray(v)) return "[" + v.map(dump).join(", ") + "]";
    if (v && typeof v === "object") {
      const keys = Object.keys(v);
      if (typeof v.atom === "string" && keys.length === 1) return ":" + v.atom;
      return "{" + keys.map((k) => k + ":" + dump(v[k])).join(", ") + "}";
    }
    return JSON.stringify(v);
  }
  function same(a, b) {
    if (typeof a === "bigint" || typeof b === "bigint") return a === b;
    if (Object.is(a, b)) return true;
    if (a instanceof Map || b instanceof Map) {
      if (!(a instanceof Map) || !(b instanceof Map) || a.size !== b.size) return false;
      for (const [k, v] of a) {
        let hit = false;
        for (const [k2, v2] of b) if (same(k, k2) && same(v, v2)) hit = true;
        if (!hit) return false;
      }
      return true;
    }
    if (Array.isArray(a) || Array.isArray(b)) {
      if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
      for (let i = 0; i < a.length; i++) if (!same(a[i], b[i])) return false;
      return true;
    }
    if (a && b && typeof a === "object" && typeof b === "object") {
      const ka = Object.keys(a);
      const kb = Object.keys(b);
      if (ka.length !== kb.length) return false;
      for (const k of ka) if (!Object.hasOwn(b, k) || !same(a[k], b[k])) return false;
      return true;
    }
    return false;
  }
  function check(cond, msg) { if (!cond) throw new Error(msg); }
  function took(r) {
    if (!r || typeof r !== "object" || !Object.hasOwn(r, "ok")) throw new Error("expected ok, got " + dump(r));
    return r.ok;
  }
  function decoded(r) {
    const o = took(r);
    if (!o || typeof o !== "object" || !Object.hasOwn(o, "value") || !Object.hasOwn(o, "table")) {
      throw new Error("expected {value, table}, got " + dump(o));
    }
    return o;
  }
  function failed(r) {
    if (!r || !r.error || !Array.isArray(r.error.path)) throw new Error("expected error, got " + dump(r));
    return r.error;
  }
  function reason(r, path, k) {
    const e = failed(r);
    check(same(e.path, path), "path " + dump(e.path) + " want " + dump(path) + " :: " + dump(e));
    check(e.reason.k === k, "reason " + e.reason.k + " want " + k + " :: " + dump(e));
    return e.reason;
  }
  function T(tag, ...fields) { return { tag, fields }; }
  function names(table) { return m.muro_repr_table_names(table); }
  function mapGet(map, key) {
    for (const [k, v] of map) if (same(k, key)) return { found: true, value: v };
    return { found: false };
  }
  """

  test "a book with no repr emits no codec" do
    dir = tmp()
    {source, types} = emit_example!(dir, "maybe")
    refute source =~ "decode_"
    refute source =~ "encode_"
    refute source =~ "muro_repr_"
    refute types =~ "decode_"
    refute types =~ "ReprDecode"
    refute types =~ "muro_repr_"
  end

  test "decode and encode are emitted next to the runs" do
    dir = tmp()
    {source, types} = emit_example!(dir, "repr")

    assert source =~ "export function toggle("
    assert source =~ "export function describe("
    assert source =~ "export function widen("
    assert source =~ "export function decode_entry("
    assert source =~ "export function encode_entry("
    assert source =~ "export function decode_outcome("
    assert source =~ "export function encode_shape("
    assert source =~ "const muro_repr_nat_max = 1_000_000;"
    assert source =~ "export function muro_repr_table_new("
    assert source =~ "export function muro_repr_table_names("
    refute source =~ "export const "
    refute source =~ "muro_repr_bin_from"
    refute source =~ "SessionStepper"

    toggle = String.split(source, "export function toggle(", parts: 2) |> hd() |> byte_size()
    decode = String.split(source, "export function decode_bool(", parts: 2) |> hd() |> byte_size()
    assert toggle < decode

    assert types =~ "export type ReprDecode<T>"
    assert types =~ "export type ReprEncode"

    assert types =~
             "export function decode_entry(value: unknown, table?: ReprTable): ReprDecode<Entry>;"

    assert types =~ "export function encode_entry(value: Entry, table: ReprTable): ReprEncode;"

    assert types =~
             "export function decode_bool(value: unknown, table?: ReprTable): ReprDecode<Bool>;"

    assert types =~ "export type Nat = bigint;"

    book = load_example!("examples/repr.muro")
    assert {:ok, outline} = Emit.JS.outline(book, "repr")
    assert "decode_entry" in outline.names
    assert "encode_shape" in outline.names
    assert "muro_repr_table_new" in outline.names
    assert "export function decode_entry(value, table)" in outline.clauses
    assert "export function encode_entry(value, table)" in outline.clauses
  end

  @tag skip: @node_skip
  test "a host calls decode, the proved function, then encode" do
    dir = tmp()
    emit_example!(dir, "repr")

    node!(dir, """
    import * as m from "./repr.mjs";
    #{@harness}
    const empty = m.muro_repr_table_new();
    const dec = decoded(m.decode_entry({ id: 3, enabled: true }, empty));
    check(dec.table === empty, "empty table is reused");
    check(names(dec.table).length === 0, "no names");
    check(same(dec.value, T("entry", 3n, T("just", T("true")))), dump(dec.value));

    const flipped = m.toggle(dec.value);
    const wire = took(m.encode_entry(flipped, dec.table));
    check(same(wire, { id: 3, enabled: false }), dump(wire));
    check(Object.getPrototypeOf(wire) === null, "string-key map has no prototype");

    const described = took(m.encode_outcome(m.describe(dec.value), dec.table));
    check(same(described, { status: "on", id: 3 }), dump(described));

    const missing = decoded(m.decode_entry({ id: 3 }));
    const absent = took(m.encode_outcome(m.describe(missing.value), missing.table));
    check(absent === null, dump(absent));

    const circle = decoded(m.decode_shape({ kind: "circle", r: 3 }));
    const wide = took(m.encode_shape(m.widen(circle.value), circle.table));
    check(same(wide, { kind: "circle", r: 4 }), dump(wide));

    const fresh = m.muro_repr_table_new();
    const again = decoded(m.decode_entry({ id: 3, enabled: false }, fresh));
    check(again.table === fresh, "no intern keeps the table");
    """)
  end

  @tag skip: @node_skip
  test "decode errors name the path and the value, and malformed input does not throw" do
    dir = tmp()
    emit_example!(dir, "repr")

    node!(dir, """
    import * as m from "./repr.mjs";
    #{@harness}
    const yes = m.muro_repr_atom("yes");
    let r = reason(m.decode_bool(1), [], "not_boolean");
    check(r.value === 1, dump(r));
    r = reason(m.decode_bool(null), [], "not_boolean");
    check(r.value === null, dump(r));
    r = reason(m.decode_entry({ id: 3, enabled: 1 }), ["enabled"], "not_boolean");
    check(r.value === 1, dump(r));
    r = reason(m.decode_entry({ id: 1.5 }), ["id"], "not_integer");
    check(r.value === 1.5, dump(r));
    r = reason(m.decode_entry({ id: "1" }), ["id"], "not_integer");
    check(r.value === "1", dump(r));
    r = reason(m.decode_entry({ id: null }), ["id"], "not_integer");
    check(r.value === null, dump(r));
    r = reason(m.decode_entry({ id: -1 }), ["id"], "negative_integer");
    check(r.value === -1, dump(r));
    r = reason(m.decode_entry({ id: 1000001 }), ["id"], "nat_too_large");
    check(r.value === 1000001, "keeps the host number");
    r = reason(m.decode_entry({ id: 1000001n }), ["id"], "nat_too_large");
    check(r.value === 1000001n, "keeps the host bigint");
    r = reason(m.decode_entry(yes), [], "not_map");
    check(r.value.atom === "yes", dump(r));
    r = reason(m.decode_entry({ enabled: true }), [], "missing_key");
    check(r.key === "id", dump(r));
    r = reason(m.decode_entry({ id: 1, enabled: true, extra: 1 }), [], "unexpected_key");
    check(r.key === "extra", dump(r));
    r = reason(m.decode_entry({ id: 1, enabled: null }), ["enabled"], "nil_not_allowed");
    check(r.value === null, dump(r));
    r = reason(m.decode_shape({ kind: "triangle" }), [], "no_variant");
    check(same(r.names, ["circle", "square", "empty"]), dump(r.names));
    r = reason(m.decode_shape({ kind: "circle", r: 1.5 }), ["r"], "not_integer");
    check(r.value === 1.5, dump(r));
    r = reason(m.decode_shape({ kind: "circle" }), [], "missing_key");
    check(r.key === "r", dump(r));
    const empty = decoded(m.decode_shape(null));
    check(same(empty.value, T("empty")), dump(empty.value));

    const odds = [true, false, null, undefined, 0, 1, -1, 1.5, 1000001, "", "x", 1n, -1n, [], [1, 2], {}, { a: 1 }, function () {}, Symbol("s"), new Map([["id", 1]]), Object.create(null), yes];
    for (const term of odds) {
      for (const fun of ["decode_bool", "decode_entry", "decode_shape", "decode_outcome"]) {
        let result;
        try { result = m[fun](term); }
        catch (e) { throw new Error(fun + " threw on " + dump(term) + ": " + e.message); }
        if (Object.hasOwn(result, "ok")) {
          check(result.ok && Object.hasOwn(result.ok, "value") && Object.hasOwn(result.ok, "table"), dump(result));
        } else {
          failed(result);
        }
      }
      for (const fun of ["encode_bool", "encode_entry", "encode_shape", "encode_outcome"]) {
        let result;
        try { result = m[fun](term, m.muro_repr_table_new()); }
        catch (e) { throw new Error(fun + " threw on " + dump(term) + ": " + e.message); }
        check(Object.hasOwn(result, "ok") || result.error, dump(result));
      }
    }
    const bit = decoded(m.decode_bool(true)).value;
    r = reason(m.encode_bool(bit), [], "bad_table");
    check(r.message === "encode_bool table must be %{by_name: %{}, by_index: %{}}", r.message);
    r = reason(m.decode_bool(true, null), [], "bad_table");
    check(r.message === "decode_bool table must be %{by_name: %{}, by_index: %{}}", r.message);
    """)
  end

  @tag skip: @node_skip
  test "round trip over the vocabulary, including open, optional, and nullable" do
    dir = tmp()
    emit_src!(dir, "vocab", vocab_src())

    node!(dir, """
    import * as m from "./vocab.mjs";
    #{@harness}
    const yes = m.muro_repr_atom("yes");
    const ok = m.muro_repr_atom("ok");
    const empty = m.muro_repr_table_new();
    check(Object.getPrototypeOf(empty.by_name) === null, "by_name");
    check(Object.getPrototypeOf(empty.by_index) === null, "by_index");
    check(names(empty).join() === "", "empty names");

    const known = m.muro_repr_table_new(["b", "a"]);
    check(known.by_name.b === 0 && known.by_name.a === 1, dump(known.by_name));
    check(known.by_index["0"] === "b" && known.by_index["1"] === "a", dump(known.by_index));
    check(same(names(known), ["b", "a"]), dump(names(known)));

    function throws(fn, message) {
      try { fn(); throw new Error("did not throw, want " + message); }
      catch (e) {
        if (e.message !== message) throw new Error(dump(e.message) + " want " + dump(message));
      }
    }
    throws(() => m.muro_repr_table_new(yes), 'muro_repr_table_new expects a list of binaries, got: {"atom":"yes"}');
    throws(() => m.muro_repr_table_new(["a", "a"]), 'muro_repr_table_new duplicate name "a"');
    throws(() => m.muro_repr_table_new([1]), "muro_repr_table_new expects a binary, got: 1");
    throws(() => m.muro_repr_table_names({}), "muro_repr_table_names table must be %{by_name: %{}, by_index: %{}}");

    for (const bad of [{}, { by_name: {} }, { by_name: [], by_index: {} }, { by_name: {}, by_index: {}, extra: 1 }, null, [], new Map()]) {
      let r = reason(m.decode_bool(true, bad), [], "bad_table");
      check(r.message === "decode_bool table must be %{by_name: %{}, by_index: %{}}", r.message);
      r = reason(m.encode_nat(0n, bad), [], "bad_table");
      check(r.message === "encode_nat table must be %{by_name: %{}, by_index: %{}}", r.message);
    }

    const bit = decoded(m.decode_bool(true));
    check(bit.table !== undefined && names(bit.table).length === 0, "bool table");
    check(same(bit.value, T("true")), dump(bit.value));
    check(took(m.encode_bool(bit.value, empty)) === true, "encode true");
    const off = decoded(m.decode_bool(false, empty));
    check(off.table === empty, "bool reuses table");
    check(took(m.encode_bool(off.value, empty)) === false, "encode false");

    for (const n of [0, 1, 1000, 1000000]) {
      const d = decoded(m.decode_nat(n, known));
      check(d.table === known, "nat reuses table " + n);
      check(d.value === BigInt(n), dump(d.value));
      check(took(m.encode_nat(d.value, known)) === n, "encode " + n);
      const fromBig = decoded(m.decode_nat(BigInt(n)));
      check(fromBig.value === BigInt(n), "bigint host");
    }
    reason(m.decode_nat(1000001), [], "nat_too_large");
    reason(m.decode_nat(-1), [], "negative_integer");
    reason(m.decode_nat(-1n), [], "negative_integer");
    reason(m.decode_nat(1.5), [], "not_integer");
    reason(m.decode_nat("1"), [], "not_integer");
    reason(m.decode_nat(null), [], "not_integer");
    reason(m.encode_nat(-1n, empty), [], "bad_value");

    reason(m.decode_bag(yes), [], "not_list");
    reason(m.decode_bag([1, "a"]), [1], "not_integer");
    reason(m.decode_pair(yes), [], "not_tuple");
    reason(m.decode_pair([3]), [], "wrong_tuple_size");
    reason(m.decode_pair([0, 1]), [1], "not_boolean");
    const flag = reason(m.decode_flag(1), [], "expected");
    check(flag.literal.atom === "yes" && flag.value === 1, dump(flag));
    const marked = reason(m.decode_marked([m.muro_repr_atom("no"), 1]), [0], "expected");
    check(marked.literal.atom === "ok" && marked.value.atom === "no", dump(marked));
    reason(m.decode_row(1), [], "not_map");
    reason(m.decode_row({}), [], "missing_key");
    const extra = reason(m.decode_row({ id: 1, note: null, b: 1, a: 2 }), [], "unexpected_key");
    check(extra.key === "a", dump(extra));
    reason(m.decode_row({ id: 1, flag: null, note: null }), ["flag"], "nil_not_allowed");
    reason(m.decode_nested({ in: {} }), ["in"], "missing_key");
    reason(m.decode_box({ xs: [0, "a"] }), ["xs", 1], "not_integer");
    reason(m.decode_tree([1.5, null, null]), [0], "not_integer");
    const treeErr = reason(m.decode_tree([1, null]), [], "no_variant");
    check(same(treeErr.names, ["leaf", "node"]), dump(treeErr.names));

    check(same(decoded(m.decode_tree(null)).value, T("leaf")), "leaf");
    check(took(m.encode_tree(T("leaf"), empty)) === null, "encode leaf");
    check(same(decoded(m.decode_tags(yes)).value, T("yes")), "yes");
    check(same(took(m.encode_tags(T("yes"), empty)), yes), "encode yes");
    check(same(decoded(m.decode_tags("no")).value, T("no")), "no");
    check(took(m.encode_tags(T("no"), empty)) === "no", "encode no");

    const opened = decoded(m.decode_open({ id: 4, z: 9 }));
    check(same(opened.value, T("open", 4n)), dump(opened.value));
    check(same(took(m.encode_open(opened.value, empty)), { id: 4 }), "encode open");

    const softMissing = decoded(m.decode_soft({}));
    const softNil = decoded(m.decode_soft({ flag: null }));
    check(same(softMissing.value, softNil.value), "nil normalises to missing");
    check(same(softMissing.value, T("soft", T("nothing"))), dump(softMissing.value));
    check(same(took(m.encode_soft(softMissing.value, empty)), {}), "encode missing soft");
    const softOn = decoded(m.decode_soft({ flag: true }));
    check(same(softOn.value, T("soft", T("just", T("true")))), dump(softOn.value));
    check(same(took(m.encode_soft(softOn.value, empty)), { flag: true }), "encode soft");

    const row = decoded(m.decode_row({ id: 2, note: null }));
    check(same(row.value, T("row", 2n, T("nothing"), T("nothing"))), dump(row.value));
    check(same(took(m.encode_row(row.value, empty)), { id: 2, note: null }), "nullable nil stays a key");
    const pair = decoded(m.decode_pair([3, true]));
    check(same(pair.value, T("pair", 3n, T("true"))), dump(pair.value));
    check(same(took(m.encode_pair(pair.value, empty)), [3, true]), "encode pair");
    const noted = decoded(m.decode_row({ id: 2, flag: false, note: 5 }));
    check(same(noted.value, T("row", 2n, T("just", T("false")), T("just", 5n))), dump(noted.value));
    const notedWire = took(m.encode_row(noted.value, empty));
    check(same(notedWire, { id: 2, flag: false, note: 5 }), dump(notedWire));

    const host = [];
    for (let i = 0; i < 100000; i++) host.push(0);
    const bag = decoded(m.decode_bag(host));
    const back = took(m.encode_bag(bag.value, bag.table));
    check(back.length === 100000 && back[0] === 0 && back[99999] === 0, "100000 list");

    let seed = 1;
    function rnd(n) { seed = (1664525 * seed + 1013904223) >>> 0; return seed % n; }
    function tree(d) {
      if (d === 0 || rnd(3) === 0) return null;
      return [rnd(5), tree(d - 1), tree(d - 1)];
    }
    for (let i = 0; i < 40; i++) {
      const n = rnd(21);
      const nat = decoded(m.decode_nat(n));
      check(took(m.encode_nat(nat.value, nat.table)) === n, "nat loop");
      const hostTree = tree(3);
      const got = decoded(m.decode_tree(hostTree));
      check(same(took(m.encode_tree(got.value, got.table)), hostTree), "tree " + dump(hostTree));
      const shape = rnd(3) === 0 ? null : rnd(2) === 0 ? { kind: "circle", r: rnd(6) } : { kind: "square", side: rnd(6) };
      const gs = decoded(m.decode_shape(shape));
      check(same(took(m.encode_shape(gs.value, gs.table)), shape), "shape " + dump(shape));
      const id = rnd(6);
      check(same(took(m.encode_open(decoded(m.decode_open({ id })).value, empty)), { id }), "open loop");
    }
    """)
  end

  @tag skip: @node_skip
  test "an open map refuses a key that names a declared key in the other form" do
    dir = tmp()
    {source, _} = emit_src!(dir, "ambig", ambig_src())
    assert source =~ "function muro_repr_ambiguous("
    assert source =~ "function muro_repr_no_extra("
    assert source =~ "muro_repr_ambiguous(value, path, [\"read\", \"write\", \"admin\"])"
    assert source =~ "muro_repr_ambiguous(value, path, ["
    refute source =~ "muro_repr_else(step.error && step.error.reason.k === \"ambiguous_key\""

    node!(dir, """
    import * as m from "./ambig.mjs";
    #{@harness}
    const read = m.muro_repr_atom("read");
    const write = m.muro_repr_atom("write");
    const admin = m.muro_repr_atom("admin");
    const source = m.muro_repr_atom("source");
    const preset = m.muro_repr_atom("preset");
    const kind = m.muro_repr_atom("kind");
    const yes = m.muro_repr_atom("yes");
    const parent = m.muro_repr_atom("parent");
    function M(pairs) { return new Map(pairs); }

    let r = reason(m.decode_grant(M([["relation", "x"], [read, false]])), [], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    let g = decoded(m.decode_grant(M([["relation", "x"], [source, preset]])));
    check(same(g.value, T("grant", T("nothing"))), dump(g.value));
    check(same(took(m.encode_grant(g.value, g.table)), {}), "encode ignored");
    g = decoded(m.decode_grant({ relation: "x", token_id: 7 }));
    check(same(g.value, T("grant", T("nothing"))), "unknown string");
    r = reason(m.decode_grant(M([["relation", "x"], ["read", false], [read, true]])), [], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    r = reason(m.decode_grant(M([["read", 1], [read, false]])), [], "ambiguous_key");
    check(r.key.atom === "read", "bad field still ambiguous");
    g = decoded(m.decode_grant(M([["read", false], ["token_id", 7], [source, preset], [1, 2]])));
    check(same(g.value, T("grant", T("just", T("false")))), dump(g.value));
    check(same(took(m.encode_grant(g.value, g.table)), { read: false }), dump(took(m.encode_grant(g.value, g.table))));

    r = reason(m.decode_atom_grant(M([["relation", "x"], ["read", false]])), [], "ambiguous_key");
    check(r.key === "read", dump(r));
    r = reason(m.decode_atom_grant(M([[read, false], ["read", true], ["relation", "x"]])), [], "ambiguous_key");
    check(r.key === "read", dump(r));
    g = decoded(m.decode_atom_grant(M([[read, false], ["token_id", 7], [source, preset]])));
    check(same(g.value, T("atom_grant", T("just", T("false")))), dump(g.value));
    const atomWire = took(m.encode_atom_grant(g.value, g.table));
    check(atomWire instanceof Map && atomWire.size === 1, "atom key stays a Map " + dump(atomWire));
    check(mapGet(atomWire, read).value === false, dump(atomWire));

    const both = decoded(m.decode_both(M([["read", true], [read, false], ["token_id", 7]])));
    check(same(both.value, T("both", T("true"), T("false"))), dump(both.value));
    const bothWire = took(m.encode_both(both.value, both.table));
    check(bothWire instanceof Map && bothWire.get("read") === true && mapGet(bothWire, read).value === false, dump(bothWire));

    g = decoded(m.decode_tag(M([["kind", "circle"], ["ok", true], ["token_id", 7], [source, preset]])));
    check(same(g.value, T("tag", T("true"))), dump(g.value));
    r = reason(m.decode_tag(M([["kind", "circle"], ["ok", true], [kind, "circle"]])), [], "ambiguous_key");
    check(r.key.atom === "kind", dump(r));
    r = reason(m.decode_tag(M([[kind, "circle"]])), [], "ambiguous_key");
    check(r.key.atom === "kind", dump(r));
    r = reason(m.decode_tag({ kind: "square", ok: true }), ["kind"], "expected");
    check(r.literal === "circle" && r.value === "square", dump(r));

    g = decoded(m.decode_atom_tag(M([[kind, yes], [m.muro_repr_atom("ok"), true], ["token_id", 7]])));
    check(same(g.value, T("atom_tag", T("true"))), dump(g.value));
    r = reason(m.decode_atom_tag(M([[kind, yes], [m.muro_repr_atom("ok"), true], ["kind", "x"]])), [], "ambiguous_key");
    check(r.key === "kind", dump(r));
    r = reason(m.decode_atom_tag(M([["kind", yes]])), [], "ambiguous_key");
    check(r.key === "kind", dump(r));

    r = reason(m.decode_hold([M([[read, false]])]), [0], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    g = decoded(m.decode_hold([1]));
    check(same(g.value, T("hold", T("node_none"))), dump(g.value));
    r = reason(m.decode_hold([{ read: 1 }]), [0, "read"], "not_boolean");
    check(r.value === 1, dump(r));

    const strings = [];
    for (let i = 0; i <= 40; i++) strings.push(["p" + i, 0]);
    const atoms = "abcdefghijklmnopqrstuvwxyz".split("").map((ch) => [m.muro_repr_atom("a" + ch), 0]);
    function padded(collisions, order) {
      const pairs = order === "strings" ? strings.concat(atoms, collisions)
        : order === "first" ? collisions.concat(strings, atoms)
        : order === "rev" ? atoms.slice().reverse().concat(strings.slice().reverse(), collisions.slice().reverse())
        : strings.concat(collisions, atoms);
      return M(pairs);
    }
    const collisions = [[admin, false], [write, false], [read, false]];
    for (const order of ["strings", "first", "rev", "middle"]) {
      r = reason(m.decode_many(padded(collisions, order)), [], "ambiguous_key");
      check(r.key.atom === "read", order + " " + dump(r));
    }
    r = reason(m.decode_many(padded([[admin, true], [write, false]], "strings")), [], "ambiguous_key");
    check(r.key.atom === "write", dump(r));
    r = reason(m.decode_many(padded([[admin, true], [write, false]], "rev")), [], "ambiguous_key");
    check(r.key.atom === "write", dump(r));
    r = reason(m.decode_atom_many(padded([["read", false], ["write", true]], "first")), [], "ambiguous_key");
    check(r.key === "write", dump(r));
    r = reason(m.decode_atom_many(padded([["read", false]], "middle")), [], "ambiguous_key");
    check(r.key === "read", dump(r));
    g = decoded(m.decode_many({ write: false }));
    check(same(g.value, T("many", T("nothing"), T("just", T("false")), T("nothing"))), dump(g.value));

    const inner = padded([[read, false]], "middle");
    r = reason(m.decode_parent(M([["child", inner], ["token_id", 7]])), ["child"], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    r = reason(m.decode_grand({ parent: { child: M([["relation", "x"], [read, false]]) } }), ["parent", "child"], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    r = reason(m.decode_grand(M([[parent, 1], ["parent", { child: M([[read, false]]) }]])), [], "ambiguous_key");
    check(r.key.atom === "parent", dump(r));
    r = reason(m.decode_kids([{ read: false }, M([[read, true], ["token_id", 7]])]), [1], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    r = reason(m.decode_kids([M([[read, false]]), { read: true }]), [0], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    g = decoded(m.decode_kids([M([["read", false], [source, preset]])]));
    check(same(g.value, T("kids", T("cons", T("child", T("just", T("false"))), T("nil")))), dump(g.value));

    r = reason(m.decode_closed(M([["read", false], [read, true], ["relation", "x"]])), [], "unexpected_key");
    check(r.key.atom === "read", dump(r));
    r = reason(m.decode_closed(M([["read", 1], [read, false]])), ["read"], "not_boolean");
    check(r.value === 1, dump(r));
    r = reason(m.decode_closed({ read: true, relation: "x" }), [], "unexpected_key");
    check(r.key === "relation", dump(r));
    g = decoded(m.decode_closed({ read: true }));
    check(same(took(m.encode_closed(g.value, g.table)), { read: true }), "closed encode");
    r = reason(m.decode_bag(M([[0, true], [read, false]])), [{ k: "key", key: { atom: "read" } }], "not_integer");
    check(r.value.atom === "read", dump(r));
    r = reason(m.decode_bag(M([[0, true], ["read", false]])), [{ k: "key", key: "read" }], "not_integer");
    check(r.value === "read", dump(r));
    g = decoded(m.decode_bag(M([[0, true]])));
    check(same(g.value, T("bag", T("cons", [0n, T("true")], T("nil")))), dump(g.value));
    const bagWire = took(m.encode_bag(g.value, g.table));
    check(bagWire instanceof Map && bagWire.get(0) === true && bagWire.size === 1, dump(bagWire));
    """)
  end

  test "only the maps that need them emit the extra-key helpers" do
    dir = tmp()
    {open, _} = emit_src!(dir, "open_only", open_only_src())
    assert open =~ "function muro_repr_ambiguous("
    refute open =~ "muro_repr_no_extra"
    {closed, _} = emit_src!(dir, "closed_only", closed_only_src())
    assert closed =~ "function muro_repr_no_extra("
    refute closed =~ "muro_repr_ambiguous"
    refute closed =~ "ambiguous_key"
    {bools, types} = emit_src!(dir, "bool_only", bool_only_src())
    assert bools =~ "export function muro_repr_table_new("
    assert bools =~ "export function muro_repr_table_names("
    refute bools =~ "muro_repr_nat_max"
    refute bools =~ "muro_repr_decode_nat"
    refute bools =~ "muro_repr_else"
    refute bools =~ "muro_repr_map_of"
    refute bools =~ "muro_repr_decode_interned"
    refute bools =~ "muro_repr_borrow_begin"
    refute bools =~ "muro_repr_string_ok"
    refute bools =~ "muro_repr_bin_from"
    refute bools =~ "muro_repr_atom("
    refute types =~ "muro_repr_atom"
  end

  @tag skip: @node_skip
  test "interned names, else, map_of, and the nat guard" do
    dir = tmp()
    emit_src!(dir, "wide", wide_src())
    emit_src!(dir, "named", named_src())
    emit_src!(dir, "kept", named_src() <> box_src())
    {limited, _} = emit_src!(dir, "limit", limit_src())
    assert limited =~ "const muro_repr_nat_max = 1_000_000;"

    File.write!(
      Path.join(dir, "limit.mjs"),
      String.replace(
        limited,
        "const muro_repr_nat_max = 1_000_000;",
        "const muro_repr_nat_max = 2;",
        global: false
      )
    )

    node!(dir, """
    import * as wide from "./wide.mjs";
    import * as named from "./named.mjs";
    import * as kept from "./kept.mjs";
    import * as limit from "./limit.mjs";
    const m = wide;
    #{@harness}
    const empty = m.muro_repr_table_new();
    const yes = m.muro_repr_atom("yes");
    let g = decoded(m.decode_key("*"));
    check(same(g.value, T("wild")) && names(g.table).length === 0, dump(g.value));
    const presetAuth = m.muro_repr_table_new(["auth"]);
    g = decoded(m.decode_key("*", presetAuth));
    check(g.table === presetAuth && same(g.value, T("wild")), "wild keeps preset");
    g = decoded(m.decode_key("auth"));
    check(same(g.value, T("named", 0n)), dump(g.value));
    check(same(names(g.table), ["auth"]), dump(names(g.table)));
    check(took(m.encode_key(g.value, g.table)) === "auth", "encode named");
    check(took(m.encode_key(T("wild"), empty)) === "*", "encode wild");
    const again = decoded(m.decode_key("*", g.table));
    check(again.table === g.table, "existing table reused");
    const variant = reason(m.decode_key(1), [], "no_variant");
    check(same(variant.names, ["named", "wild"]), dump(variant.names));
    reason(m.decode_wrap(null), [], "not_string");
    reason(m.decode_wrap(1), [], "not_string");
    g = decoded(m.decode_wrap(""));
    check(same(names(g.table), [""]), "empty name");
    check(took(m.encode_wrap(g.value, g.table)) === "", "encode empty");
    g = decoded(m.decode_wrap("__proto__"));
    check(same(names(g.table), ["__proto__"]), dump(names(g.table)));
    check(took(m.encode_wrap(g.value, g.table)) === "__proto__", "encode proto");
    const blank = m.muro_repr_table_new();
    let r = reason(m.encode_wrap(T("wrap", 1n), blank), [], "no_name");
    check(r.index === 1 && r.message === "encode_wrap: no name for index 1", dump(r));
    const reserved = m.muro_repr_table_new(["*"]);
    r = reason(m.encode_key(T("named", 0n), reserved), [], "reserved_name");
    check(r.name === "*" && r.message === 'encode_key: name "*" is reserved by a sibling constructor', dump(r));

    const labels = [];
    for (let i = 0; i <= 20; i++) labels.push("n" + i);
    g = decoded(m.decode_names(labels));
    check(same(names(g.table), labels), "21 names");
    check(took(m.encode_names(g.value, g.table)).join() === labels.join(), "encode names");
    g = decoded(m.decode_codes(labels));
    check(same(g.value.fields[0].fields[0], T("z")), "0 is z");
    check(same(g.value.fields[0].fields[1].fields[0], T("d1", T("z"))), "1 is d1 z");
    function nth(list, i) {
      let cur = list;
      for (let k = 0; k < i; k++) cur = cur.fields[1];
      return cur.fields[0];
    }
    check(same(nth(g.value.fields[0], 2), T("d2", T("z"))), dump(nth(g.value.fields[0], 2)));
    check(same(nth(g.value.fields[0], 4), T("d2", T("d1", T("z")))), dump(nth(g.value.fields[0], 4)));
    check(same(took(m.encode_codes(g.value, g.table)), labels), "encode codes");
    const preset = m.muro_repr_table_new(["a", "b", "c", "d", "e"]);
    g = decoded(m.decode_token("e", preset));
    check(g.table === preset, "preset identity");
    check(same(g.value, T("token", T("d2", T("d1", T("z"))))), dump(g.value));
    check(took(m.encode_token(g.value, preset)) === "e", "encode token");

    const start = m.muro_repr_table_new();
    g = decoded(m.decode_names(["b", "a", "b"], start));
    check(g.table !== start && names(start).length === 0, "caller table is not mutated");
    check(same(names(g.table), ["b", "a"]), dump(names(g.table)));
    const seeded = m.muro_repr_table_new(["a"]);
    g = decoded(m.decode_names(["b", "a"], seeded));
    check(same(names(g.table), ["a", "b"]), dump(names(g.table)));
    g = decoded(m.decode_twin(["b", "a"]));
    check(same(g.value, T("twin", 0n, 1n)), dump(g.value));
    check(same(names(g.table), ["b", "a"]), dump(names(g.table)));
    check(same(took(m.encode_twin(g.value, g.table)), ["b", "a"]), "encode twin");
    const rec1 = decoded(m.decode_rec({ a: "second", z: "first" }));
    const rec2 = decoded(m.decode_rec({ z: "first", a: "second" }));
    check(same(rec1.value, T("rec", 0n, 1n)) && same(rec1.value, rec2.value), dump(rec1.value));
    check(same(names(rec1.table), ["first", "second"]) && same(names(rec1.table), names(rec2.table)), dump(names(rec1.table)));
    g = decoded(m.decode_link({ b: "a" }));
    check(same(names(g.table), ["b", "a"]), dump(names(g.table)));

    const lim = decoded(limit.decode_names(["a", "b", "c"]));
    check(same(names(lim.table), ["a", "b", "c"]), dump(names(lim.table)));
    r = reason(limit.decode_names(["a", "b", "c", "d"]), [3], "too_many_names");
    check(r.max === 2, dump(r));

    reason(m.decode_bag(yes), [], "not_map");
    reason(m.decode_bag(null), [], "not_map");
    g = decoded(m.decode_bag(new Map()));
    check(same(g.value, T("bag", T("nil"))), dump(g.value));
    check(same(took(m.encode_bag(g.value, empty)), {}), "empty map is an object");
    r = reason(m.decode_bag(new Map([[1.5, true]])), [{ k: "key", key: 1.5 }], "not_integer");
    check(r.value === 1.5, dump(r));
    r = reason(m.decode_bag(new Map([[1, "x"]])), [1], "not_boolean");
    check(r.value === "x", dump(r));
    g = decoded(m.decode_rows(new Map([[0, true]])));
    check(same(g.value, T("rows", T("cons", T("item", 0n, T("true")), T("nil")))), dump(g.value));
    const rowsWire = took(m.encode_rows(g.value, empty));
    check(rowsWire instanceof Map && rowsWire.get(0) === true, dump(rowsWire));
    g = decoded(m.decode_bag(new Map([[1, true], [0, false]])));
    check(same(g.value, T("bag", T("cons", [0n, T("false")], T("cons", [1n, T("true")], T("nil"))))), dump(g.value));

    const keys = [];
    for (let i = 0; i <= 40; i++) keys.push(i);
    const hostA = new Map(keys.map((k) => [k, k % 2 === 0]));
    const hostB = new Map(keys.slice().reverse().map((k) => [k, k % 2 === 0]));
    const sortedA = decoded(m.decode_bag(hostA));
    const sortedB = decoded(m.decode_bag(hostB));
    check(same(sortedA.value, sortedB.value), "integer key order");
    const natLabels = [];
    for (let i = 1; i <= 40; i++) natLabels.push("k" + i);
    const natA = {};
    const natB = {};
    for (const k of natLabels) natA[k] = true;
    for (const k of natLabels.slice().reverse()) natB[k] = true;
    const na = decoded(m.decode_nat_map(natA));
    const nb = decoded(m.decode_nat_map(natB));
    check(same(na.value, nb.value), "string key order");
    check(same(names(na.table), natLabels.slice().sort()), dump(names(na.table)));
    check(same(took(m.encode_nat_map(na.value, na.table)), natA), "encode nat map");

    g = decoded(m.decode_collide(new Map([[1, false], [1.5, true]])));
    check(same(g.value, T("collide", T("cons", [1n, T("false")], T("cons", [0n, T("true")], T("nil"))))), dump(g.value));
    r = reason(m.decode_collide(new Map([[0, true], ["x", false]])), [], "keys_collide");
    check(r.a === 0 && r.b === "x", dump(r));
    r = reason(m.decode_collide(new Map([[1, false], [1n, true]])), [], "keys_collide");
    check(r.a === 1 && r.b === 1n, dump(r));
    const dup = T("bag", T("cons", [0n, T("true")], T("cons", [0n, T("false")], T("nil"))));
    r = reason(m.encode_bag(dup, empty), [], "duplicate_key");
    check(r.message === "encode_bag: duplicate map key 0", dump(r));
    const unsorted = T("bag", T("cons", [2n, T("true")], T("cons", [0n, T("false")], T("nil"))));
    const encoded = took(m.encode_bag(unsorted, empty));
    check(encoded instanceof Map && encoded.get(2) === true && encoded.get(0) === false, dump(encoded));
    const ordered = decoded(m.decode_bag(encoded));
    check(!same(ordered.value, unsorted), "encode sorts");
    check(same(decoded(m.decode_bag(took(m.encode_bag(ordered.value, empty)), empty)).value, ordered.value), "ordered round trip");

    g = decoded(m.decode_fall([true]));
    check(same(g.value, T("fall", T("true"))), "fall true");
    g = decoded(m.decode_fall([1]));
    check(same(g.value, T("fall", T("false"))), "fall 1");
    g = decoded(m.decode_fall([null]));
    check(same(g.value, T("fall", T("false"))), "fall null");
    g = decoded(m.decode_fall(["yes"]));
    check(same(g.value, T("fall", T("false"))), "fall string");
    g = decoded(m.decode_fall([{}]));
    check(same(g.value, T("fall", T("false"))), "fall map");
    check(same(took(m.encode_fall(T("fall", T("false")), empty)), [false]), "encode fall");
    g = decoded(m.decode_count([1]));
    check(same(g.value, T("count", 1n)), dump(g.value));
    g = decoded(m.decode_count([-1]));
    check(same(g.value, T("count", 0n)), "count fallback");
    r = reason(m.decode_count([1000001]), [0], "nat_too_large");
    check(r.value === 1000001, dump(r));
    check(same(took(m.encode_count(T("count", 0n), empty)), [0]), "encode count");

    const nm = named;
    g = decoded(nm.decode_hold([1000001]));
    check(same(g.value, T("hold", T("zero"))), dump(g.value));
    g = decoded(nm.decode_hold([-1]));
    check(same(g.value, T("hold", T("zero"))), "named negative");
    g = decoded(nm.decode_hold([2]));
    check(same(g.value, T("hold", T("count", 2n))), dump(g.value));
    check(same(took(nm.encode_hold(g.value, empty)), [2]), "encode named");
    r = reason(kept.decode_hold([1000001]), [0], "nat_too_large");
    check(r.value === 1000001, "numeral elsewhere keeps the guard");
    r = reason(kept.decode_box([1000001]), [0], "nat_too_large");
    check(r.value === 1000001, dump(r));
    g = decoded(kept.decode_box([-1]));
    check(same(g.value, T("box", 0n)), dump(g.value));
    g = decoded(kept.decode_hold([2]));
    check(same(g.value, T("hold", T("count", 2n))), "kept two");

    reason(m.decode_need({}), [], "missing_key");
    g = decoded(m.decode_need({ b: 1 }));
    check(same(g.value, T("need", T("false"))), "need 1");
    g = decoded(m.decode_need({ b: null }));
    check(same(g.value, T("need", T("false"))), "need null");
    g = decoded(m.decode_need({ b: "yes" }));
    check(same(g.value, T("need", T("false"))), "need string");
    g = decoded(m.decode_need({ b: true }));
    check(same(g.value, T("need", T("true"))), "need true");
    g = decoded(m.decode_row({}));
    check(same(g.value, T("row", T("nothing"))), "row missing");
    g = decoded(m.decode_row({ b: true }));
    check(same(g.value, T("row", T("just", T("true")))), "row true");
    g = decoded(m.decode_row({ b: null }));
    check(same(g.value, T("row", T("just", T("false")))), "row null");
    g = decoded(m.decode_row({ b: 1 }));
    check(same(g.value, T("row", T("just", T("false")))), "row 1");
    check(same(took(m.encode_row(T("row", T("just", T("false"))), empty)), { b: false }), "encode row just");
    check(same(took(m.encode_row(T("row", T("nothing")), empty)), {}), "encode row nothing");
    g = decoded(m.decode_plain({}));
    check(same(g.value, T("plain", T("nothing"))), "plain missing");
    reason(m.decode_plain({ b: null }), ["b"], "nil_not_allowed");
    reason(m.decode_plain({ b: 1 }), ["b"], "not_boolean");
    g = decoded(m.decode_soft(null));
    check(same(g.value, T("soft", T("nothing"))), "soft null");
    g = decoded(m.decode_soft(true));
    check(same(g.value, T("soft", T("just", T("true")))), "soft true");
    g = decoded(m.decode_soft(1));
    check(same(g.value, T("soft", T("just", T("false")))), "soft 1");
    g = decoded(m.decode_soft("yes"));
    check(same(g.value, T("soft", T("just", T("false")))), "soft string");
    check(took(m.encode_soft(T("soft", T("just", T("false"))), empty)) === false, "encode soft false");
    check(took(m.encode_soft(T("soft", T("nothing")), empty)) === null, "encode soft nothing");
    g = decoded(m.decode_hold([null]));
    check(same(g.value, T("hold", T("no"))), "hold nil");
    g = decoded(m.decode_hold([1]));
    check(same(g.value, T("hold", T("no"))), "hold 1");
    g = decoded(m.decode_hold([{}]));
    check(same(g.value, T("hold", T("no"))), "hold map");
    g = decoded(m.decode_hold([{ n: 1, z: 2 }]));
    check(same(g.value, T("hold", T("no"))), "hold extra");
    r = reason(m.decode_hold([{ n: "x" }]), [0, "n"], "not_integer");
    check(r.value === "x", dump(r));
    r = reason(m.decode_hold([{ n: 1000001 }]), [0, "n"], "nat_too_large");
    check(r.value === 1000001, dump(r));
    g = decoded(m.decode_hold([{ n: 2 }]));
    check(same(g.value, T("hold", T("yes", 2n))), dump(g.value));
    check(same(took(m.encode_hold(T("hold", T("no")), empty)), [null]), "encode hold no");
    check(same(took(m.encode_hold(g.value, g.table)), [{ n: 2 }]), dump(took(m.encode_hold(g.value, g.table))));

    const five = [];
    for (let i = 0; i < 500; i++) five.push("n" + i);
    g = decoded(m.decode_names(five));
    check(same(names(g.table), five), "500 names");
    check(same(took(m.encode_names(g.value, g.table)), five), "encode 500");
    const bits = {};
    const bitKeys = [];
    for (let i = 0; i < 2048; i++) {
      const k = "k" + i;
      bits[k] = true;
      bitKeys.push(k);
    }
    g = decoded(m.decode_dict(bits));
    check(same(took(m.encode_dict(g.value, g.table)), bits), "2048 map");
    check(same(names(g.table), bitKeys.slice().sort()), "2048 names sorted");
    const ints = new Map();
    for (let i = 0; i < 2000; i++) ints.set(i, i % 2 === 0);
    g = decoded(m.decode_bag(ints));
    const intsBack = took(m.encode_bag(g.value, g.table));
    check(intsBack instanceof Map && intsBack.size === 2000 && intsBack.get(0) === true && intsBack.get(1) === false, "2000 integer keys");
    """)
  end

  @tag skip: @node_skip
  test "name tables, string order, and plain maps match the Elixir codec" do
    dir = tmp()
    path = write!(dir, "probe.muro", probe_src())
    {source, _} = emit_path!(dir, "probe")
    assert source =~ "function muro_repr_string_ok("
    assert source =~ "value.isWellFormed()"
    assert source =~ "function muro_repr_str_cmp("
    assert source =~ "new WeakMap()"
    assert source =~ "muro_repr_borrow_begin()"
    refute source =~ "Object.keys(by_name).length"

    mod = Muro.JSReprReviewProbe
    {:ok, ex} = Muro.emit_file(path, mod)
    [{^mod, _bin}] = Code.compile_string(ex)

    smile = "\u{1F600}"
    tilde = "\u{FF5E}"
    assert tilde < smile

    assert {:ok, _value, table} = apply(mod, :decode_nat_map, [%{smile => true, tilde => true}])

    assert table_names(table) == [tilde, smile]
    assert table.by_name[tilde] == 0
    assert table.by_name[smile] == 1

    node!(dir, """
    import * as m from "./probe.mjs";
    #{@harness}
    const smile = "\\u{1F600}";
    const tilde = "\\u{FF5E}";
    check(smile < tilde, "javascript < is utf-16");
    const wire = {};
    wire[smile] = true;
    wire[tilde] = true;
    let g = decoded(m.decode_nat_map(wire));
    check(names(g.table)[0] === tilde && names(g.table)[1] === smile, "code point order " + dump(names(g.table)));
    check(g.table.by_name[tilde] === 0 && g.table.by_name[smile] === 1, dump(g.table.by_name));
    check(same(g.value, T("natmap", T("cons", [0n, T("true")], T("cons", [1n, T("true")], T("nil"))))), dump(g.value));
    const flipped = {};
    flipped[tilde] = true;
    flipped[smile] = true;
    const g2 = decoded(m.decode_nat_map(flipped));
    check(same(names(g2.table), names(g.table)) && same(g2.value, g.value), "insertion order does not matter");

    const preset = m.muro_repr_table_new(["a", "b"]);
    const presetNames = preset.by_name;
    const presetIndex = preset.by_index;
    g = decoded(m.decode_names(["b", "c", "d"], preset));
    check(g.table !== preset, "result table is a new object");
    check(preset.by_name === presetNames && preset.by_index === presetIndex, "preset maps stay");
    check(same(names(preset), ["a", "b"]), dump(names(preset)));
    check(same(names(g.table), ["a", "b", "c", "d"]), dump(names(g.table)));
    check(Object.keys(g.table).length === 2, "result table shape");
    const more = decoded(m.decode_names(["e"], g.table));
    check(more.table !== g.table, "a returned table is copied again");
    check(same(names(g.table), ["a", "b", "c", "d"]), "returned table stays");
    check(same(names(more.table), ["a", "b", "c", "d", "e"]), dump(names(more.table)));
    const known = decoded(m.decode_names(["a", "b"], preset));
    check(known.table === preset, "known names keep the caller's table");

    const lone = "\\uD800";
    const kept = m.muro_repr_table_new(["ok"]);
    let r = reason(m.decode_wrap(lone, kept), [], "not_string");
    check(r.value === lone, "lone surrogate value");
    check(same(names(kept), ["ok"]), "lone surrogate does not intern");
    r = reason(m.decode_wrap("a\\uD800b", kept), [], "not_string");
    check(r.value === "a\\uD800b", "embedded surrogate");
    check(same(names(kept), ["ok"]), "embedded surrogate does not intern");
    g = decoded(m.decode_wrap(smile, kept));
    check(g.table !== kept && same(names(kept), ["ok"]), "astral name leaves the preset");
    check(same(names(g.table), ["ok", smile]), dump(names(g.table)));

    const empty = m.muro_repr_table_new();
    const encoded = took(m.encode_nat(2000000n, empty));
    check(encoded === 2000000 && typeof encoded === "number", "2000000 encodes as a number");
    const max = BigInt(Number.MAX_SAFE_INTEGER);
    check(typeof took(m.encode_nat(max, empty)) === "number", "max safe integer encodes as a number");
    const over = max + 1n;
    check(took(m.encode_nat(over, empty)) === over, "above the safe integer stays a bigint");
    reason(m.decode_nat(1000001), [], "nat_too_large");

    reason(m.decode_bag(new Date(0)), [], "not_map");
    class Holder { constructor() { this.k = true; } }
    const holder = new Holder();
    r = reason(m.decode_bag(holder), [], "not_map");
    check(r.value === holder, "class instance value");
    r = reason(m.decode_nat_map(new Date(0)), [], "not_map");
    check(r.value instanceof Date, "date is not a string map");
    reason(m.decode_nat_map(holder), [], "not_map");
    g = decoded(m.decode_bag({}));
    check(same(g.value, T("bag", T("nil"))), "empty literal map");
    g = decoded(m.decode_bag(Object.create(null)));
    check(same(g.value, T("bag", T("nil"))), "empty null prototype map");
    g = decoded(m.decode_nat_map({ k: true }));
    check(same(names(g.table), ["k"]), "literal map");
    const bare = Object.create(null);
    bare.k = true;
    g = decoded(m.decode_nat_map(bare));
    check(same(names(g.table), ["k"]), "null prototype map");
    const proto = Object.create(null);
    proto["__proto__"] = true;
    g = decoded(m.decode_nat_map(proto));
    check(same(names(g.table), ["__proto__"]), "proto key on a null prototype");

    r = reason(m.decode_same(new Map([["b", true], ["a", false]])), [], "keys_collide");
    check(r.a === "a" && r.b === "b", dump(r));
    r = reason(m.decode_collide(new Map([[1, false], [1n, true]])), [], "keys_collide");
    check(r.a === 1 && r.b === 1n, dump(r));
    g = decoded(m.decode_dict({ b: true, a: false }));
    check(names(g.table)[0] === "a" && names(g.table)[1] === "b", dump(names(g.table)));
    check(same(took(m.encode_dict(g.value, g.table)), { a: false, b: true }), "binary numeral keys round trip");

    const many = [];
    for (let i = 0; i < 10000; i++) many.push("n" + i + "xxxxxxxx");
    const t0 = Date.now();
    g = decoded(m.decode_names(many));
    const nameMs = Date.now() - t0;
    check(nameMs < 5000, "10000 names took " + nameMs + "ms");
    check(names(g.table).length === 10000, "10000 name count " + names(g.table).length);
    const host = {};
    for (let i = 0; i < 10000; i++) host["k" + i + "xxxxxxxx"] = i % 2 === 0;
    const t1 = Date.now();
    g = decoded(m.decode_nat_map(host));
    const mapMs = Date.now() - t1;
    check(mapMs < 5000, "10000 map keys took " + mapMs + "ms");
    check(names(g.table).length === 10000, "10000 map count " + names(g.table).length);
    """)
  end

  @tag skip: @node_skip
  test "the names example decodes the issue wire, and an open entry keeps an ambiguous key" do
    dir = tmp()
    {source, _} = emit_example!(dir, "repr_names")
    assert source =~ "export function reads_off("
    assert source =~ "export function count_entries("
    assert source =~ "muro_repr_decode_interned"
    assert source =~ "muro_repr_map_of_decode"
    assert source =~ "muro_repr_else"
    assert source =~ "const muro_repr_nat_max = 1_000_000;"
    refute source =~ "muro_repr_bin_from"

    strict =
      File.read!("examples/repr_names.muro")
      |> String.replace(
        ~s|repr Entry := map { "relation" => Key, "read" => optional (boolean else false) }|,
        "repr Bool := boolean\nrepr Entry := map { \"relation\" => Key, \"read\" => optional Bool }"
      )

    opened =
      File.read!("examples/repr_names.muro")
      |> String.replace(
        ~s|repr Entry := map { "relation" => Key, "read" => optional (boolean else false) }|,
        ~s|repr Entry := map open { "relation" => Key, "read" => optional (boolean else false) }|
      )

    emit_src!(dir, "strict", strict)
    {open_source, _} = emit_src!(dir, "opened", opened)
    assert open_source =~ "function muro_repr_ambiguous("
    refute open_source =~ "function muro_repr_no_extra("

    node!(dir, """
    import * as m from "./repr_names.mjs";
    import * as strict from "./strict.mjs";
    import * as opened from "./opened.mjs";
    #{@harness}
    const read = m.muro_repr_atom("read");
    const source = m.muro_repr_atom("source");
    const presetAtom = m.muro_repr_atom("preset");
    const empty = m.muro_repr_table_new();
    const wire = { "*": [{ relation: "*", read: true }], auth: [{ relation: "token", read: false }] };
    const wild = T("wild");
    const named = (n) => T("named", n);
    const just = (b) => T("just", b);
    const nothing = T("nothing");
    const nil = T("nil");
    const cons = (a, b) => T("cons", a, b);
    const entry = (k, bit) => T("entry", k, bit);
    const binding = (k, es) => T("binding", k, es);
    const template = (bs) => T("template", bs);
    const True = T("true");
    const False = T("false");
    const expected = template(cons(
      binding(wild, cons(entry(wild, just(True)), nil)),
      cons(binding(named(0n), cons(entry(named(1n), just(False)), nil)), nil)
    ));
    const got = decoded(m.decode_template(wire));
    check(same(got.value, expected), dump(got.value));
    check(same(names(got.table), ["auth", "token"]), dump(names(got.table)));
    check(got.table.by_name.auth === 0 && got.table.by_name.token === 1, dump(got.table.by_name));
    check(got.table.by_index["0"] === "auth" && got.table.by_index["1"] === "token", dump(got.table.by_index));
    const off = template(cons(
      binding(wild, cons(entry(wild, just(False)), nil)),
      cons(binding(named(0n), cons(entry(named(1n), just(False)), nil)), nil)
    ));
    check(same(m.reads_off(expected), off), dump(m.reads_off(expected)));
    check(m.count_entries(expected) === 2n, dump(m.count_entries(expected)));
    const offWire = took(m.encode_template(off, got.table));
    check(Object.getPrototypeOf(offWire) === null, "template object");
    check(same(offWire, { "*": [{ relation: "*", read: false }], auth: [{ relation: "token", read: false }] }), dump(offWire));
    check(same(took(m.encode_template(expected, got.table)), wire), "encode expected");
    const round = decoded(m.decode_template(took(m.encode_template(expected, got.table)), got.table));
    check(round.table === got.table && same(round.value, expected), "round trip keeps the table");
    const preset = m.muro_repr_table_new(["token", "auth"]);
    const presetTerm = template(cons(
      binding(wild, cons(entry(wild, just(True)), nil)),
      cons(binding(named(1n), cons(entry(named(0n), just(False)), nil)), nil)
    ));
    const presetDec = decoded(m.decode_template(wire, preset));
    check(presetDec.table === preset && same(presetDec.value, presetTerm), dump(presetDec.value));
    check(same(took(m.encode_template(presetTerm, preset)), wire), "encode preset");
    for (const bad of [1, null, "yes"]) {
      const flagged = decoded(m.decode_template({ "*": [{ relation: "*", read: bad }] }));
      check(same(flagged.value, template(cons(binding(wild, cons(entry(wild, just(False)), nil)), nil))), dump(bad));
      check(names(flagged.table).length === 0, "fallback does not intern");
    }
    const missing = decoded(m.decode_template({ "*": [{ relation: "*" }] }));
    check(same(missing.value, template(cons(binding(wild, cons(entry(wild, nothing), nil)), nil))), "missing read");
    const strictErr = reason(strict.decode_template({ "*": [{ relation: "*", read: 1 }] }), ["*", 0, "read"], "not_boolean");
    check(strictErr.value === 1, dump(strictErr));

    const one = decoded(opened.decode_entry({ relation: "*", read: true }));
    check(same(one.value, entry(wild, just(True))) && names(one.table).length === 0, dump(one.value));
    for (const bad of [1, null, "yes", {}]) {
      const fell = decoded(opened.decode_entry({ relation: "*", read: bad }));
      check(same(fell.value, entry(wild, just(False))), dump(bad) + " " + dump(fell.value));
    }
    check(same(decoded(opened.decode_entry({ relation: "*" })).value, entry(wild, nothing)), "open missing");
    let r = reason(opened.decode_entry(new Map([["relation", "*"], [read, false]])), [], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    r = reason(opened.decode_entry(new Map([["relation", "*"], ["read", true], [read, false]])), [], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    const ignored = decoded(opened.decode_entry(new Map([["relation", "*"], ["read", 1], [source, presetAtom]])));
    check(same(ignored.value, entry(wild, just(False))), dump(ignored.value));
    r = reason(opened.decode_template({ "*": [new Map([["relation", "*"], [read, false]])] }), ["*", 0], "ambiguous_key");
    check(r.key.atom === "read", dump(r));
    """)
  end

  test "a repr payload session stays omitted, and the runs and the codecs are written" do
    dir = tmp()

    {source, types} =
      emit_src!(dir, "mixed", """
      data Bool : Type where
        true : Bool
        false : Bool
      data Box : Type where
        box : Nat → Box
      repr Nat := integer
      repr Box := map { "n" => integer }
      session give := recv Box end
      session num := recv Nat end
      session ping := recv Bool end
      def kept : run Nat := 0
      """)

    assert source =~ "export function kept("
    assert source =~ "export const ping ="
    refute source =~ "export const give ="
    refute source =~ "export const num ="
    assert source =~ "export function decode_nat("
    assert source =~ "export function encode_nat("
    assert source =~ "export function decode_box("
    assert source =~ "export function encode_box("
    refute source =~ "export function decode_bool("
    assert types =~ "export const ping: SessionStepper;"
    refute types =~ "give: SessionStepper"
    refute types =~ "num: SessionStepper"

    assert types =~
             "export function decode_box(value: unknown, table?: ReprTable): ReprDecode<Box>;"

    assert types =~
             "export function decode_nat(value: unknown, table?: ReprTable): ReprDecode<Nat>;"

    kept_at = source |> String.split("export function kept(", parts: 2) |> hd() |> byte_size()
    ping_at = source |> String.split("export const ping =", parts: 2) |> hd() |> byte_size()
    codec_at = source |> String.split("export function decode_", parts: 2) |> hd() |> byte_size()
    assert kept_at < ping_at
    assert ping_at < codec_at
  end

  test "a session export that spells a codec name is refused" do
    dir = tmp()

    path =
      write!(dir, "hit.muro", """
      data Bool : Type where
        true : Bool
        false : Bool
      repr Nat := integer
      session decode_nat := recv Bool end
      def kept : run Nat := 0
      """)

    assert {:ok, book} = Muro.Load.file(path)
    book = Prelude.for_emit(book)

    assert {:error, msg} = Emit.JS.render(book, "hit", path: path)
    assert msg =~ "repr Nat: decode_nat collides with an existing JavaScript name"
  end

  test "a repr that does not check is an error from the JavaScript render" do
    assert {:ok, book} =
             Parser.parse("""
             def kept : run Nat := 0
             repr Missing := integer
             """)

    assert {:error, msg} = Emit.JS.render(book, "bad", path: "bad.muro")
    assert msg =~ "Missing"
  end

  test "std Le of two earlier Nat fields is evidence in the JavaScript codec" do
    dir = tmp()
    {mjs, dts} = emit_src!(dir, "span", span_le_book())
    assert mjs =~ ~s|muro_repr_le(path, "span", 2, f0, f1, "ord")|
    assert mjs =~ ~s|muro_repr_le(path, "rev", 2, f1, f0, "ord")|
    assert mjs =~ ~s|muro_repr_le(path, "chain", 3, f0, f1, "ab")|
    assert mjs =~ ~s|muro_repr_le(path, "chain", 4, f1, f2, "bc")|
    assert mjs =~ "null"
    assert dts =~ ~s(k: "constraint")
  end

  @tag skip: @node_skip
  test "std Le of two earlier Nat fields round-trips in node" do
    dir = tmp()
    write!(dir, "span.muro", span_le_book())
    emit_path!(dir, "span")

    node!(dir, """
    import * as span from "./span.mjs";
    #{@harness}
    const row = decoded(span.decode_span({ lo: 1, hi: 4 }));
    check(same(row.value, T("span", 1n, 4n, null)), dump(row.value));
    const wire = took(span.encode_span(row.value, row.table));
    check(same(wire, { lo: 1, hi: 4 }), dump(wire));
    check(!Object.hasOwn(wire, "ord"), dump(wire));
    check(same(decoded(span.decode_span(wire)).value, row.value), "round trip");
    const bad = reason(span.decode_span({ lo: 5, hi: 2 }), [], "constraint");
    check(bad.ctor === "span" && bad.field === 2, dump(bad));
    reason(span.decode_span({ lo: "x", hi: 4 }), ["lo"], "not_integer");
    const sameN = decoded(span.decode_same(7));
    check(same(sameN.value, T("same", 7n, null)), dump(sameN.value));
    check(took(span.encode_same(sameN.value, sameN.table)) === 7, dump(sameN));
    const rev = decoded(span.decode_rev({ lo: 4, hi: 1 }));
    check(same(rev.value, T("rev", 4n, 1n, null)), dump(rev.value));
    reason(span.decode_rev({ lo: 1, hi: 4 }), [], "constraint");
    const chain = decoded(span.decode_chain({ a: 1, b: 2, c: 3 }));
    check(same(chain.value, T("chain", 1n, 2n, 3n, null, null)), dump(chain.value));
    const chainWire = took(span.encode_chain(chain.value, chain.table));
    check(same(chainWire, { a: 1, b: 2, c: 3 }), dump(chainWire));
    const first = reason(span.decode_chain({ a: 2, b: 1, c: 0 }), [], "constraint");
    check(first.ctor === "chain" && first.field === 3, dump(first));
    const second = reason(span.decode_chain({ a: 1, b: 2, c: 0 }), [], "constraint");
    check(second.ctor === "chain" && second.field === 4, dump(second));
    const tup = decoded(span.decode_tup([1, 4]));
    check(same(tup.value, T("tup", 1n, 4n, null)), dump(tup.value));
    check(same(took(span.encode_tup(tup.value, tup.table)), [1, 4]), dump(tup));
    reason(span.decode_tup([5, 2]), [], "constraint");
    const band = decoded(span.decode_pick({ lo: 1, hi: 4 }));
    check(same(took(span.encode_pick(band.value, band.table)), { lo: 1, hi: 4 }), dump(band));
    reason(span.decode_pick({ lo: 5, hi: 1 }), [], "constraint");
    check(same(decoded(span.decode_pick(null)).value, T("none")), "none");
    """)
  end

  test "a local Le is refused before a JavaScript codec is written" do
    dir = tmp()

    for {name, body} <- [{"unit", "Unit"}, {"empty", "Empty"}] do
      path = write!(dir, name <> ".muro", local_le(body))
      assert {:error, msg} = Muro.emit_js(path)
      assert msg =~ "constructor box has 2 fields but the shape binds 1"

      assert {:ok, book} = Parser.parse(local_le(body))
      assert {:error, msg} = Emit.JS.render(book, name, path: name <> ".muro")
      assert msg =~ "constructor box has 2 fields but the shape binds 1"
    end
  end

  @tag skip: @node_skip
  test "evidence fields and timestamp shapes round-trip in node" do
    dir = tmp()
    write!(dir, "le.muro", le_book())
    write!(dir, "event.muro", event_book())
    write!(dir, "quiet.muro", bool_only_src())
    {le_mjs, le_dts} = emit_path!(dir, "le")
    {event_mjs, event_dts} = emit_path!(dir, "event")
    {quiet_mjs, quiet_dts} = emit_path!(dir, "quiet")

    assert le_mjs =~ "muro_repr_le"
    assert le_dts =~ ~s(k: "constraint")
    refute le_dts =~ "not_timestamp"
    assert event_mjs =~ "muro_repr_decode_timestamp"
    assert event_dts =~ ~s(k: "not_timestamp")
    assert event_dts =~ ~s(k: "not_integer_string")
    refute quiet_mjs =~ "muro_repr_le"
    refute quiet_mjs =~ "muro_repr_decode_timestamp"
    refute quiet_dts =~ "not_timestamp"
    refute event_mjs =~ "Date.parse"

    node!(dir, """
    import * as le from "./le.mjs";
    import * as ev from "./event.mjs";
    #{@harness}
    const bad = reason(le.decode_recipe({ baseQuantity: 0 }), [], "constraint");
    check(bad.ctor === "recipe" && bad.field === 1, dump(bad));
    const host = reason(le.decode_recipe({ baseQuantity: "x" }), ["baseQuantity"], "not_integer");
    check(host.value === "x", dump(host));
    const recipe = decoded(le.decode_recipe({ baseQuantity: 360 }));
    check(same(recipe.value, T("recipe", 360n, null)), dump(recipe.value));
    const recipeWire = took(le.encode_recipe(recipe.value, recipe.table));
    check(same(recipeWire, { baseQuantity: 360 }), dump(recipeWire));
    check(!Object.hasOwn(recipeWire, "pos"), dump(recipeWire));
    const again = decoded(le.decode_recipe(recipeWire));
    check(same(again.value, recipe.value), dump(again.value));

    const nest = reason(le.decode_wrap({ item: { baseQuantity: 0 } }), ["item"], "constraint");
    check(nest.ctor === "recipe" && nest.field === 1, dump(nest));
    reason(le.decode_wrap({ item: { baseQuantity: "x" } }), ["item", "baseQuantity"], "not_integer");
    const wrapped = decoded(le.decode_wrap({ item: { baseQuantity: 360 } }));
    check(same(took(le.encode_wrap(wrapped.value, wrapped.table)), { item: { baseQuantity: 360 } }), dump(wrapped));

    reason(le.decode_qty(0), [], "constraint");
    const qty = decoded(le.decode_qty(4));
    check(same(qty.value, T("qty", 4n, null)), dump(qty.value));
    check(took(le.encode_qty(qty.value, qty.table)) === 4, dump(qty));

    const trip = decoded(le.decode_trip([5, 7]));
    check(same(trip.value, T("trip", 5n, null, 7n)), dump(trip.value));
    check(same(took(le.encode_trip(trip.value, trip.table)), [5, 7]), dump(trip));

    const zero = decoded(le.decode_z(0));
    check(same(zero.value, T("z", 0n, null)), dump(zero.value));
    check(took(le.encode_z(zero.value, zero.table)) === 0, "zero");
    const four = decoded(le.decode_z(4));
    check(took(le.encode_z(four.value, four.table)) === 4, dump(four));

    const sure = decoded(le.decode_sure(null));
    check(same(sure.value, T("yes", null)), dump(sure.value));
    check(took(le.encode_sure(sure.value, sure.table)) === null, dump(sure));
    reason(le.decode_sure({}), [], "expected");

    reason(le.decode_never({ n: 9 }), [], "constraint");
    const kept = decoded(le.decode_ok({ n: 9 }));
    const keptWire = took(le.encode_ok(kept.value, kept.table));
    check(same(keptWire, { n: 9 }), dump(keptWire));
    check(!Object.hasOwn(keptWire, "yes"), dump(keptWire));

    reason(le.decode_shape({ n: 0 }), [], "constraint");
    const box = decoded(le.decode_shape({ n: 3 }));
    check(same(took(le.encode_shape(box.value, box.table)), { n: 3 }), dump(box));
    check(same(decoded(le.decode_shape(null)).value, T("none")), "none");

    const stamp = "2026-12-09T23:00:00Z";
    const at = 1796857200n;
    const row = decoded(ev.decode_event({ when: stamp, qty: "000360", mins: stamp }));
    check(same(row.value, T("event", at, 360n, 29947620n)), dump(row.value));
    const back = took(ev.encode_event(row.value, row.table));
    check(same(back, { when: stamp, qty: "360", mins: stamp }), dump(back));
    check(same(decoded(ev.decode_event(back)).value, row.value), "round trip");
    const frac = decoded(ev.decode_event({ when: "2026-12-09T23:00:00.000Z", qty: "00", mins: "2026-12-09T23:00:00.0Z" }));
    check(same(frac.value, T("event", at, 0n, 29947620n)), dump(frac.value));
    reason(ev.decode_event({ when: "2026-12-09T23:00:00.500Z", qty: "1", mins: stamp }), ["when"], "not_timestamp");
    reason(ev.decode_event({ when: stamp, qty: "360.000 ", mins: stamp }), ["qty"], "not_integer_string");
    reason(ev.decode_event({ when: "2026-12-09T23:00:00", qty: "1", mins: stamp }), ["when"], "not_timestamp");
    reason(ev.decode_event({ when: "2026-12-09", qty: "1", mins: stamp }), ["when"], "not_timestamp");
    reason(ev.decode_event({ when: "1969-12-31T23:59:59Z", qty: "1", mins: stamp }), ["when"], "not_timestamp");
    reason(ev.decode_event({ when: "1970-01-01T00:00:00+01:00", qty: "1", mins: stamp }), ["when"], "not_timestamp");
    const plus = decoded(ev.decode_event({ when: "2026-12-09T23:00:00+02:00", qty: "1", mins: "2026-12-09T21:00:00Z" }));
    check(same(plus.value.fields[0], 1796850000n), dump(plus.value));
    check(took(ev.encode_event(plus.value, plus.table)).when === "2026-12-09T21:00:00Z", dump(plus));
    const minus = decoded(ev.decode_event({ when: "2026-12-09T23:00:00-06:00", qty: "1", mins: "2026-12-10T05:00:00Z" }));
    check(same(minus.value.fields[0], 1796878800n), dump(minus.value));
    check(took(ev.encode_event(minus.value, minus.table)).when === "2026-12-10T05:00:00Z", dump(minus));
    reason(ev.decode_event({ when: stamp, qty: "1", mins: "2026-12-09T23:00:30Z" }), ["mins"], "not_timestamp");
    const leap = decoded(ev.decode_event({ when: "2024-02-29T00:00:00Z", qty: "1", mins: "2024-02-29T00:00:00Z" }));
    check(same(leap.value.fields[0], 1709164800n), dump(leap.value));
    decoded(ev.decode_event({ when: "2000-02-29T00:00:00Z", qty: "1", mins: "2000-02-29T00:00:00Z" }));
    for (const badStamp of ["2025-02-29T00:00:00Z", "1900-02-29T00:00:00Z", "2024-02-29T00:00:60Z", "2026-12-09t23:00:00Z"]) {
      reason(ev.decode_event({ when: badStamp, qty: "1", mins: stamp }), ["when"], "not_timestamp");
    }
    const early = decoded(ev.decode_nat("1969-12-31T23:00:00-02:00"));
    check(same(early.value, 3600n), dump(early.value));
    check(took(ev.encode_nat(early.value, early.table)) === "1970-01-01T01:00:00Z", dump(early));
    const zeroSec = decoded(ev.decode_nat("1970-01-01T00:00:00Z"));
    check(same(zeroSec.value, 0n), dump(zeroSec.value));
    check(took(ev.encode_nat(zeroSec.value, zeroSec.table)) === "1970-01-01T00:00:00Z", "epoch");
    const whole = decoded(ev.decode_nat(stamp));
    check(same(whole.value, at), dump(whole.value));
    check(took(ev.encode_nat(whole.value, whole.table)) === stamp, dump(whole));
    const top = decoded(ev.decode_nat("9999-12-31T23:59:59Z"));
    check(same(top.value, 253402300799n), dump(top.value));
    check(typeof top.value === "bigint", "timestamp is a bigint");
    const mins = decoded(ev.decode_mins(stamp));
    check(same(mins.value, T("mins", 29947620n)), dump(mins.value));
    check(took(ev.encode_mins(mins.value, mins.table)) === stamp, dump(mins));
    const dig = decoded(ev.decode_digits("000360"));
    check(same(dig.value, T("digits", 360n)), dump(dig.value));
    check(took(ev.encode_digits(dig.value, dig.table)) === "360", dump(dig));
    const dig0 = decoded(ev.decode_digits("00"));
    check(same(dig0.value, T("digits", 0n)), dump(dig0.value));
    check(took(ev.encode_digits(dig0.value, dig0.table)) === "0", dump(dig0));
    reason(ev.decode_digits("360.000 "), [], "not_integer_string");
    reason(ev.decode_digits("1000001"), [], "nat_too_large");
    const capped = decoded(ev.decode_nat(stamp));
    check(same(capped.value, at), "timestamp is not capped at 1000000");
    """)
  end

  @tag skip: @node_skip
  test "suc chains in Le evidence round-trip in node" do
    dir = tmp()
    {mjs, _dts} = emit_src!(dir, "suc", suc_le_book())
    assert mjs =~ ~s|muro_repr_le(path, "box", 1, 1n, f0, "p")|
    assert mjs =~ ~s|muro_repr_le(path, "gate", 1, (f0 + 1n), 4n, "p")|
    assert mjs =~ ~s|muro_repr_le(path, "right", 1, f0, 2n, "p")|
    assert mjs =~ ~s|muro_repr_le(path, "both", 1, (f0 + 1n), 6n, "p")|
    assert mjs =~ ~s|muro_repr_le(path, "lead", 0, 2n, 1n, "bad")|
    assert mjs =~ ~s|muro_repr_le(path, "two", 1, 1n, f0, "lo")|
    assert mjs =~ ~s|muro_repr_le(path, "two", 2, f0, 7n, "hi")|
    assert mjs =~ ~s|muro_repr_le(path, "lh", 2, (f1 + 1n), 3n, "p")|

    node!(dir, """
    import * as suc from "./suc.mjs";
    #{@harness}
    const bad = reason(suc.decode_box({ n: 0 }), [], "constraint");
    check(bad.ctor === "box" && bad.field === 1, dump(bad));
    reason(suc.decode_box({ n: "x" }), ["n"], "not_integer");
    const box = decoded(suc.decode_box({ n: 1 }));
    check(same(box.value, T("box", 1n, null)), dump(box.value));
    const boxWire = took(suc.encode_box(box.value, box.table));
    check(same(boxWire, { n: 1 }), dump(boxWire));
    check(!Object.hasOwn(boxWire, "p"), dump(boxWire));
    check(same(decoded(suc.decode_box(boxWire)).value, box.value), "box round trip");
    check(same(decoded(suc.decode_box({ n: 8 })).value, T("box", 8n, null)), "box 8");

    const gateBad = reason(suc.decode_gate({ n: 4 }), [], "constraint");
    check(gateBad.ctor === "gate" && gateBad.field === 1, dump(gateBad));
    reason(suc.decode_gate({ n: "x" }), ["n"], "not_integer");
    const gate = decoded(suc.decode_gate({ n: 3 }));
    check(same(gate.value, T("gate", 3n, null)), dump(gate.value));
    check(same(took(suc.encode_gate(gate.value, gate.table)), { n: 3 }), dump(gate));
    check(same(decoded(suc.decode_gate({ n: 0 })).value, T("gate", 0n, null)), "gate 0");

    const rightBad = reason(suc.decode_right({ n: 3 }), [], "constraint");
    check(rightBad.ctor === "right" && rightBad.field === 1, dump(rightBad));
    const right = decoded(suc.decode_right({ n: 2 }));
    check(same(took(suc.encode_right(right.value, right.table)), { n: 2 }), dump(right));

    const bothBad = reason(suc.decode_both([6]), [], "constraint");
    check(bothBad.ctor === "both" && bothBad.field === 1, dump(bothBad));
    const both = decoded(suc.decode_both([5]));
    check(same(both.value, T("both", 5n, null)), dump(both.value));
    check(same(took(suc.encode_both(both.value, both.table)), [5]), dump(both));

    const leadBad = reason(suc.decode_lead({ n: 9 }), [], "constraint");
    check(leadBad.ctor === "lead" && leadBad.field === 0, dump(leadBad));
    reason(suc.decode_lead({ n: "x" }), ["n"], "not_integer");

    const lo = reason(suc.decode_two({ n: 0 }), [], "constraint");
    check(lo.ctor === "two" && lo.field === 1, dump(lo));
    const hi = reason(suc.decode_two({ n: 8 }), [], "constraint");
    check(hi.ctor === "two" && hi.field === 2, dump(hi));
    const two = decoded(suc.decode_two({ n: 3 }));
    check(same(two.value, T("two", 3n, null, null)), dump(two.value));
    const twoWire = took(suc.encode_two(two.value, two.table));
    check(same(twoWire, { n: 3 }), dump(twoWire));
    check(!Object.hasOwn(twoWire, "lo") && !Object.hasOwn(twoWire, "hi"), dump(twoWire));

    const laterBad = reason(suc.decode_later({ a: 0, b: 3 }), [], "constraint");
    check(laterBad.ctor === "lh" && laterBad.field === 2, dump(laterBad));
    const later = decoded(suc.decode_later({ a: 7, b: 2 }));
    check(same(took(suc.encode_later(later.value, later.table)), { a: 7, b: 2 }), dump(later));
    """)
  end

  test "number helpers are emitted only when a shape uses them" do
    dir = tmp()
    {repr, repr_dts} = emit_example!(dir, "repr")
    refute repr =~ "muro_repr_decode_num"
    refute repr_dts =~ "not_decimal"
    refute repr_dts =~ "too_many_decimal_places"
    refute repr_dts =~ "not_exact_decimal"

    {mjs, dts} =
      emit_src!(
        dir,
        "num",
        number_book() <>
          """
          def echo : run Qty → Qty :=
            λ (q : Qty) → q
          """
      )

    assert mjs =~ "function muro_repr_decode_num"
    refute mjs =~ "muro_repr_decode_rounded"
    refute mjs =~ "muro_repr_encode_rounded"
    assert dts =~ "not_decimal"
    assert dts =~ "too_many_decimal_places"
    assert dts =~ "not_exact_decimal"
    assert dts =~ "echo__js(q: number | bigint | string): number | bigint | string"
  end

  @tag skip: @node_skip
  test "decimal rounded reads a host number half to even in node" do
    dir = tmp()

    {mjs, dts} =
      emit_src!(
        dir,
        "round",
        round_book() <>
          """
          def echo : run Shift → Shift :=
            λ (q : Shift) → q
          """
      )

    assert mjs =~ "function muro_repr_decode_rounded"
    assert mjs =~ "function muro_repr_half_even"
    assert mjs =~ "function muro_repr_encode_rounded"
    assert dts =~ "echo__js(q: number | bigint | string): number | bigint | string"

    node!(dir, """
    import * as num from "./round.mjs";
    #{@harness}
    const table = num.muro_repr_table_new();

    const shift = decoded(num.decode_shift(7.5));
    check(same(shift.value, T("shift", 750n)), dump(shift.value));
    check(took(num.encode_shift(shift.value, shift.table)) === 7.5, dump(shift));

    const third = decoded(num.decode_shift(23 / 3));
    check(same(third.value, T("shift", 767n)), dump(third.value));
    check(took(num.encode_shift(third.value, third.table)) === 7.67, dump(third));

    const sum = 0.1 + 0.2;
    const loose = decoded(num.decode_shift(sum));
    check(same(loose.value, T("shift", 30n)), dump(loose.value));
    check(took(num.encode_shift(loose.value, loose.table)) === 0.3, dump(loose));

    const fine = decoded(num.decode_fine(sum));
    check(same(fine.value, T("fine", 300000000000000044n)), dump(fine.value));
    reason(num.encode_fine(fine.value, fine.table), [], "not_exact_decimal");

    const tiny = decoded(num.decode_fine(1.2345678901234568e-5));
    check(same(tiny.value, T("fine", 12345678901235n)), dump(tiny.value));
    check(took(num.encode_fine(tiny.value, tiny.table)) === 1.2345678901235e-5, dump(tiny));

    reason(num.encode_fine(T("fine", 100000000000000000n), table), [], "not_exact_decimal");
    check(same(decoded(num.decode_fine(0.1)).value, T("fine", 100000000000000006n)), "0.1 scale 18");
    reason(num.encode_coarse(T("coarse", 76700000000000000n), table), [], "not_exact_decimal");
    check(same(decoded(num.decode_coarse(7.67)).value, T("coarse", 76699999999999999n)), "7.67 scale 16");

    check(same(decoded(num.decode_tie(1.25)).value, T("tie", 12n)), "1.25");
    check(same(decoded(num.decode_cents(1.375)).value, T("cents", 138n)), "1.375");
    check(same(decoded(num.decode_cents(1.125)).value, T("cents", 112n)), "1.125");
    check(same(decoded(num.decode_whole(2.0)).value, T("whole", 2000n)), "2.0");
    check(same(decoded(num.decode_shift(2)).value, T("shift", 200n)), "int 2");
    check(same(decoded(num.decode_shift(2n)).value, T("shift", 200n)), "bigint 2");
    check(same(decoded(num.decode_shift("2")).value, T("shift", 200n)), "string 2");
    check(same(decoded(num.decode_shift(-0)).value, T("shift", 0n)), "-0");
    check(same(decoded(num.decode_dust(1.2345678901234568e-5)).value, T("dust", 0n)), "dust");
    check(same(decoded(num.decode_loose(0.3501)).value, T("loose", 350n)), "loose");

    check(same(decoded(num.decode_money(-7.5)).value, T("owe", 750n)), "owe");
    check(took(num.encode_money(decoded(num.decode_money(-7.5)).value, table)) === -7.5, "owe wire");
    check(same(decoded(num.decode_money(-(23 / 3))).value, T("owe", 767n)), "owe third");
    check(same(decoded(num.decode_sign(-1.25)).value, T("down", 12n)), "down");
    check(same(decoded(num.decode_sign_cents(-1.375)).value, T("owe_c", 138n)), "owe_c");
    check(same(decoded(num.decode_money(-0)).value, T("have", 0n)), "neg zero");

    reason(num.decode_shift("7.666"), [], "too_many_decimal_places");
    check(same(decoded(num.decode_shift("0.30")).value, T("shift", 30n)), "0.30");
    check(same(decoded(num.decode_shift("7.50")).value, T("shift", 750n)), "7.50");
    reason(num.decode_shift("1e-7"), [], "not_decimal");
    reason(num.decode_shift(true), [], "not_decimal");
    reason(num.decode_shift(NaN), [], "not_decimal");
    reason(num.decode_shift(Infinity), [], "not_decimal");
    reason(num.decode_shift(-Infinity), [], "not_decimal");
    reason(num.decode_shift(-7.5), [], "negative_integer");
    reason(num.decode_tight(7.5), [], "nat_too_large");
    check(same(decoded(num.decode_room(7.5)).value, T("room", 750n)), "room");
    reason(num.decode_room(23 / 3), [], "nat_too_large");
    check(same(decoded(num.decode_wide(10000.5)).value, T("wide", 1000050n)), "wide");
    """)
  end

  @tag skip: @node_skip
  test "wide, decimal, and signed numbers round-trip in node" do
    dir = tmp()
    emit_src!(dir, "num", number_book())

    node!(dir, """
    import * as num from "./num.mjs";
    #{@harness}
    const table = num.muro_repr_table_new();

    reason(num.decode_plain(1000001), [], "nat_too_large");
    reason(num.decode_plain(1000001n), [], "nat_too_large");
    const plain = decoded(num.decode_plain(3));
    check(same(plain.value, T("plain", 3n)), dump(plain.value));

    const wide = decoded(num.decode_wide(1200000));
    check(same(wide.value, T("wide_n", 1200000n)), dump(wide.value));
    check(took(num.encode_wide(wide.value, wide.table)) === 1200000, dump(wide));
    const big = 100000000000000000000n;
    const wider = decoded(num.decode_wide(big));
    check(same(wider.value, T("wide_n", big)), dump(wider.value));
    check(took(num.encode_wide(wider.value, wider.table)) === big, "wide bigint");
    reason(num.decode_wide(9007199254740992), [], "not_integer");
    const edge = decoded(num.decode_wide(9007199254740992n));
    check(same(edge.value, T("wide_n", 9007199254740992n)), dump(edge.value));
    const one = decoded(num.decode_wide(1.0));
    check(same(one.value, T("wide_n", 1n)), dump(one.value));
    reason(num.decode_wide(true), [], "not_integer");

    const item = decoded(num.decode_item("48123456"));
    check(same(item.value, T("item", 48123456n)), dump(item.value));
    check(took(num.encode_item(item.value, item.table)) === "48123456", dump(item));
    const item0 = decoded(num.decode_item("-0"));
    check(same(item0.value, T("item", 0n)), dump(item0.value));
    check(took(num.encode_item(item0.value, item0.table)) === "0", dump(item0));
    reason(num.decode_item("-3"), [], "negative_integer");
    reason(num.decode_old_text("-1"), [], "not_integer_string");
    reason(num.decode_old_text("1000001"), [], "nat_too_large");

    reason(num.decode_capped(11), [], "nat_too_large");
    const cap = decoded(num.decode_capped(10));
    check(same(cap.value, T("capped", 10n)), dump(cap.value));
    const bound = decoded(num.decode_bound(1000001n));
    check(same(bound.value, T("bound", 1000001n)), dump(bound.value));

    const qty = decoded(num.decode_qty(0.35));
    check(same(qty.value, T("qty", 350n)), dump(qty.value));
    check(took(num.encode_qty(qty.value, qty.table)) === 0.35, dump(qty));
    const qtyS = decoded(num.decode_qty("0.350"));
    check(same(qtyS.value, T("qty", 350n)), dump(qtyS.value));
    const two = decoded(num.decode_qty(2));
    check(same(two.value, T("qty", 2000n)), dump(two.value));
    check(took(num.encode_qty(two.value, two.table)) === 2, dump(two));
    const twoS = decoded(num.decode_qty("2"));
    check(same(twoS.value, T("qty", 2000n)), dump(twoS.value));
    const scaled = decoded(num.decode_qty(1.0));
    check(same(scaled.value, T("qty", 1000n)), dump(scaled.value));
    check(took(num.encode_qty(scaled.value, scaled.table)) === 1, dump(scaled));
    reason(num.decode_qty(1200), [], "nat_too_large");
    reason(num.decode_qty("0.3500"), [], "too_many_decimal_places");
    reason(num.decode_qty("0.3501"), [], "too_many_decimal_places");
    reason(num.decode_qty(0.3501), [], "too_many_decimal_places");
    reason(num.decode_qty("1e-7"), [], "not_decimal");
    reason(num.decode_qty(" 1"), [], "not_decimal");
    reason(num.decode_qty("+1"), [], "not_decimal");
    reason(num.decode_qty("1."), [], "not_decimal");
    reason(num.decode_qty(-1), [], "negative_integer");

    const wq = decoded(num.decode_wide_qty(1200));
    check(same(wq.value, T("wide_qty", 1200000n)), dump(wq.value));
    check(took(num.encode_wide_qty(wq.value, wq.table)) === 1200, dump(wq));
    const text = decoded(num.decode_text("0.350"));
    check(same(text.value, T("text", 350n)), dump(text.value));
    check(took(num.encode_text(text.value, text.table)) === "0.350", dump(text));
    const text2 = decoded(num.decode_text("2"));
    check(took(num.encode_text(text2.value, text2.table)) === "2.000", dump(text2));
    reason(num.decode_text("-1"), [], "negative_integer");
    reason(num.decode_text_only(12), [], "not_decimal");
    const cents = decoded(num.decode_cents("12.5"));
    check(same(cents.value, T("cents", 1250n)), dump(cents.value));
    check(took(num.encode_cents(cents.value, cents.table)) === "12.50", dump(cents));

    const tiny = decoded(num.decode_tiny(1e-7));
    check(same(tiny.value, T("tiny", 1n)), dump(tiny.value));
    check(took(num.encode_tiny(tiny.value, tiny.table)) === 1e-7, "1e-7");
    const again = decoded(num.decode_tiny(took(num.encode_tiny(tiny.value, tiny.table))));
    check(same(again.value, tiny.value), "tiny round trip");

    const neg = decoded(num.decode_sign(-3));
    check(same(neg.value, T("neg", 3n)), dump(neg.value));
    check(took(num.encode_sign(neg.value, neg.table)) === -3, dump(neg));
    const pos = decoded(num.decode_sign(3));
    check(same(pos.value, T("pos", 3n)), dump(pos.value));
    const zero = decoded(num.decode_sign(0));
    check(same(zero.value, T("pos", 0n)), dump(zero.value));
    const nz = decoded(num.decode_sign(-0));
    check(same(nz.value, T("pos", 0n)), dump(nz.value));
    reason(num.decode_sign("-0"), [], "not_integer");
    reason(num.decode_sign(1000001), [], "nat_too_large");
    const enc0 = took(num.encode_sign(T("neg", 0n), table));
    check(enc0 === 0 && !Object.is(enc0, -0), dump(enc0));
    const back0 = decoded(num.decode_sign(enc0));
    check(same(back0.value, T("pos", 0n)), dump(back0.value));

    const nzt = decoded(num.decode_sign_text("-0"));
    check(same(nzt.value, T("pos_text", 0n)), dump(nzt.value));
    check(took(num.encode_sign_text(nzt.value, nzt.table)) === "0", dump(nzt));
    const negt = decoded(num.decode_sign_text("-3"));
    check(same(negt.value, T("neg_text", 3n)), dump(negt.value));
    check(took(num.encode_sign_text(negt.value, negt.table)) === "-3", dump(negt));

    const owe = decoded(num.decode_money("-12.50"));
    check(same(owe.value, T("owe", 1250n)), dump(owe.value));
    check(took(num.encode_money(owe.value, owe.table)) === -12.5, dump(owe));
    const have = decoded(num.decode_money("12.50"));
    check(same(have.value, T("have", 1250n)), dump(have.value));
    const mz = decoded(num.decode_money("-0.00"));
    check(same(mz.value, T("have", 0n)), dump(mz.value));
    const mzf = decoded(num.decode_money(-0));
    check(same(mzf.value, T("have", 0n)), dump(mzf.value));
    reason(num.decode_money("-0.000"), [], "too_many_decimal_places");
    const oweT = decoded(num.decode_money_text("-12.50"));
    check(same(oweT.value, T("owe_text", 1250n)), dump(oweT.value));
    check(took(num.encode_money_text(oweT.value, oweT.table)) === "-12.50", dump(oweT));

    reason(num.decode_wide_dec("900719925474099.3"), [], "not_exact_decimal");
    reason(num.encode_wide_dec(T("wide_dec", 9007199254740993n), table), [], "not_exact_decimal");
    const exact = decoded(num.decode_wide_text("900719925474099.3"));
    check(same(exact.value, T("wide_text", 9007199254740993n)), dump(exact.value));
    check(took(num.encode_wide_text(exact.value, exact.table)) === "900719925474099.3", dump(exact));

    const sw = decoded(num.decode_signed_wide(-1200000));
    check(same(sw.value, T("neg_wide", 1200000n)), dump(sw.value));
    check(took(num.encode_signed_wide(sw.value, sw.table)) === -1200000, dump(sw));
    const st = decoded(num.decode_signed_to(12));
    check(same(st.value, T("pos_to", 12n)), dump(st.value));
    reason(num.decode_signed_to(-13), [], "nat_too_large");
    const cq = decoded(num.decode_cap_qty(2));
    check(same(cq.value, T("cap_qty", 2000n)), dump(cq.value));
    check(took(num.encode_cap_qty(cq.value, cq.table)) === 2, dump(cq));
    reason(num.decode_cap_qty(3), [], "nat_too_large");

    for (const n of [0n, 1n, 350n, 1000n, 2000n, 1000000n]) {
      const wire = took(num.encode_qty(T("qty", n), table));
      check(same(decoded(num.decode_qty(wire)).value, T("qty", n)), "qty " + n);
      const textWire = took(num.encode_text(T("text", n), table));
      check(same(decoded(num.decode_text(textWire)).value, T("text", n)), "text " + n);
    }
    """)
  end

  # JavaScript and Elixir read the same number shapes. A case is one decode
  # input, or one encode of a value built from a constructor and its Nats.
  # Both sides print each outcome as tagged data: an integer by its digits, a
  # float by its IEEE 754 bits, and -0 as its own tag. A whole float and the
  # integer of the same value print alike, since JavaScript has one number type.
  @number_decodes [
    {"plain", 3},
    {"plain", 1_000_001},
    {"plain", -1},
    {"plain", 1.5},
    {"wide", 1_200_000},
    {"wide", {:bigint, 100_000_000_000_000_000_000}},
    {"wide", {:bigint, 9_007_199_254_740_992}},
    {"wide", 9_007_199_254_740_992},
    {"wide", 1.0},
    {"wide", -0.0},
    {"wide", true},
    {"wide", "x"},
    {"capped", 10},
    {"capped", 11},
    {"capped", -11},
    {"bound", 1_000_001},
    {"bound", 1_000_002},
    {"item", "48123456"},
    {"item", "000360"},
    {"item", "00"},
    {"item", "-3"},
    {"item", "-0"},
    {"item", -3},
    {"old_text", "-1"},
    {"old_text", "1000001"},
    {"old_text", "360"},
    {"qty", 0.35},
    {"qty", "0.350"},
    {"qty", "0.3500"},
    {"qty", "0.3501"},
    {"qty", 0.3501},
    {"qty", 2},
    {"qty", "2"},
    {"qty", 1.0},
    {"qty", 1200},
    {"qty", "1e-7"},
    {"qty", " 1"},
    {"qty", "+1"},
    {"qty", "1."},
    {"qty", -1},
    {"qty", -0.0},
    {"qty", true},
    {"qty", false},
    {"wide_qty", 1200},
    {"wide_qty", 1200.0},
    {"text", "0.350"},
    {"text", "2"},
    {"text", "-1"},
    {"text", "0.3500"},
    {"text", 12},
    {"text_only", 12},
    {"text_only", "12"},
    {"cents", "12.5"},
    {"cents", "12.505"},
    {"tiny", 1.0e-7},
    {"sign", -3},
    {"sign", 3},
    {"sign", 0},
    {"sign", -0.0},
    {"sign", "-0"},
    {"sign", 1.0},
    {"sign", 1.5},
    {"sign", 1_000_001},
    {"sign_text", "-0"},
    {"sign_text", "-3"},
    {"sign_text", "3"},
    {"money", "-12.50"},
    {"money", "12.50"},
    {"money", "-0.00"},
    {"money", -0.0},
    {"money", -12.5},
    {"money", "-0.000"},
    {"money", 1.0},
    {"money_text", "-12.50"},
    {"money_text", "12.5"},
    {"wide_dec", "900719925474099.3"},
    {"wide_dec", 0.5},
    {"wide_text", "900719925474099.3"},
    {"signed_wide", -1_200_000},
    {"signed_wide", 1_200_000},
    {"signed_wide", {:bigint, -100_000_000_000_000_000_000}},
    {"signed_to", 12},
    {"signed_to", 13},
    {"signed_to", -13},
    {"cap_qty", 2},
    {"cap_qty", 3}
  ]

  @number_encodes [
    {"qty", {"qty", [350]}},
    {"qty", {"qty", [2000]}},
    {"qty", {"qty", [0]}},
    {"qty", {"qty", [1]}},
    {"qty", {"qty", [1000]}},
    {"qty", {"qty", [1_000_000]}},
    {"text", {"text", [350]}},
    {"text", {"text", [2000]}},
    {"text", {"text", [1]}},
    {"cents", {"cents", [1250]}},
    {"tiny", {"tiny", [1]}},
    {"sign", {"neg", [0]}},
    {"sign", {"pos", [0]}},
    {"sign", {"neg", [3]}},
    {"sign", {"pos", [3]}},
    {"sign_text", {"pos_text", [0]}},
    {"sign_text", {"neg_text", [3]}},
    {"money", {"owe", [1250]}},
    {"money", {"have", [0]}},
    {"money", {"owe", [0]}},
    {"money_text", {"owe_text", [1250]}},
    {"wide", {"wide_n", [100_000_000_000_000_000_000]}},
    {"wide", {"wide_n", [9_007_199_254_740_992]}},
    {"item", {"item", [360]}},
    {"item", {"item", [0]}},
    {"wide_text", {"wide_text", [9_007_199_254_740_993]}},
    {"wide_dec", {"wide_dec", [9_007_199_254_740_993]}},
    {"wide_dec", {"wide_dec", [15]}},
    {"signed_wide", {"neg_wide", [1_200_000]}},
    {"cap_qty", {"cap_qty", [2000]}}
  ]

  # JavaScript alone has NaN and the infinities. Each number shape refuses them.
  @number_non_finite [
    {"qty", "NaN", "not_decimal"},
    {"qty", "Infinity", "not_decimal"},
    {"qty", "-Infinity", "not_decimal"},
    {"wide_qty", "Infinity", "not_decimal"},
    {"text", "NaN", "not_decimal"},
    {"tiny", "-Infinity", "not_decimal"},
    {"money", "NaN", "not_decimal"},
    {"money", "Infinity", "not_decimal"},
    {"wide", "NaN", "not_integer"},
    {"wide", "Infinity", "not_integer"},
    {"plain", "-Infinity", "not_integer"},
    {"capped", "Infinity", "not_integer"},
    {"sign", "NaN", "not_integer"},
    {"sign", "-Infinity", "not_integer"},
    {"signed_wide", "Infinity", "not_integer"},
    {"item", "Infinity", "not_integer_string"},
    {"sign_text", "NaN", "not_integer_string"}
  ]

  @tag skip: @node_skip
  test "wide, decimal, and signed numbers agree with the Elixir codec" do
    dir = tmp()
    path = write!(dir, "num.muro", number_book())
    emit_path!(dir, "num")

    mod = Muro.JSReprNumberCross
    {:ok, ex} = Muro.emit_file(path, mod)
    [{^mod, _bin}] = Code.compile_string(ex)

    calls =
      Enum.map(@number_decodes, fn {name, input} ->
        "out.push(dec(num.decode_#{name}, #{js_input(input)}));"
      end) ++
        Enum.map(@number_encodes, fn {name, {ctor, fields}} ->
          args = Enum.map_join(fields, ", ", &"#{&1}n")
          "out.push(enc(num.encode_#{name}, T(#{Jason.encode!(ctor)}, #{args})));"
        end)

    non_finite =
      Enum.map(@number_non_finite, fn {name, lit, _reason} ->
        "nf.push(dec(num.decode_#{name}, #{lit}));"
      end)

    out =
      node!(dir, """
      import * as num from "./num.mjs";
      function box(v) {
        if (v === null) return { t: "nil" };
        if (typeof v === "boolean") return { t: "bool", v };
        if (typeof v === "bigint") return { t: "int", v: v.toString() };
        if (typeof v === "number") {
          if (Number.isNaN(v)) return { t: "nan" };
          if (v === Infinity) return { t: "inf" };
          if (v === -Infinity) return { t: "-inf" };
          if (Object.is(v, -0)) return { t: "negzero" };
          if (Number.isInteger(v)) return { t: "int", v: BigInt(v).toString() };
          const buf = new DataView(new ArrayBuffer(8));
          buf.setFloat64(0, v);
          return { t: "float", v: buf.getBigUint64(0).toString(16).padStart(16, "0") };
        }
        if (typeof v === "string") return { t: "str", v };
        if (Array.isArray(v)) return { t: "list", v: v.map(box) };
        if (v && typeof v === "object" && typeof v.tag === "string" && Array.isArray(v.fields)) {
          return { t: "ctor", tag: v.tag, v: v.fields.map(box) };
        }
        if (v && typeof v === "object" && typeof v.atom === "string") return { t: "atom", v: v.atom };
        throw new Error("unboxed " + typeof v);
      }
      function show(r, decode) {
        if (r && r.error) {
          const e = r.error;
          return { kind: "error", path: box(e.path), k: e.reason.k, value: box(e.reason.value) };
        }
        return { kind: "ok", value: box(decode ? r.ok.value : r.ok) };
      }
      function dec(f, v) {
        try { return show(f(v), true); } catch (e) { return { kind: "raised", value: String(e && e.message) }; }
      }
      function enc(f, v) {
        try { return show(f(v, num.muro_repr_table_new()), false); } catch (e) { return { kind: "raised", value: String(e && e.message) }; }
      }
      function T(tag, ...fields) { return { tag, fields }; }
      const out = [];
      #{Enum.join(calls, "\n")}
      const nf = [];
      #{Enum.join(non_finite, "\n")}
      console.log(JSON.stringify({ out, nf }));
      """)

    %{"out" => js_rows, "nf" => js_non_finite} = out |> String.trim() |> Jason.decode!()
    assert length(js_rows) == length(@number_decodes) + length(@number_encodes)

    {js_decodes, js_encodes} = Enum.split(js_rows, length(@number_decodes))

    @number_decodes
    |> Enum.zip(js_decodes)
    |> Enum.each(fn {{name, input}, js} ->
      elixir = elixir_decode(mod, name, input)

      case Map.get(host_decodes(), {name, input}) do
        nil ->
          assert elixir == js, """
          decode_#{name} #{inspect(input)}
          elixir: #{inspect(elixir)}
          js:     #{inspect(js)}
          """

        {want_elixir, want_js} ->
          assert elixir == want_elixir,
                 "decode_#{name} #{inspect(input)} elixir: #{inspect(elixir)}"

          assert js == want_js, "decode_#{name} #{inspect(input)} js: #{inspect(js)}"
      end
    end)

    @number_encodes
    |> Enum.zip(js_encodes)
    |> Enum.each(fn {{name, {ctor, fields}}, js} ->
      elixir = elixir_encode(mod, name, ctor, fields)

      if {name, ctor, fields} == {"wide_dec", "wide_dec", [9_007_199_254_740_993]} do
        # Elixir encode raises ArgumentError with the message not_exact_decimal.
        # JavaScript encode returns {error} with the same reason.
        assert elixir == %{"kind" => "raised", "value" => "not_exact_decimal"}

        assert js == %{
                 "kind" => "error",
                 "path" => %{"t" => "list", "v" => []},
                 "k" => "not_exact_decimal",
                 "value" => %{"t" => "int", "v" => "9007199254740993"}
               }
      else
        assert elixir == js, """
        encode_#{name} #{ctor} #{inspect(fields)}
        elixir: #{inspect(elixir)}
        js:     #{inspect(js)}
        """
      end
    end)

    @number_non_finite
    |> Enum.zip(js_non_finite)
    |> Enum.each(fn {{name, lit, reason}, js} ->
      assert js["kind"] == "error" and js["k"] == reason and
               js["path"] == %{"t" => "list", "v" => []},
             "decode_#{name} #{lit}: #{inspect(js)}"
    end)
  end

  # The documented places where the two hosts differ. Plain `integer` and
  # `integer string` are capped at 1_000_000 on JavaScript and open on Elixir.
  # A JavaScript number on `integer wide` and on a signed whole number is an
  # integer when it is a safe integer, so `1.0` is 1 there, while Elixir
  # refuses a float. A JavaScript number past 2^53 - 1 is not an exact
  # integer, so `integer wide` refuses it, while the same magnitude as a
  # bigint is accepted on both.
  defp host_decodes do
    empty_path = %{"t" => "list", "v" => []}

    refused = fn k, v ->
      %{"kind" => "error", "path" => empty_path, "k" => k, "value" => v}
    end

    int = fn n -> %{"t" => "int", "v" => n} end

    ok = fn tag, n ->
      %{"kind" => "ok", "value" => %{"t" => "ctor", "tag" => tag, "v" => [int.(n)]}}
    end

    %{
      {"plain", 1_000_001} =>
        {ok.("plain", "1000001"), refused.("nat_too_large", int.("1000001"))},
      {"old_text", "1000001"} =>
        {ok.("old_text", "1000001"), refused.("nat_too_large", %{"t" => "str", "v" => "1000001"})},
      {"wide", 1.0} => {refused.("not_integer", int.("1")), ok.("wide_n", "1")},
      {"sign", 1.0} => {refused.("not_integer", int.("1")), ok.("pos", "1")},
      {"wide", 9_007_199_254_740_992} =>
        {ok.("wide_n", "9007199254740992"), refused.("not_integer", int.("9007199254740992"))}
    }
  end

  defp js_input({:bigint, n}), do: "#{n}n"
  defp js_input(n) when is_integer(n), do: Integer.to_string(n)

  defp js_input(f) when is_float(f) do
    hex = Base.encode16(<<f::float-64-big>>, case: :lower)

    "(() => { const b = new DataView(new ArrayBuffer(8)); b.setBigUint64(0, 0x#{hex}n); return b.getFloat64(0); })()"
  end

  defp js_input(s) when is_binary(s), do: Jason.encode!(s)
  defp js_input(b) when is_boolean(b), do: Atom.to_string(b)

  defp elixir_decode(mod, name, input) do
    input =
      case input do
        {:bigint, n} -> n
        other -> other
      end

    case apply(mod, :"decode_#{name}", [input]) do
      {:ok, value, _table} -> %{"kind" => "ok", "value" => ex_box(value)}
      {:error, {path, reason}} -> ex_error(path, reason)
    end
  rescue
    e -> %{"kind" => "raised", "value" => Exception.message(e)}
  end

  defp elixir_encode(mod, name, ctor, fields) do
    value = List.to_tuple([String.to_atom(ctor) | fields])

    try do
      wire = apply(mod, :"encode_#{name}", [value, %{by_name: %{}, by_index: %{}}])
      %{"kind" => "ok", "value" => ex_box(wire)}
    rescue
      e -> %{"kind" => "raised", "value" => Exception.message(e)}
    end
  end

  defp ex_error(path, reason) when is_atom(reason) do
    %{"kind" => "error", "path" => ex_box(path), "k" => Atom.to_string(reason), "value" => nil}
  end

  defp ex_error(path, reason) when is_tuple(reason) do
    [k | args] = Tuple.to_list(reason)
    value = if args == [], do: nil, else: ex_box(hd(args))
    %{"kind" => "error", "path" => ex_box(path), "k" => Atom.to_string(k), "value" => value}
  end

  defp ex_box(nil), do: %{"t" => "nil"}
  defp ex_box(b) when is_boolean(b), do: %{"t" => "bool", "v" => b}
  defp ex_box(n) when is_integer(n), do: %{"t" => "int", "v" => Integer.to_string(n)}

  defp ex_box(f) when is_float(f) do
    cond do
      <<f::float-64-big>> == <<-0.0::float-64-big>> ->
        %{"t" => "negzero"}

      f == Float.round(f) and abs(f) <= 9_007_199_254_740_991 ->
        %{"t" => "int", "v" => Integer.to_string(trunc(f))}

      true ->
        %{"t" => "float", "v" => Base.encode16(<<f::float-64-big>>, case: :lower)}
    end
  end

  defp ex_box(s) when is_binary(s), do: %{"t" => "str", "v" => s}
  defp ex_box(a) when is_atom(a), do: %{"t" => "atom", "v" => Atom.to_string(a)}
  defp ex_box(l) when is_list(l), do: %{"t" => "list", "v" => Enum.map(l, &ex_box/1)}

  defp ex_box(t) when is_tuple(t) do
    [tag | fields] = Tuple.to_list(t)
    %{"t" => "ctor", "tag" => Atom.to_string(tag), "v" => Enum.map(fields, &ex_box/1)}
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

  defp round_book do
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

  defp emit_example!(dir, name) do
    File.cp!(Path.join("examples", name <> ".muro"), Path.join(dir, name <> ".muro"))
    emit_path!(dir, name)
  end

  defp emit_src!(dir, name, src) do
    write!(dir, name <> ".muro", src)
    emit_path!(dir, name)
  end

  defp emit_path!(dir, name) do
    assert {:ok, [mjs, dts, dmts]} = Muro.emit_js(Path.join(dir, name <> ".muro"))
    assert File.read!(dmts) == File.read!(dts)
    {File.read!(mjs), File.read!(dts)}
  end

  defp load_example!(path) do
    assert {:ok, book} = Muro.Load.file(path)
    Prelude.for_emit(book)
  end

  defp node!(dir, script) do
    path = Path.join(dir, "_drv.mjs")
    File.write!(path, script)

    {out, status} =
      System.cmd(@node, [path],
        cd: dir,
        stderr_to_stdout: true,
        env: [{"NO_COLOR", nil}, {"FORCE_COLOR", nil}]
      )

    assert status == 0, out
    out
  end

  defp write!(dir, name, src) do
    path = Path.join(dir, name)
    File.write!(path, src)
    path
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_js_repr_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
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

  defp bool_only_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    repr Bool := boolean
    """
  end

  defp open_only_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data Grant : Type where
      grant : Bool → Grant
    repr Bool := boolean
    repr Grant := map open { "read" => Bool }
    """
  end

  defp closed_only_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data Grant : Type where
      grant : Bool → Grant
    repr Bool := boolean
    repr Grant := map { "read" => Bool }
    """
  end

  defp vocab_src do
    """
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
    data Row : Type where
      row : Nat → Maybe Bool → Maybe Nat → Row
    data Open : Type where
      open : Nat → Open
    data Tree : Type where
      leaf : Tree
      node : Nat → Tree → Tree → Tree
    data Shape : Type where
      circle : Nat → Shape
      square : Nat → Shape
      empty : Shape
    data Flag : Type where
      flag : Flag
    data Tags : Type where
      yes : Tags
      no : Tags
    data Marked : Type where
      marked : Nat → Marked
    data Inner : Type where
      inner : Nat → Inner
    data Nested : Type where
      nested : Inner → Nested
    data Box : Type where
      box : List Nat → Box
    data Soft : Type where
      soft : Maybe Bool → Soft
    repr Bool := boolean
    repr Bag := list integer
    repr Pair := tuple { integer, boolean }
    repr Row := map { "id" => integer, "flag" => optional Bool, "note" => nullable integer }
    repr Open := map open { "id" => integer }
    repr Tree := leaf => nil | node => tuple { integer, Tree, Tree }
    repr Shape := circle => map { "kind" => "circle", "r" => integer }
                | square => map { "kind" => "square", "side" => integer }
                | empty => nil
    repr Flag := :yes
    repr Tags := yes => :yes | no => "no"
    repr Marked := tuple { :ok, integer }
    repr Inner := map { "n" => integer }
    repr Nested := map { "in" => Inner }
    repr Box := map { "xs" => list integer }
    repr Soft := map { "flag" => optional nullable Bool }
    repr Nat := integer
    """
  end

  defp ambig_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data Maybe (A : Type) : Type where
      nothing : Maybe A
      just : A → Maybe A
    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A
    data Grant : Type where
      grant : Maybe Bool → Grant
    data ChoiceGrant : Type where
      choice_grant : Maybe Bool → ChoiceGrant
      choice_none : ChoiceGrant
    data AtomGrant : Type where
      atom_grant : Maybe Bool → AtomGrant
    data Both : Type where
      both : Bool → Bool → Both
    data Many : Type where
      many : Maybe Bool → Maybe Bool → Maybe Bool → Many
    data AtomMany : Type where
      atom_many : Maybe Bool → Maybe Bool → AtomMany
    data Child : Type where
      child : Maybe Bool → Child
    data Parent : Type where
      parent : Child → Parent
    data Grand : Type where
      grand : Parent → Grand
    data Kids : Type where
      kids : List Child → Kids
    data Closed : Type where
      closed : Maybe Bool → Closed
    data Bag : Type where
      bag : List (Nat × Bool) → Bag
    data Tag : Type where
      tag : Bool → Tag
    data AtomTag : Type where
      atom_tag : Bool → AtomTag
    data Node : Type where
      node_grant : Maybe Bool → Node
      node_none : Node
    data Hold : Type where
      hold : Node → Hold
    repr Bool := boolean
    repr Grant := map open { "read" => optional Bool }
    repr ChoiceGrant := choice_grant => map open { "read" => optional Bool } | choice_none => nil
    repr AtomGrant := map open { :read => optional Bool }
    repr Both := map open { "read" => Bool, :read => Bool }
    repr Many := map open { "read" => optional Bool, "write" => optional Bool, "admin" => optional Bool }
    repr AtomMany := map open { :write => optional Bool, :read => optional Bool }
    repr Child := map open { "read" => optional Bool }
    repr Parent := map open { "child" => Child }
    repr Grand := map open { "parent" => Parent }
    repr Kids := list Child
    repr Closed := map { "read" => optional Bool }
    repr Bag := map_of integer => boolean
    repr Tag := map open { "kind" => "circle", "ok" => Bool }
    repr AtomTag := map open { :kind => :yes, :ok => Bool }
    repr Node := node_grant => map open { "read" => optional Bool } | node_none => nil
    repr Hold := tuple { Node else node_none }
    """
  end

  defp wide_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data Maybe (A : Type) : Type where
      nothing : Maybe A
      just : A → Maybe A
    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A
    data Key : Type where
      named : Nat → Key
      wild : Key
    data Wrap : Type where
      wrap : Nat → Wrap
    data Names : Type where
      names : List Nat → Names
    data Twin : Type where
      twin : Nat → Nat → Twin
    data Rec : Type where
      rec : Nat → Nat → Rec
    data Link : Type where
      link : List (Nat × Nat) → Link
    data Item : Type where
      item : Nat → Bool → Item
    data Rows : Type where
      rows : List Item → Rows
    data Bag : Type where
      bag : List (Nat × Bool) → Bag
    data NatMap : Type where
      natmap : List (Nat × Bool) → NatMap
    data Fall : Type where
      fall : Bool → Fall
    data Count : Type where
      count : Nat → Count
    data Flag : Type where
      no : Flag
      yes : Nat → Flag
    data Hold : Type where
      hold : Flag → Hold
    data Row : Type where
      row : Maybe Bool → Row
    data Soft : Type where
      soft : Maybe Bool → Soft
    data Plain : Type where
      plain : Maybe Bool → Plain
    data Need : Type where
      need : Bool → Need
    data Collide : Type where
      collide : List (Nat × Bool) → Collide
    data Bit : Type where
      d1 : Bit → Bit
      z : Bit
      d2 : Bit → Bit
    data Token : Type where
      token : Bit → Token
    data Codes : Type where
      codes : List Bit → Codes
    data Dict : Type where
      dict : List (Bit × Bool) → Dict
    repr Bool := boolean
    repr Nat := integer
    repr Key := named => interned string | wild => "*"
    repr Wrap := interned string
    repr Names := list interned string
    repr Twin := tuple { interned string, interned string }
    repr Rec := map { "z" => interned string, "a" => interned string }
    repr Link := map_of interned string => interned string
    repr Rows := map_of integer => boolean
    repr Bag := map_of integer => boolean
    repr NatMap := map_of interned string => boolean
    repr Fall := tuple { boolean else false }
    repr Count := tuple { integer else 0 }
    repr Flag := no => nil | yes => map { "n" => integer }
    repr Hold := tuple { Flag else no }
    repr Row := map { "b" => optional (boolean else false) }
    repr Soft := nullable (boolean else false)
    repr Plain := map { "b" => optional Bool }
    repr Need := map { "b" => boolean else false }
    repr Collide := map_of (integer else 0) => boolean
    repr Token := interned string
    repr Codes := list interned string
    repr Dict := map_of interned string => boolean
    """
  end

  defp named_src do
    """
    data Count : Type where
      count : Nat → Count
      zero : Count
    data Hold : Type where
      hold : Count → Hold
    repr Count := count => integer | zero => nil
    repr Hold := tuple { Count else zero }
    """
  end

  defp box_src do
    """
    data Box : Type where
      box : Nat → Box
    repr Box := tuple { integer else 0 }
    """
  end

  defp limit_src do
    """
    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A
    data Names : Type where
      names : List Nat → Names
    repr Names := list interned string
    """
  end

  defp probe_src do
    """
    data Bool : Type where
      true : Bool
      false : Bool
    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A
    data Names : Type where
      names : List Nat → Names
    data Wrap : Type where
      wrap : Nat → Wrap
    data NatMap : Type where
      natmap : List (Nat × Bool) → NatMap
    data Bag : Type where
      bag : List (Nat × Bool) → Bag
    data Flag : Type where
      no : Flag
      yes : Nat → Flag
    data Same : Type where
      same : List (Flag × Bool) → Same
    data Collide : Type where
      collide : List (Nat × Bool) → Collide
    data Bit : Type where
      d1 : Bit → Bit
      z : Bit
      d2 : Bit → Bit
    data Dict : Type where
      dict : List (Bit × Bool) → Dict
    repr Bool := boolean
    repr Nat := integer
    repr Names := list interned string
    repr Wrap := interned string
    repr NatMap := map_of interned string => boolean
    repr Bag := map_of integer => boolean
    repr Flag := no => nil | yes => integer
    repr Same := map_of (Flag else no) => boolean
    repr Collide := map_of (integer else 0) => boolean
    repr Dict := map_of interned string => boolean
    """
  end

  defp table_names(%{by_index: by_index}) do
    by_index
    |> Enum.sort_by(fn {index, _name} -> index end)
    |> Enum.map(fn {_index, name} -> name end)
  end
end
