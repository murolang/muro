defmodule Muro.EmitJSNativeTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  # Resolved when this file is compiled. Mix does not recompile because
  # PATH or CI changed. GitHub Actions sets CI. A missing node fails the
  # file in that case. The host runs still skip when CI is unset.
  @node System.find_executable("node")

  @tsc (case System.find_executable("tsc") do
          path when is_binary(path) ->
            path

          nil ->
            bin = Path.join(Muro.TestTmp.shared_dir(), "muro-tsc/node_modules/.bin/tsc")

            cond do
              File.regular?(bin) ->
                bin

              is_nil(System.find_executable("npm")) or is_nil(@node) ->
                nil

              true ->
                prefix = Path.join(Muro.TestTmp.shared_dir(), "muro-tsc")
                File.mkdir_p!(prefix)

                case System.cmd(
                       "npm",
                       [
                         "install",
                         "--prefix",
                         prefix,
                         "typescript@5",
                         "--no-save",
                         "--no-package-lock",
                         "--silent"
                       ],
                       stderr_to_stdout: true
                     ) do
                  {_out, 0} -> if(File.regular?(bin), do: bin)
                  _other -> nil
                end
            end
        end)

  if System.get_env("CI") && is_nil(@node) do
    raise "node is required when CI is set and was not found on PATH"
  end

  if System.get_env("CI") && is_nil(@tsc) do
    raise "tsc is required when CI is set and was not found on PATH"
  end

  @node_skip if(is_nil(@node), do: "node not on PATH", else: false)
  @tsc_skip if(is_nil(@node) or is_nil(@tsc), do: "node or tsc not on PATH", else: false)

  @host """
  data Bool : Type where
    true  : Bool
    false : Bool

  data List (A : Type) : Type where
    nil  : List A
    cons : A → List A → List A

  data Maybe (A : Type) : Type where
    nothing : Maybe A
    just    : A → Maybe A

  data Name : Type where
    nobits : Name
    bit0   : Name → Name
    bit1   : Name → Name

  data F : Type where
    c : F

  def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
    λ (n : Nat) → λ (m : Nat) →
      match n motive (λ _ → Nat)
        | 0 => m
        | suc np => suc (plus np m)

  def idn : run Π (n : Nat) → Nat :=
    λ (n : Nat) → n

  def neg : run Π (b : Bool) → Bool :=
    λ (b : Bool) →
      match b motive (λ _ → Bool)
        | true => false
        | false => true

  def yes : run Bool := true

  def len : run Π (-A : Type) → Π (xs : List A) → Nat :=
    λ (-A : Type) → λ (xs : List A) →
      match xs motive (λ _ → Nat)
        | nil => 0
        | cons _ as => suc (len A as)

  def keep : run Π (xs : List Bool) → List Bool :=
    λ (xs : List Bool) → xs

  def id : run Π (s : String) → String :=
    λ (s : String) → s

  def who : run Π (n : Name) → Name :=
    λ (n : Name) → n

  def top : run Π (n : Name) → Bool :=
    λ (n : Name) →
      match n motive (λ _ → Bool)
        | nobits => false
        | bit0 _ => false
        | bit1 _ => true

  def swap : run Π (p : Nat × Bool) → Bool × Nat :=
    λ (p : Nat × Bool) → let (n, b) = p in (b, n)

  def u : run Unit := tt

  def echo : run Π (x : Unit) → Unit :=
    λ (x : Unit) → x

  def byte : run U8 := toU8 7

  def miss : run Opt U8 := wnone

  def hit : run Opt U8 := wsome (toU8 9)

  def peek : run Π (o : Opt U8) → Opt U8 :=
    λ (o : Opt U8) → o

  def tag : run Atom := :hello

  def f : run F := c

  def none : run Maybe Bool := nothing

  def ghost : run Π (-n : Nat) → Nat :=
    λ (-n : Nat) → 0

  def apply : run Π (f : Nat → Nat) → Π (n : Nat) → Nat :=
    λ (f : Nat → Nat) → λ (n : Nat) → f n

  def two : run Nat := 2
  """

  test "a host wrapper is appended and the image export stays" do
    dir = tmp()
    {source, types} = emit_src!(dir, "host", @host)
    {pre, native} = split_native!(source)
    {type_pre, type_native} = split_native!(types)

    assert File.read!(Path.join(dir, "host.d.mts")) == types
    refute pre =~ "__js"
    refute pre =~ "muro__js_"
    refute pre =~ "export const "
    refute pre =~ "decode_"
    refute pre =~ "muro_repr_"
    assert pre =~ "export function plus(n, m)"
    assert pre =~ "export function f("
    assert pre =~ "export function apply("
    assert pre =~ "export function none("
    assert pre =~ "export function ghost("
    assert native =~ "export function plus__js(n, m)"
    assert native =~ "const muro__js_ret = plus("
    refute native =~ "plus__r("
    refute native =~ "export const "
    refute native =~ "decode_"
    refute native =~ "muro_repr_"

    assert type_pre =~ "export function plus(n: Nat, m: Nat): Nat;"
    assert type_pre =~ "export function f(): F;"
    assert type_pre =~ "export type Nat = bigint;"
    assert type_pre =~ "Nat is a bigint. A host passes 4n, not 4."
    refute type_pre =~ "__js"

    assert type_native =~
             "export function plus__js(n: number | bigint, m: number | bigint): number | bigint;"

    assert type_native =~ "export function idn__js(n: number | bigint): number | bigint;"

    assert type_native =~ "export function neg__js(b: boolean): boolean;"
    assert type_native =~ "export function yes__js(): boolean;"
    assert type_native =~ "export function len__js<A>(xs: readonly A[]): number | bigint;"
    assert type_native =~ "export function keep__js(xs: readonly boolean[]): readonly boolean[];"
    assert type_native =~ "export function id__js(s: string): string;"
    assert type_native =~ "export function who__js(n: string): string;"
    assert type_native =~ "export function top__js(n: string): boolean;"

    assert type_native =~
             "export function swap__js(p: readonly [(number | bigint), boolean]): readonly [boolean, (number | bigint)];"

    assert type_native =~ "export function u__js(): null;"
    assert type_native =~ "export function echo__js(x: null): null;"
    assert type_native =~ "export function byte__js(): bigint;"

    assert type_native =~
             "export function hit__js(): ({ readonly k: \"none\" }) | ({ readonly k: \"some\"; readonly v: bigint });"

    assert type_native =~ "export function tag__js(): string;"
    assert type_native =~ "export function two__js(): number | bigint;"
    refute types =~ "export function f__js"
    refute types =~ "export function none__js"
    refute types =~ "export function ghost__js"
    refute types =~ "export function apply__js"
    refute type_native =~ "unknown"

    book = load!(Path.join(dir, "host.muro"))
    assert {:ok, outline} = Muro.Emit.JS.outline(book, "host")
    assert "plus__js" in outline.names
    assert "export function plus__js(n, m)" in outline.clauses

    refute Enum.any?(outline.signatures, fn sig ->
             String.ends_with?(sig.name, "__js") or String.ends_with?(sig.source, "__js")
           end)
  end

  test "a session book with no run gains no wrapper section" do
    dir = tmp()
    {source, types} = emit_example!(dir, "ping")
    refute source =~ "// JavaScript values"
    refute source =~ "__js"
    refute types =~ "__js"
    assert source =~ "export const ping ="
  end

  test "a name that is already bound is omitted, and a helper collision omits the section" do
    dir = tmp()

    {source, types} =
      emit_src!(dir, "clash", """
      def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
        λ (n : Nat) → λ (m : Nat) →
          match n motive (λ _ → Nat)
            | 0 => m
            | suc np => suc (plus np m)

      def plus__js : run Π (n : Nat) → Nat :=
        λ (n : Nat) → n
      """)

    assert occurrences(source, "export function plus__js(") == 1
    assert source =~ "export function plus__js__js("
    refute source =~ "export function plus__js__js__js("
    assert types =~ "export function plus__js(n: Nat): Nat;"
    assert types =~ "export function plus__js__js(n: number | bigint): number | bigint;"
    refute types =~ "export function plus__js(n: number | bigint, m: number | bigint)"

    {blocked, _} =
      emit_src!(dir, "blocked", """
      def muro__js_unwrap : run Nat := 0

      def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
        λ (n : Nat) → λ (m : Nat) →
          match n motive (λ _ → Nat)
            | 0 => m
            | suc np => suc (plus np m)
      """)

    refute blocked =~ "// JavaScript values"
    refute blocked =~ "export function plus__js("
    assert blocked =~ "export function plus("
    assert blocked =~ "export function muro__js_unwrap("
  end

  test "an unspellable repr wire is omitted and the image export stays" do
    dir = tmp()

    {open, _} =
      emit_src!(dir, "open", """
      data Open : Type where
        open : Nat → Open
      repr Open := map open { "id" => integer }
      def idb : run Π (b : Open) → Open :=
        λ (b : Open) → b
      """)

    refute open =~ "idb__js"
    assert open =~ "export function idb("
    assert open =~ "export function decode_open("

    {flag, _} =
      emit_src!(dir, "flag", """
      data Flag : Type where
        flag : Flag
      repr Flag := :yes
      def paint : run Flag := flag
      """)

    refute flag =~ "paint__js"
    assert flag =~ "export function paint("
    assert flag =~ "export function decode_flag("

    {tree, _} =
      emit_src!(dir, "tree", """
      data Tree : Type where
        leaf : Tree
        node : Nat → Tree → Tree → Tree
      repr Tree := leaf => nil | node => tuple { integer, Tree, Tree }
      def idt : run Π (t : Tree) → Tree :=
        λ (t : Tree) → t
      """)

    refute tree =~ "idt__js"
    assert tree =~ "export function idt("
    assert tree =~ "export function decode_tree("

    {bag, _} =
      emit_src!(dir, "bag", """
      data Bool : Type where
        true : Bool
        false : Bool
      data List (A : Type) : Type where
        nil : List A
        cons : A → List A → List A
      data Bag : Type where
        bag : List (Nat × Bool) → Bag
      repr Bag := map_of integer => boolean
      def idbag : run Π (b : Bag) → Bag :=
        λ (b : Bag) → b
      """)

    refute bag =~ "idbag__js"
    assert bag =~ "export function idbag("
    assert bag =~ "export function decode_bag("
  end

  @tag skip: @node_skip
  test "node calls the wrappers with plain values and they agree with the image" do
    dir = tmp()
    emit_src!(dir, "host", @host)

    bits =
      File.read!(Path.join(dir, "host.mjs"))
      |> String.replace("function muro__js_name_in(", "export function muro__js_name_in(",
        global: false
      )

    File.write!(Path.join(dir, "host_bits.mjs"), bits)

    node!(dir, """
    import * as m from "./host.mjs";
    import { muro__js_name_in } from "./host_bits.mjs";

    function check(cond, msg) { if (!cond) throw new Error(msg); }
    function same(a, b) {
      if (typeof a === "bigint" || typeof b === "bigint") return a === b;
      if (Object.is(a, b)) return true;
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
    function throws(fn, message) {
      try { fn(); throw new Error("did not throw"); }
      catch (e) {
        check(e instanceof TypeError, String(e));
        check(e.message === message, e.message);
      }
    }
    function tagsOf(node) {
      const tags = [];
      let cur = node;
      while (cur && cur.tag !== "nobits") {
        tags.push(cur.tag);
        cur = cur.fields[0];
      }
      tags.push("nobits");
      return tags;
    }

    check(m.plus__js(2, 3) === 5, "plus number");
    check(m.plus__js(2n, 3n) === 5, "plus bigint in, number out");
    check(m.plus(2n, 3n) === 5n, "image plus");
    check(m.plus(2n, 3n) === BigInt(m.plus__js(2, 3)), "plus agrees");
    check(m.plus__js(0, 0) === 0, "zero");
    check(m.plus__js(-0, 1) === 1, "negative zero");
    check(m.idn__js(Number.MAX_SAFE_INTEGER) === Number.MAX_SAFE_INTEGER, "max safe");
    const big = 2n ** 60n;
    check(typeof m.idn__js(big) === "bigint", "large is bigint");
    check(m.idn__js(big) === m.idn(big), "large agrees");
    check(m.idn(4n) === 4n && m.idn__js(4) === 4, "idn small");
    check(m.two__js() === 2, "two");
    check(m.two() === 2n, "image two");

    check(m.neg__js(true) === false, "neg");
    check(m.neg__js(false) === true, "neg false");
    check(m.yes__js() === true, "yes");
    check(same(m.neg({ tag: "true", fields: [] }), { tag: "false", fields: [] }), "image neg");
    check(m.keep__js([true, false]) && same(m.keep__js([true, false]), [true, false]), "keep");
    check(same(m.keep__js([]), []), "empty list");
    check(m.len__js([1, 2, 3]) === 3, "len numbers");
    check(m.len__js(["a", "b"]) === 2, "len strings");
    check(m.len__js([]) === 0, "len empty");
    const nil = { tag: "nil", fields: [] };
    const cons = (a, b) => ({ tag: "cons", fields: [a, b] });
    const spine = cons(1, cons(2, cons(3, nil)));
    check(m.len(spine) === 3n, "image len");
    check(m.len(spine) === BigInt(m.len__js([1, 2, 3])), "len agrees");

    check(m.id__js("hello") === "hello", "string");
    check(m.id__js("") === "", "empty string");
    check(m.id__js("é") === "é", "accent");
    check(m.id__js("😀") === "😀", "emoji");
    check(same(m.id({ string: "hello" }), { string: "hello" }), "image string");
    check(m.tag__js() === "hello", "atom");
    check(m.tag() === "hello", "image atom");

    check(m.who__js("") === "", "empty name");
    check(m.who__js("A") === "A", "name A");
    check(m.who__js("é") === "é", "name accent");
    check(m.who__js("😀") === "😀", "name emoji");
    const built = muro__js_name_in("A", null, { z: "nobits", b0: "bit0", b1: "bit1" });
    check(same(tagsOf(built.ok.value), ["bit0", "bit1", "bit0", "bit0", "bit0", "bit0", "bit0", "bit1", "nobits"]), "A bits");
    const accent = muro__js_name_in("é", null, { z: "nobits", b0: "bit0", b1: "bit1" });
    check(same(tagsOf(accent.ok.value), [
      "bit1", "bit1", "bit0", "bit0", "bit0", "bit0", "bit1", "bit1",
      "bit1", "bit0", "bit1", "bit0", "bit1", "bit0", "bit0", "bit1",
      "nobits"
    ]), "é bits");
    check(m.top__js("A") === false, "A outermost is bit0");
    check(m.top__js("é") === true, "é outermost is bit1");
    check(m.top__js("") === false, "empty outermost is nobits");
    check(same(m.who(built.ok.value), built.ok.value), "image who");

    check(same(m.swap__js([1, true]), [true, 1]), "swap");
    check(same(m.swap__js([2n, false]), [false, 2]), "swap bigint");
    check(m.u__js() === null, "unit");
    check(m.echo__js(null) === null, "unit in");
    check(m.u() === null, "image unit");
    check(m.byte__js() === 7n, "u8");
    check(m.byte() === 7n, "image u8");
    check(same(m.hit__js(), { k: "some", v: 9n }), "some");
    check(same(m.miss__js(), { k: "none" }), "none");
    check(same(m.peek__js({ k: "some", v: 9n }), { k: "some", v: 9n }), "peek");
    check(same(m.peek__js({ k: "none" }), { k: "none" }), "peek none");
    check(same(m.hit(), { k: "some", v: 9n }), "image hit");

    throws(() => m.plus__js(1.5, 0), "plus__js: not_integer");
    throws(() => m.plus__js(Number.NaN, 0), "plus__js: not_integer");
    throws(() => m.plus__js(Number.MAX_SAFE_INTEGER + 1, 0), "plus__js: not_integer");
    throws(() => m.plus__js(-1, 0), "plus__js: negative_integer");
    throws(() => m.plus__js(-1n, 0n), "plus__js: negative_integer");
    throws(() => m.neg__js(1), "neg__js: not_boolean");
    throws(() => m.neg__js("true"), "neg__js: not_boolean");
    throws(() => m.len__js("no"), "len__js: not_list");
    throws(() => m.keep__js(["no"]), "keep__js: not_boolean");
    throws(() => m.who__js("\\uD800"), "who__js: not_string");
    throws(() => m.id__js(1), "id__js: not_string");
    throws(() => m.swap__js([1]), "swap__js: not_tuple");
    throws(() => m.swap__js(1), "swap__js: not_tuple");
    throws(() => m.echo__js(0), "echo__js: not_null");
    throws(() => m.peek__js(1), "peek__js: bad_value");
    throws(() => m.peek__js({ k: "some", v: 1 }), "peek__js: not_integer");
    """)
  end

  @tag skip: @node_skip
  test "a repr is the boundary, and a builtin Nat has no million cap" do
    dir = tmp()
    emit_example!(dir, "repr")
    emit_example!(dir, "repr_names")

    emit_src!(dir, "capped", """
    repr Nat := integer
    def idn : run Π (n : Nat) → Nat :=
      λ (n : Nat) → n
    """)

    emit_example!(dir, "bytes")
    emit_example!(dir, "fnv_slice")

    node!(dir, """
    import * as repr from "./repr.mjs";
    import * as names from "./repr_names.mjs";
    import * as capped from "./capped.mjs";
    import * as bytes from "./bytes.mjs";
    import * as fnv from "./fnv_slice.mjs";

    function check(cond, msg) { if (!cond) throw new Error(msg); }
    function same(a, b) {
      if (typeof a === "bigint" || typeof b === "bigint") return a === b;
      if (Object.is(a, b)) return true;
      if (a instanceof Uint8Array || b instanceof Uint8Array) {
        if (!(a instanceof Uint8Array) || !(b instanceof Uint8Array) || a.length !== b.length) return false;
        for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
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
    function throws(fn, message) {
      try { fn(); throw new Error("did not throw"); }
      catch (e) {
        check(e instanceof TypeError, String(e) + " want " + message);
        check(e.message === message, e.message + " want " + message);
      }
    }
    function took(r) {
      if (!r || typeof r !== "object" || !Object.hasOwn(r, "ok")) throw new Error("expected ok");
      return r.ok;
    }

    const row = { id: 3, enabled: true };
    const toggled = repr.toggle__js(row);
    check(same(toggled, { id: 3, enabled: false }), "toggle");
    const dec = took(repr.decode_entry(row));
    const enc = repr.encode_entry(repr.toggle(dec.value), dec.table);
    check(Object.hasOwn(enc, "ok") && same(enc.ok, toggled), "toggle agrees");
    check(repr.describe__js({ id: 3 }) === null, "describe null");
    const missing = took(repr.decode_entry({ id: 3 }));
    const described = repr.encode_outcome(repr.describe(missing.value), missing.table);
    check(Object.hasOwn(described, "ok") && described.ok === null, "describe encode null");
    check(same(repr.widen__js({ kind: "circle", r: 1 }), { kind: "circle", r: 2 }), "widen");
    check(repr.widen__js(null) === null, "widen empty");
    const shape = took(repr.decode_shape({ kind: "circle", r: 1 }));
    const wide = repr.encode_shape(repr.widen(shape.value), shape.table);
    check(same(wide.ok, repr.widen__js({ kind: "circle", r: 1 })), "widen agrees");
    check(typeof repr.flip === "function", "flip image");
    check(repr.flip__js === undefined, "flip wrapper omitted");
    throws(() => repr.toggle__js({ id: "x" }), "toggle__js: not_integer");
    throws(() => repr.toggle__js(null), "toggle__js: not_map");

    check(names.plus__js(2, 3) === 5, "names plus builtin");
    check(names.plus__js(1_000_001, 0) === 1_000_001, "builtin nat has no million cap");
    const wire = { "*": [{ relation: "*", read: true }], auth: [{ relation: "token", read: false }] };
    check(names.count_entries__js(wire) === 2, "count");
    const named = took(names.decode_template(wire));
    check(names.count_entries(named.value) === 2n, "image count");
    check(names.count_entries(named.value) === BigInt(names.count_entries__js(wire)), "count agrees");
    const off = names.reads_off__js(wire);
    check(same(off, { "*": [{ relation: "*", read: false }], auth: [{ relation: "token", read: false }] }), "reads off");
    const offEnc = names.encode_template(names.reads_off(named.value), named.table);
    check(same(offEnc.ok, off), "reads off agrees");
    check(same(names.off_entry__js({ relation: "*", read: true }), { relation: "*", read: false }), "off entry");
    check(names.count_list__js([{ relation: "*", read: true }, { relation: "token" }]) === 2, "count list");
    check(names.offs__js === undefined, "offs omitted");
    check(names.off_binding__js === undefined, "binding omitted");
    check(names.count_bindings__js === undefined, "count bindings omitted");
    check(names.count_binding__js === undefined, "count binding omitted");
    throws(() => names.count_entries__js(1), "count_entries__js: not_map");

    check(capped.idn__js(3) === 3, "repr nat");
    check(capped.idn(3n) === 3n, "image repr nat");
    check(capped.idn(3n) === BigInt(capped.idn__js(3)), "repr nat agrees");
    throws(() => capped.idn__js(1_000_001), "idn__js: nat_too_large");
    throws(() => capped.idn__js(-1), "idn__js: negative_integer");

    check(bytes.n_hello__js() === 5n && bytes.n_hello() === 5n, "bytes len");
    check(same(bytes.hello__js(), bytes.hello()), "hello bytes");
    check(bytes.yes__js() === true && bytes.yes() === true, "bytes bool");
    check(same(bytes.at0__js(), bytes.at0()) && bytes.at0__js().v === 97n, "at0");
    check(bytes.sum2__js() === bytes.sum2() && bytes.sum2__js() === 3n, "sum2");
    const a = new Uint8Array([97]);
    check(fnv.hash__js(a) === fnv.hash(a), "hash agrees");
    check(fnv.hash__js(a) === fnv.hashA(), "hash a");
    check(typeof fnv.hash__js(a) === "bigint", "hash bigint");
    throws(() => fnv.hash__js(1), "hash__js: not_bytes");
    throws(() => fnv.hash__js([97]), "hash__js: not_bytes");
    """)
  end

  @tag skip: @tsc_skip
  test "strict TypeScript type-checks a host call with no cast" do
    dir = tmp()
    emit_src!(dir, "host", @host)
    emit_example!(dir, "repr")

    for resolution <- ~w(bundler node16) do
      project = Path.join(dir, resolution)
      File.mkdir_p!(project)
      File.cp!(Path.join(dir, "host.mjs"), Path.join(project, "host.mjs"))
      File.cp!(Path.join(dir, "host.d.mts"), Path.join(project, "host.d.mts"))
      File.cp!(Path.join(dir, "host.d.ts"), Path.join(project, "host.d.ts"))
      File.cp!(Path.join(dir, "repr.mjs"), Path.join(project, "repr.mjs"))
      File.cp!(Path.join(dir, "repr.d.mts"), Path.join(project, "repr.d.mts"))
      File.cp!(Path.join(dir, "repr.d.ts"), Path.join(project, "repr.d.ts"))

      File.write!(Path.join(project, "use.mts"), """
      import { plus, plus__js, neg__js, len__js, keep__js, id__js, who__js, u__js, swap__js, byte__js, hit__js, tag__js } from "./host.mjs";
      import { toggle__js, describe__js, widen__js, flip } from "./repr.mjs";

      const n: number | bigint = plus__js(2, 3);
      const m: number | bigint = plus__js(2n, 3n);
      const image: bigint = plus(2n, 3n);
      const bit: boolean = neg__js(true);
      const count: number | bigint = len__js([1, 2, 3]);
      const texts: number | bigint = len__js(["a", "b"]);
      const kept: readonly boolean[] = keep__js([true, false]);
      const word: string = id__js("hello");
      const name: string = who__js("A");
      const unit: null = u__js();
      const swapped: readonly [boolean, number | bigint] = swap__js([1, true]);
      const byte: bigint = byte__js();
      const hit: { readonly k: "none" } | { readonly k: "some"; readonly v: bigint } = hit__js();
      const atom: string = tag__js();
      const row = toggle__js({ id: 3, enabled: true });
      const id: number | bigint = row.id;
      const enabled: boolean | undefined = row.enabled;
      const status: { readonly status: "on"; readonly id: number | bigint } | { readonly status: "off"; readonly id: number | bigint } | null = describe__js({ id: 0 });
      const shape: { readonly kind: "circle"; readonly r: number | bigint } | { readonly kind: "square"; readonly side: number | bigint } | null = widen__js({ kind: "circle", r: 1 });
      const empty: { readonly kind: "circle"; readonly r: number | bigint } | { readonly kind: "square"; readonly side: number | bigint } | null = widen__js(null);
      const flipped: { readonly tag: string; readonly fields: readonly unknown[] } = flip({ tag: "nothing", fields: [] });
      n; m; image; bit; count; texts; kept; word; name; unit; swapped; byte; hit; atom; id; enabled; status; shape; empty; flipped;
      """)

      assert tsc(project, resolution, ["use.mts"]) == :ok

      File.write!(Path.join(project, "bad.mts"), """
      import { neg__js, plus__js } from "./host.mjs";
      const bit: boolean = neg__js(1);
      const image: bigint = plus__js(2, 3);
      bit; image;
      """)

      assert {:error, out} = tsc_out(project, resolution, ["bad.mts"])
      assert out =~ "Argument of type 'number' is not assignable to parameter of type 'boolean'."
      assert out =~ "Type 'number | bigint' is not assignable to type 'bigint'."
    end
  end

  defp split_native!(text) do
    case String.split(text, "\n\n// JavaScript values", parts: 2) do
      [pre, native] -> {pre, native}
      _ -> flunk("missing JavaScript values section")
    end
  end

  defp occurrences(text, needle) do
    text |> String.split(needle) |> length() |> Kernel.-(1)
  end

  defp emit_example!(dir, name) do
    File.cp!(Path.join("examples", name <> ".muro"), Path.join(dir, name <> ".muro"))
    emit_path!(dir, name)
  end

  defp emit_src!(dir, name, src) do
    File.write!(Path.join(dir, name <> ".muro"), src)
    emit_path!(dir, name)
  end

  defp emit_path!(dir, name) do
    assert {:ok, [mjs, dts, dmts]} = Muro.emit_js(Path.join(dir, name <> ".muro"))
    assert File.read!(dmts) == File.read!(dts)
    {File.read!(mjs), File.read!(dts)}
  end

  defp load!(path) do
    assert {:ok, book} = Muro.Load.file(path)
    Muro.Prelude.for_emit(book)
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

  defp tsc(dir, resolution, files) do
    case tsc_out(dir, resolution, files) do
      :ok -> :ok
      {:error, _} -> :error
    end
  end

  defp tsc_out(dir, resolution, files) do
    module = if resolution == "bundler", do: "esnext", else: resolution
    listed = Enum.map_join(files, ", ", &("\"" <> &1 <> "\""))

    File.write!(Path.join(dir, "tsconfig.json"), """
    {
      "compilerOptions": {
        "strict": true,
        "module": "#{module}",
        "moduleResolution": "#{resolution}",
        "target": "es2022",
        "noEmit": true,
        "skipLibCheck": true
      },
      "files": [#{listed}]
    }
    """)

    {out, status} =
      System.cmd(@tsc, ["--pretty", "false", "-p", "."], cd: dir, stderr_to_stdout: true)

    if status == 0, do: :ok, else: {:error, out}
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_js_native_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
