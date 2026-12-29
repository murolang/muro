defmodule Muro.EmitVLiveTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  # Resolved when this file is compiled. Both values are read together
  # so a present v does not drop the environment check as unused.
  @v System.find_executable("v")
  @require System.get_env("MURO_REQUIRE_V") == "1"
  @mode (case {@v, @require} do
           {nil, true} -> :fail
           {nil, false} -> :skip
           {_bin, _} -> :run
         end)

  if @mode == :skip do
    @moduletag skip: "v is not available"
  end

  if @mode == :fail do
    setup_all do
      flunk("MURO_REQUIRE_V=1 but v was not found on PATH")
    end
  end

  @mod 18_446_744_073_709_551_616
  @min_i -9_223_372_036_854_775_808

  test "half and plus agree with the evaluator, including under -gc none" do
    cases = [
      {"half(u64(0))", "half", [{:nat, 0}]},
      {"half(u64(1))", "half", [{:nat, 1}]},
      {"half(u64(4))", "half", [{:nat, 4}]},
      {"half(u64(7))", "half", [{:nat, 7}]},
      {"plus(u64(2), u64(3))", "plus", [{:nat, 2}, {:nat, 3}]}
    ]

    dir = emit_book!("examples/half_ok.muro", "half_ok.muro")
    funs = open_funs!("examples/half_ok.muro")
    write_asserts!(dir, "half_ok", cases, funs)
    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
    vtest!(dir, ["-cc", "gcc", "-gc", "none", "-prod", "test", "."])
  end

  test "checked I64 edges agree with the evaluator" do
    text = """
    def add : run Π (a : I64) → Π (b : I64) → Opt I64 :=
      λ (a : I64) → λ (b : I64) → addc a b
    def sub : run Π (a : I64) → Π (b : I64) → Opt I64 :=
      λ (a : I64) → λ (b : I64) → subc a b
    def mul : run Π (a : I64) → Π (b : I64) → Opt I64 :=
      λ (a : I64) → λ (b : I64) → mulc a b
    def quo : run Π (a : I64) → Π (b : I64) → Opt I64 :=
      λ (a : I64) → λ (b : I64) → divi a b
    """

    dir = emit_text!("words.muro", text)
    funs = open_text!("words.muro", text)
    minv = "i64(u64(9223372036854775808))"

    cases = [
      {"add(i64(-1), i64(1))", "add", [w(-1), w(1)]},
      {"add(i64(9223372036854775807), i64(1))", "add", [w(9_223_372_036_854_775_807), w(1)]},
      {"add(#{minv}, i64(-1))", "add", [w(@min_i), w(-1)]},
      {"add(#{minv}, #{minv})", "add", [w(@min_i), w(@min_i)]},
      {"add(i64(9223372036854775807), i64(0))", "add", [w(9_223_372_036_854_775_807), w(0)]},
      {"sub(#{minv}, i64(1))", "sub", [w(@min_i), w(1)]},
      {"sub(i64(0), i64(1))", "sub", [w(0), w(1)]},
      {"sub(i64(9223372036854775807), i64(-1))", "sub", [w(9_223_372_036_854_775_807), w(-1)]},
      {"mul(#{minv}, i64(-1))", "mul", [w(@min_i), w(-1)]},
      {"mul(i64(-1), #{minv})", "mul", [w(-1), w(@min_i)]},
      {"mul(i64(0), #{minv})", "mul", [w(0), w(@min_i)]},
      {"mul(i64(-2), i64(-3))", "mul", [w(-2), w(-3)]},
      {"mul(i64(9223372036854775807), i64(2))", "mul", [w(9_223_372_036_854_775_807), w(2)]},
      {"quo(i64(1), i64(0))", "quo", [w(1), w(0)]},
      {"quo(#{minv}, i64(-1))", "quo", [w(@min_i), w(-1)]},
      {"quo(i64(6), i64(2))", "quo", [w(6), w(2)]}
    ]

    write_asserts!(dir, "words", cases, funs)
    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "a session steps as its protocol says and keyword names run" do
    dir = emit_text!("ping.muro", "session ping := send Nat (recv Nat end)\n")

    File.write!(Path.join(dir, "ping_test.v"), """
    module ping
    fn test_session() {
    \tmut st := ping_init()
    \tr0 := ping_step(st, .recv, .nat, 0)
    \tassert r0.origin == .unexpected
    \tassert r0.state == st
    \tr1 := ping_step(st, .send, .unit, 0)
    \tassert r1.origin == .payload
    \tassert r1.state == st
    \tr2 := ping_step(st, .send, .nat, 0)
    \tassert r2.origin == .ok
    \tassert r2.action == .recv
    \tst = r2.state
    \tr3 := ping_step(st, .recv, .nat, 0)
    \tassert r3.origin == .ok
    \tassert r3.action == .done
    \tst = r3.state
    \tr4 := ping_step(st, .send, .nat, 0)
    \tassert r4.origin == .unexpected
    \tassert r4.state == st
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])

    text = """
    def go : run Π (select : Nat) → Nat := λ (select : Nat) → select
    def struct : run Π (lock : Nat) → Π (shared : Nat) → Nat :=
      λ (lock : Nat) → λ (shared : Nat) → lock
    def int : run Π (string : Nat) → Nat := λ (string : Nat) → suc string
    """

    kdir = emit_text!("kw.muro", text)
    funs = open_text!("kw.muro", text)

    cases = [
      {"go_k(u64(7))", "go", [{:nat, 7}]},
      {"struct_k(u64(3), u64(9))", "struct", [{:nat, 3}, {:nat, 9}]},
      {"int_k(u64(41))", "int", [{:nat, 41}]}
    ]

    write_asserts!(kdir, "kw", cases, funs)
    vtest!(kdir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "Nat overflow panics" do
    text = """
    def boom : run Π (n : Nat) → Nat :=
      λ (n : Nat) → suc n
    """

    dir = emit_text!("boom.muro", text)
    src = File.read!(Path.join(dir, "boom.v"))
    src = String.replace(src, "module boom\n", "module main\n", global: false)

    File.write!(Path.join(dir, "boom.v"), """
    #{src}
    fn main() {
    \tprintln(boom(u64(18446744073709551615)))
    }
    """)

    v!(dir, ["-cc", "gcc", "-prod", "-o", "boom", "boom.v"])
    {out, code} = System.cmd(Path.join(dir, "boom"), [], stderr_to_stdout: true)
    assert code != 0
    assert out =~ "muro Nat overflow"
  end

  @kinds [
    {"U8", :u8, 8, [0, 1, 2, 127, 128, 254, 255]},
    {"U32", :u32, 32,
     [0, 1, 2, 65_536, 2_147_483_647, 2_147_483_648, 4_294_967_294, 4_294_967_295]},
    {"U64", :u64, 64,
     [
       0,
       1,
       2,
       4_294_967_295,
       4_294_967_296,
       9_223_372_036_854_775_807,
       9_223_372_036_854_775_808,
       18_446_744_073_709_551_615
     ]},
    {"I64", :i64, 64,
     [0, 1, -1, 2, -2, -8, 4_294_967_296, 9_223_372_036_854_775_807, -9_223_372_036_854_775_808]}
  ]

  @plain [add: "addi", sub: "subi", mul: "muli", and: "andi", or: "ori", xor: "xori"]
  @opts [cadd: "addc", csub: "subc", cmul: "mulc", div: "divi", rem: "remi"]
  @cmps [eq: "eqi", lt: "lti", le: "lei"]

  test "every word operation agrees with the evaluator for each width" do
    funs_text = Enum.map_join(@kinds, "\n", fn {tn, _k, _w, _vals} -> word_defs(tn) end)
    dir = emit_text!("wordops.muro", funs_text)
    funs = open_text!("wordops.muro", funs_text)

    body =
      for {_tn, k, w, vals} <- @kinds,
          {op, shape} <- word_shapes(),
          do: word_test(funs, k, w, vals, op, shape)

    anchors = """
    fn test_anchors() {
    \tassert shri64(i64(-8), u64(1)) == i64(-4)
    \tassert shri64(i64(-1), u64(63)) == i64(-1)
    \tassert shri64(i64(-1), u64(64)) == i64(-1)
    \tassert shri64(i64(5), u64(64)) == i64(0)
    \tassert shlu8(u8(255), u64(8)) == u8(0)
    \tassert addu8(u8(255), u8(1)) == u8(0)
    \tassert subu64(u64(0), u64(1)) == u64(18446744073709551615)
    \tassert addi64(i64(9223372036854775807), i64(1)) == i64(u64(9223372036854775808))
    \tassert remi64(i64(u64(9223372036854775808)), i64(-1)).ok == false
    }
    """

    File.write!(
      Path.join(dir, "wordops_test.v"),
      "module wordops\n" <> Enum.join(body ++ [anchors], "\n\n") <> "\n"
    )

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
    vtest!(dir, ["-cc", "gcc", "-prod", "-check-overflow", "test", "."])
  end

  test "recursive Row and Levenshtein repro compile, match evaluator, compare equal, and print" do
    text = """
    data Row : Type where
      rnil : Row
      rcons : Π (+ v : U32) → Π (rest : Row) → Row

    def one : run U32 := toU32 1

    def min2 : run Π (+ a : U32) → Π (+ b : U32) → U32 :=
      λ (+ a : U32) → λ (+ b : U32) →
        match (lei a b) motive (λ _ → U32)
          | wtrue => a
          | wfalse => b

    def min3 : run Π (+ a : U32) → Π (+ b : U32) → Π (+ c : U32) → U32 :=
      λ (+ a : U32) → λ (+ b : U32) → λ (+ c : U32) →
        min2 a (min2 b c)

    def cost : run Π (+ c : U8) → Π (o : Opt U8) → U32 :=
      λ (+ c : U8) → λ (o : Opt U8) →
        match o motive (λ _ → U32)
          | wsome d =>
              (match (eqi c d) motive (λ _ → U32)
                | wtrue => toU32 0
                | wfalse => one)
          | wnone => one

    def firstRow : run Π (+ i : U32) → Π (k : Nat) → Row :=
      λ (+ i : U32) → λ (k : Nat) →
        match k motive (λ _ → Row)
          | 0 => rnil
          | suc k1 => rcons i (firstRow (addi i one) k1)

    def cells : run Π (+ c : U8) → Π (+ s : Slice) → Π (+ j : U64) → Π (+ diag : U32) → Π (+ left : U32) → Π (prev : Row) → Row :=
      λ (+ c : U8) → λ (+ s : Slice) → λ (+ j : U64) → λ (+ diag : U32) → λ (+ left : U32) → λ (prev : Row) →
        match prev motive (λ _ → Row)
          | rnil => rnil
          | rcons up rest =>
              rcons (min3 (addi up one) (addi left one) (addi diag (cost c (sliceGet s j))))
                (cells c s (addi j (toU64 1)) up
                  (min3 (addi up one) (addi left one) (addi diag (cost c (sliceGet s j)))) rest)

    def rowLast : run Π (+ acc : U32) → Π (r : Row) → U32 :=
      λ (+ acc : U32) → λ (r : Row) →
        match r motive (λ _ → U32)
          | rnil => acc
          | rcons v rest => rowLast v rest

    def rows : run Π (+ a : Slice) → Π (+ b : Slice) → Π (+ i : U64) → Π (+ d : U32) → Π (rem : Nat) → Π (prev : Row) → Row :=
      λ (+ a : Slice) → λ (+ b : Slice) → λ (+ i : U64) → λ (+ d : U32) → λ (rem : Nat) → λ (prev : Row) →
        match rem motive (λ _ → Row)
          | 0 => prev
          | suc rem1 =>
              (match (sliceGet a i) motive (λ _ → Row)
                | wsome c =>
                    rows a b (addi i (toU64 1)) (addi d one) rem1
                      (cells c b (toU64 0) d (addi d one) prev)
                | wnone => prev)

    def distance : run Π (+ a : Slice) → Π (+ b : Slice) → U32 :=
      λ (+ a : Slice) → λ (+ b : Slice) →
        rowLast (toU32 (toNat (sliceLen a)))
          (rows a b (toU64 0) (toU32 0) (toNat (sliceLen a)) (firstRow one (toNat (sliceLen b))))
    """

    funs = open_text!("levenshtein.muro", text)

    pairs = [
      {"kitten", "sitting"},
      {"", "abc"},
      {"abc", ""},
      {"abc", "abc"},
      {"flaw", "lawn"}
    ]

    dist_asserts =
      Enum.map_join(pairs, "\n", fn {a, b} ->
        {:word, :u32, expected} = ev!(funs, "distance", [{:bytes, a}, {:bytes, b}])
        "\tassert distance('#{a}'.bytes(), '#{b}'.bytes()) == u32(#{expected})"
      end)

    dir = emit_text!("levenshtein.muro", text)

    File.write!(Path.join(dir, "levenshtein_test.v"), """
    module levenshtein

    fn test_distance_and_row() {
    #{dist_asserts}
    \tr1 := first_row(u32(1), u64(3))
    \tr2 := first_row(u32(1), u64(3))
    \tr3 := first_row(u32(1), u64(2))
    \tassert r1 == r2
    \tassert r1 != r3
    \ts := '${r1}'
    \tassert s.len > 0
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
    vtest!(dir, ["-cc", "gcc", "-prod", "-check-overflow", "test", "."])

    # Also verify cross-module import from a separate main module.
    proj = fresh!()
    mod_dir = Path.join(proj, "levenshtein")
    File.mkdir_p!(mod_dir)
    File.cp!(Path.join(dir, "levenshtein.v"), Path.join(mod_dir, "levenshtein.v"))
    File.write!(Path.join(proj, "v.mod"), "Module {\n\tname: 'lev_proj'\n\tversion: '0.0.1'\n}\n")

    File.write!(Path.join(proj, "main.v"), """
    module main

    import levenshtein

    fn main() {
    \td := levenshtein.distance('kitten'.bytes(), 'sitting'.bytes())
    \tr := levenshtein.first_row(u32(1), u64(2))
    \tprintln('${d} ${r == levenshtein.first_row(u32(1), u64(2))} ${r}')
    }
    """)

    v!(proj, ["-cc", "gcc", "-prod", "-o", "app", "."])
    {out, code} = System.cmd(Path.join(proj, "app"), [], stderr_to_stdout: true)
    assert code == 0, out
    assert out =~ "3 true"
    assert out =~ "Rcons"
    assert out =~ "Rnil"
  end

  test "mutually recursive, single-constructor recursive, pair-recursive, and non-recursive data run and agree" do
    mutual_text = """
    data Flag : Type where
      zed : Flag
      wob : Flag

    data Node : Type where
      tip : Node
      cell : Flag → Forest → Node

    data Forest : Type where
      empty : Forest
      cons : Node → Forest → Forest

    def countNode : run Π (+ k : Nat) → Π (n : Node) → Nat :=
      λ (+ k : Nat) → λ (n : Node) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match n motive (λ _ → Nat)
                | tip => 1
                | cell _ f => suc (countForest k1 f))

    def countForest : run Π (+ k : Nat) → Π (f : Forest) → Nat :=
      λ (+ k : Nat) → λ (f : Forest) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match f motive (λ _ → Nat)
                | empty => 0
                | cons h t => plus (countNode k1 h) (countForest k1 t))

    def sampleA : run Node := cell zed (cons tip (cons (cell wob empty) empty))
    def sampleB : run Node := cell wob (cons tip empty)
    def countA : run Nat := countNode 20 sampleA
    def countB : run Nat := countNode 20 sampleB
    """

    mfuns = open_text!("mutual.muro", mutual_text)
    {:nat, ca} = ev!(mfuns, "countA", [])
    {:nat, cb} = ev!(mfuns, "countB", [])
    mdir = emit_text!("mutual.muro", mutual_text)

    File.write!(Path.join(mdir, "mutual_test.v"), """
    module mutual

    fn test_mutual() {
    \tassert count_a() == u64(#{ca})
    \tassert count_b() == u64(#{cb})
    \ta1 := sample_a()
    \ta2 := sample_a()
    \tb1 := sample_b()
    \tassert a1 == a2
    \tassert a1 != b1
    \ts := '${a1}'
    \tassert s.contains('Cell')
    \tassert s.contains('Cons')
    }
    """)

    vtest!(mdir, ["-cc", "gcc", "-prod", "test", "."])

    box_text = """
    data Box : Type where
      box : Tree → Box

    data Tree : Type where
      leaf : Tree
      node : Box → Tree

    def mk2 : run Box := box (node (box (node (box leaf))))
    def mk1 : run Box := box (node (box leaf))

    def depthBox : run Π (+ k : Nat) → Π (b : Box) → Nat :=
      λ (+ k : Nat) → λ (b : Box) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match b motive (λ _ → Nat)
                | box t => depthTree k1 t)

    def depthTree : run Π (+ k : Nat) → Π (t : Tree) → Nat :=
      λ (+ k : Nat) → λ (t : Tree) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match t motive (λ _ → Nat)
                | leaf => 0
                | node b => suc (depthBox k1 b))

    def d2 : run Nat := depthBox 20 mk2
    def d1 : run Nat := depthBox 20 mk1
    """

    bfuns = open_text!("box_tree.muro", box_text)
    {:nat, d2} = ev!(bfuns, "d2", [])
    {:nat, d1} = ev!(bfuns, "d1", [])
    bdir = emit_text!("box_tree.muro", box_text)

    File.write!(Path.join(bdir, "box_tree_test.v"), """
    module box_tree

    fn test_one_ctor_mutual() {
    \tassert d2() == u64(#{d2})
    \tassert d1() == u64(#{d1})
    \tassert mk2() == mk2()
    \tassert mk2() != mk1()
    \tassert '${mk2()}'.contains('Box')
    }
    """)

    vtest!(bdir, ["-cc", "gcc", "-prod", "test", "."])

    pair_text = """
    data PTree : Type where
      pleaf : PTree
      pnode : (PTree × PTree) → PTree

    def sample : run PTree := pnode (pnode (pleaf, pleaf), pleaf)

    def count : run Π (+ k : Nat) → Π (t : PTree) → Nat :=
      λ (+ k : Nat) → λ (t : PTree) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match t motive (λ _ → Nat)
                | pleaf => 1
                | pnode p =>
                    let (l, r) = p in
                    suc (plus (count k1 l) (count k1 r)))

    def sampleCount : run Nat := count 20 sample
    """

    pfuns = open_text!("ptree.muro", pair_text)
    {:nat, pc} = ev!(pfuns, "sampleCount", [])
    pdir = emit_text!("ptree.muro", pair_text)

    File.write!(Path.join(pdir, "ptree_test.v"), """
    module ptree

    fn test_pair_recursive() {
    \tassert sample_count() == u64(#{pc})
    \tassert sample() == sample()
    \tassert sample() != PTree(Pleaf{})
    \tassert '${sample()}'.contains('MuroPair')
    }
    """)

    vtest!(pdir, ["-cc", "gcc", "-prod", "test", "."])

    gen_mut_text = """
    data TreeG (A : Type) : Type where
      tleaf : A → TreeG A
      tnode : ForestG A → TreeG A

    data ForestG (A : Type) : Type where
      fnil : ForestG A
      fcons : TreeG A → ForestG A → ForestG A

    def sumT : run Π (+ k : Nat) → Π (t : TreeG Nat) → Nat :=
      λ (+ k : Nat) → λ (t : TreeG Nat) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match t motive (λ _ → Nat)
                | tleaf x => x
                | tnode f => sumF k1 f)

    def sumF : run Π (+ k : Nat) → Π (f : ForestG Nat) → Nat :=
      λ (+ k : Nat) → λ (f : ForestG Nat) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match f motive (λ _ → Nat)
                | fnil => 0
                | fcons h t => plus (sumT k1 h) (sumF k1 t))

    def sampleG : run TreeG Nat :=
      tnode (fcons (tleaf 10) (fcons (tleaf 32) fnil))

    def sampleSum : run Nat := sumT 20 sampleG
    """

    gfuns = open_text!("gen_mut.muro", gen_mut_text)
    {:nat, gs} = ev!(gfuns, "sampleSum", [])
    gdir = emit_text!("gen_mut.muro", gen_mut_text)

    File.write!(Path.join(gdir, "gen_mut_test.v"), """
    module gen_mut

    fn test_generic_mutual() {
    \tassert sample_sum() == u64(#{gs})
    \tassert sample_g() == sample_g()
    \tassert sample_g() != TreeG[u64](Tleaf[u64]{muro__f_0: u64(0)})
    \tassert '${sample_g()}'.contains('Tnode')
    }
    """)

    vtest!(gdir, ["-cc", "gcc", "-prod", "test", "."])

    # Non-recursive data stays zero-GC and agrees with evaluator.
    udir = emit_book!("examples/unboxed.muro", "unboxed.muro")
    ufuns = open_funs!("examples/unboxed.muro")
    {:word, :u64, sn} = ev!(ufuns, "nOf", [ev!(ufuns, "scan", [{:bytes, "ab\ncd"}])])
    {:word, :u64, sm} = ev!(ufuns, "marksOf", [ev!(ufuns, "scan", [{:bytes, "ab\ncd"}])])

    File.write!(Path.join(udir, "unboxed_test.v"), """
    module unboxed

    fn test_unboxed() {
    \ta := scan('ab\\ncd'.bytes())
    \tassert n_of(a) == u64(#{sn})
    \tassert marks_of(a) == u64(#{sm})
    \tassert bump(u64(9)) == Cell{n_2: u64(9)}
    }
    """)

    vtest!(udir, ["-cc", "gcc", "-prod", "test", "."])
    vtest!(udir, ["-cc", "gcc", "-gc", "none", "-prod", "test", "."])
  end

  test "wnone at a non-U8 option type compiles and runs, including a boxed optional field" do
    text = """
    data Row : Type where
      rnil : Row
      rcons : Π (+ v : U32) → Π (rest : Row) → Row

    data List (A : Type) : Type where
      lnil : List A
      lcons : A → List A → List A

    data Hold : Type where
      hold : Opt Row → Hold

    def missRow : run Opt Row := wnone
    def hitRow : run Opt Row := wsome rnil
    def missNat : run Opt Nat := wnone
    def missList : run Opt (List Nat) := wnone
    def hitList : run Opt (List Nat) := wsome lnil
    def missU8 : run Opt U8 := wnone
    def hitU8 : run Opt U8 := wsome (toU8 7)
    def empty : run Hold := hold wnone
    def nest : run Hold := hold (wsome rnil)
    def pick : run Π (flag : WBool) → Opt Row :=
      λ (flag : WBool) →
        match flag motive (λ _ → Opt Row)
          | wtrue => wsome rnil
          | wfalse => wnone
    def tag : run Π (h : Hold) → U32 :=
      λ (h : Hold) →
        match h motive (λ _ → U32)
          | hold o =>
              (match o motive (λ _ → U32)
                | wsome _ => toU32 2
                | wnone => toU32 1)
    def emptyTag : run U32 := tag empty
    def nestTag : run U32 := tag nest
    """

    dir = emit_text!("wnone.muro", text)

    File.write!(Path.join(dir, "wnone_test.v"), """
    module wnone

    fn test_wnone() {
    \tassert miss_row().ok == false
    \tassert hit_row().ok
    \tassert hit_row().val == Row(Rnil{})
    \tassert miss_nat().ok == false
    \tassert miss_list().ok == false
    \tassert hit_list().ok
    \tassert hit_list().val == List[u64](Lnil[u64]{})
    \tassert miss_u8().ok == false
    \tassert hit_u8().ok
    \tassert hit_u8().val == u8(7)
    \tassert empty_tag() == u32(1)
    \tassert nest_tag() == u32(2)
    \tassert pick(true).ok
    \tassert pick(false).ok == false
    \tassert empty() == Hold{muro__f_0_2: MuroOpt[Row]{}}
    \tassert nest() == Hold{muro__f_0_2: MuroOpt[Row]{ok: true, val: Row(Rnil{})}}
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])

    # Opt of the type being defined does not pass the positivity check.
    # Render the parse and compile that image directly.
    optree = """
    data OTree : Type where
      oleaf : OTree
      onode : Opt OTree → OTree

    def bare : run OTree := oleaf
    def empty : run OTree := onode wnone
    def nest : run OTree := onode (wsome oleaf)

    def kind : run Π (t : OTree) → Nat :=
      λ (t : OTree) →
        match t motive (λ _ → Nat)
          | oleaf => 0
          | onode o =>
              (match o motive (λ _ → Nat)
                | wsome _ => 2
                | wnone => 1)

    def emptyKind : run Nat := kind empty
    def nestKind : run Nat := kind nest
    """

    odir = emit_parsed!("optree.muro", optree)

    File.write!(Path.join(odir, "optree_test.v"), """
    module optree

    fn test_optree() {
    \tassert empty_kind() == u64(1)
    \tassert nest_kind() == u64(2)
    \tassert kind(bare()) == u64(0)
    \tassert empty() == empty()
    \tassert empty() != nest()
    }
    """)

    vtest!(odir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "recursive fields through a generic argument and a Stream compile and run" do
    rose = """
    data List (A : Type) : Type where
      lnil : List A
      lcons : A → List A → List A

    data Rose (A : Type) : Type where
      rleaf : A → Rose A
      rnode : List (Rose A) → Rose A

    def sample : run Rose Nat :=
      rnode (lcons (rleaf 1) (lcons (rleaf (suc 0)) lnil))

    def sumRose : run Π (+ k : Nat) → Π (t : Rose Nat) → Nat :=
      λ (+ k : Nat) → λ (t : Rose Nat) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match t motive (λ _ → Nat)
                | rleaf n => n
                | rnode xs => sumList k1 xs)

    def sumList : run Π (+ k : Nat) → Π (xs : List (Rose Nat)) → Nat :=
      λ (+ k : Nat) → λ (xs : List (Rose Nat)) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match xs motive (λ _ → Nat)
                | lnil => 0
                | lcons h t => plus (sumRose k1 h) (sumList k1 t))

    def sampleSum : run Nat := sumRose 20 sample
    """

    rdir = emit_parsed!("rose.muro", rose)

    File.write!(Path.join(rdir, "rose_test.v"), """
    module rose

    fn test_rose() {
    \tassert sample_sum() == u64(2)
    \tassert sample() == sample()
    }
    """)

    vtest!(rdir, ["-cc", "gcc", "-prod", "test", "."])

    stree = """
    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    data STree : Type where
      sleaf : Nat → STree
      snode : Stream STree → STree

    def seeds : run Stream STree :=
      unfold (sleaf 0) (λ (_ : STree) → (sleaf 0, sleaf 0))

    def hold : run STree := snode seeds

    def touch : run Π (s : Stream STree) → Nat :=
      λ (s : Stream STree) → 0

    def shape : run Π (t : STree) → Nat :=
      λ (t : STree) →
        match t motive (λ _ → Nat)
          | sleaf n => n
          | snode s => suc (touch s)

    def held : run Nat := shape hold
    """

    sdir = emit_parsed!("stree.muro", stree)

    File.write!(Path.join(sdir, "stree_test.v"), """
    module stree

    fn test_stree() {
    \tassert held() == u64(1)
    \tassert shape(STree(Sleaf{muro__f_0: u64(4)})) == u64(4)
    }
    """)

    vtest!(sdir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "tree, list, sort, bytes-uncons, and repr examples compile and agree with the evaluator" do
    tdir = emit_book!("examples/tree.muro", "tree.muro")
    tfuns = open_funs!("examples/tree.muro")
    {:nat, tsz} = ev!(tfuns, "size", [ev!(tfuns, "t2", [])])

    File.write!(Path.join(tdir, "tree_test.v"), """
    module tree

    fn test_tree() {
    \tt := t2()
    \tassert sizze(t) == u64(#{tsz})
    \tassert t == t2()
    \tassert t != Tree(Leaf{})
    \tassert '${t}'.contains('Node')
    }
    """)

    vtest!(tdir, ["-cc", "gcc", "-prod", "test", "."])

    sdir = emit_book!("examples/sort.muro", "sort.muro")

    File.write!(Path.join(sdir, "sort_test.v"), """
    module sort

    fn test_sort() {
    \txs := List[u64](Cons[u64]{
    \t\tmuro__f_0_3: u64(3),
    \t\tmuro__f_1_3: muro__box(List[u64](Cons[u64]{
    \t\t\tmuro__f_0_3: u64(1),
    \t\t\tmuro__f_1_3: muro__box(List[u64](Cons[u64]{
    \t\t\t\tmuro__f_0_3: u64(2),
    \t\t\t\tmuro__f_1_3: muro__box(List[u64](Nil_k[u64]{}))
    \t\t\t}))
    \t\t}))
    \t})
    \tasc := sort(Atom.asc, xs)
    \texpected := List[u64](Cons[u64]{
    \t\tmuro__f_0_3: u64(1),
    \t\tmuro__f_1_3: muro__box(List[u64](Cons[u64]{
    \t\t\tmuro__f_0_3: u64(2),
    \t\t\tmuro__f_1_3: muro__box(List[u64](Cons[u64]{
    \t\t\t\tmuro__f_0_3: u64(3),
    \t\t\t\tmuro__f_1_3: muro__box(List[u64](Nil_k[u64]{}))
    \t\t\t}))
    \t\t}))
    \t})
    \tassert asc == expected
    \tassert ones2() == ones2()
    }
    """)

    vtest!(sdir, ["-cc", "gcc", "-prod", "test", "."])

    bdir = emit_book!("examples/bytes-uncons.muro", "bytes-uncons.muro")

    File.write!(Path.join(bdir, "bytes_uncons_test.v"), """
    module bytes_uncons

    fn test_bytes_uncons() {
    \tm := one()
    \tok := match m {
    \t\tNothing[MuroPair[u8, []u8]] { false }
    \t\tJust[MuroPair[u8, []u8]] { m.muro__f_0.fst == u8(97) && m.muro__f_0.snd == [u8(98)] }
    \t}
    \tassert ok
    }
    """)

    vtest!(bdir, ["-cc", "gcc", "-prod", "test", "."])

    rdir = emit_book!("examples/repr.muro", "repr.muro")

    File.write!(Path.join(rdir, "repr_test.v"), """
    module repr

    fn test_repr() {
    \tm := Maybe[Bool](Just[Bool]{muro__f_0: Bool.true_k})
    \tassert flip(m) == Maybe[Bool](Just[Bool]{muro__f_0: Bool.false_k})
    \tassert flip(Maybe[Bool](Nothing[Bool]{})) == Maybe[Bool](Nothing[Bool]{})
    \tassert widen(Shape(Circle{muro__f_0_3: u64(4)})) == Shape(Circle{muro__f_0_3: u64(5)})
    }
    """)

    vtest!(rdir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "a shadowed binder in a one-constructor struct match keeps the outer value" do
    text = """
    data Box : Type where
      box : Tree → Box

    data Tree : Type where
      leaf : Tree
      node : Box → Tree

    def depth : run Π (+ k : Nat) → Π (t : Tree) → Nat :=
      λ (+ k : Nat) → λ (t : Tree) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match t motive (λ _ → Nat)
                | leaf => 0
                | node b => suc (depthBox k1 b))

    def depthBox : run Π (+ k : Nat) → Π (b : Box) → Nat :=
      λ (+ k : Nat) → λ (b : Box) →
        match k motive (λ _ → Nat)
          | 0 => 0
          | suc k1 =>
              (match b motive (λ _ → Nat)
                | box t => depth k1 t)

    def f : run Π (t : Nat) → Π (b : Box) → Nat :=
      λ (t : Nat) → λ (b : Box) →
        (λ (n : Nat) → plus n t) (match b motive (λ _ → Nat) | box t => depth 8 t)

    def sample : run Box := box (node (box leaf))
    def got : run Nat := f 7 sample

    def addLet : run Π (t : Nat) → Nat :=
      λ (t : Nat) →
        (λ (n : Nat) → plus n t) ((λ (t : Nat) → t) 3)

    def addPair : run Π (t : Nat) → Π (p : Nat × Nat) → Nat :=
      λ (t : Nat) → λ (p : Nat × Nat) →
        (λ (n : Nat) → plus n t) (let (t, r) = p in plus t r)

    def gotLet : run Nat := addLet 7
    def gotPair : run Nat := addPair 7 (4, 5)
    """

    funs = open_text!("shadow_box.muro", text)
    {:nat, got} = ev!(funs, "got", [])
    {:nat, got_let} = ev!(funs, "gotLet", [])
    {:nat, got_pair} = ev!(funs, "gotPair", [])
    dir = emit_text!("shadow_box.muro", text)

    File.write!(Path.join(dir, "shadow_box_test.v"), """
    module shadow_box

    fn test_shadow_keeps_outer() {
    \tassert got() == u64(#{got})
    \tassert got_let() == u64(#{got_let})
    \tassert got_pair() == u64(#{got_pair})
    \tassert f(u64(7), sample()) == u64(#{got})
    \tassert add_let(u64(7)) == u64(#{got_let})
    \tassert add_pair(u64(7), MuroPair[u64, u64]{fst: u64(4), snd: u64(5)}) == u64(#{got_pair})
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "generic scrutinee motives survive a different result, an unused half, and a reused arm name" do
    text = """
    data List (A : Type) : Type where
      lnil : List A
      lcons : A → List A → List A

    data Map (K : Type) (V : Type) : Type where
      empty : Map K V
      cons : K → V → Map K V → Map K V

    def keep : run Π (ys : List Nat) → List Nat :=
      λ (ys : List Nat) →
        let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                         | wtrue => (lnil, 0)
                         | wfalse => (lcons (toU8 1) lnil, 1)) in
          match xs motive (λ _ → List Nat)
            | lnil => ys
            | lcons _ _ => ys

    def keepMap : run Π (ys : Map Nat U8) → Map Nat U8 :=
      λ (ys : Map Nat U8) →
        let (xs, n) = (match wtrue motive (λ _ → Map U8 Nat × Nat)
                         | wtrue => (empty, 0)
                         | wfalse => (cons (toU8 1) 2 empty, 1)) in
          match xs motive (λ _ → Map Nat U8)
            | empty => ys
            | cons _ _ _ => ys

    def drop : run Π (ys : List Nat) → List Nat × Nat :=
      λ (ys : List Nat) →
        let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                         | wtrue => (lnil, 0)
                         | wfalse => (lcons (toU8 1) lnil, 1)) in
          (ys, n)

    def shadow : run Π (k : Nat) → U8 :=
      λ (k : Nat) →
        match k motive (λ _ → U8)
          | 0 => toU8 0
          | suc h =>
              let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                               | wtrue => (lnil, 0)
                               | wfalse => (lcons (toU8 1) lnil, 1)) in
                match xs motive (λ _ → U8)
                  | lnil => toU8 0
                  | lcons h t => h

    def clear : run Π (k : Nat) → U8 :=
      λ (k : Nat) →
        match k motive (λ _ → U8)
          | 0 => toU8 0
          | suc h =>
              let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                               | wtrue => (lnil, 0)
                               | wfalse => (lcons (toU8 1) lnil, 1)) in
                match xs motive (λ _ → U8)
                  | lnil => toU8 0
                  | lcons x t => x
    """

    dir = emit_text!("motive_live.muro", text)
    src = File.read!(Path.join(dir, "motive_live.v"))
    assert src =~ "MuroPair[List[u8], u64]{"
    assert src =~ "MuroPair[Map[u8, u64], u64]{"
    assert src =~ "Cons[u8, u64]{"
    refute src =~ "List[T]("
    refute src =~ "Lnil[T]{}"
    refute src =~ "Lcons[T]{"
    refute src =~ "List(Lnil{})"
    refute src =~ "MuroPair[List,"
    refute src =~ "MuroPair[List]"
    refute src =~ "Cons[u64, u8]"
    refute src =~ "Empty[u64, u8]"

    File.write!(Path.join(dir, "motive_live_test.v"), """
    module motive_live

    fn test_motives() {
    \tys := List[u64](Lnil[u64]{})
    \tassert keep(ys) == ys
    \tym := Map[u64, u8](Empty[u64, u8]{})
    \tassert keep_map(ym) == ym
    \tassert drop(ys) == MuroPair[List[u64], u64]{fst: ys, snd: u64(0)}
    \tassert shadow(u64(0)) == u8(0)
    \tassert shadow(u64(1)) == u8(0)
    \tassert clear(u64(0)) == u8(0)
    \tassert clear(u64(1)) == u8(0)
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "a nullary generic scrutinee and an inner shadowed binder keep List U8" do
    text = """
    data List (A : Type) : Type where
      lnil : List A
      lcons : A → List A → List A

    def keep : run Π (ys : List Nat) → List Nat :=
      λ (ys : List Nat) →
        let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                         | wtrue => (lnil, 0)
                         | wfalse => (lnil, 1)) in
          match xs motive (λ _ → List Nat)
            | lnil => ys
            | lcons _ _ => ys

    def shadow : run Π (k : Nat) → U8 :=
      λ (k : Nat) →
        let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                         | wtrue => (lnil, 0)
                         | wfalse => (lnil, 1)) in
          match k motive (λ _ → U8)
            | 0 => toU8 0
            | suc h =>
                match xs motive (λ _ → U8)
                  | lnil => toU8 0
                  | lcons h t => h
    """

    dir = emit_text!("motive_nullary_live.muro", text)
    src = File.read!(Path.join(dir, "motive_nullary_live.v"))

    assert src =~
             "MuroPair[List[u8], u64]{fst: List[u8](Lnil[u8]{}), snd: u64(0)}"

    assert src =~ "Lnil[u8] {"
    assert src =~ "Lcons[u8] {"
    refute src =~ "List(Lnil{})"
    refute src =~ "MuroPair[List,"
    refute src =~ "Lnil {"
    refute src =~ "Lcons {"

    File.write!(Path.join(dir, "motive_nullary_live_test.v"), """
    module motive_nullary_live

    fn test_nullary_and_shadow() {
    \tys := List[u64](Lnil[u64]{})
    \tassert keep(ys) == ys
    \tassert shadow(u64(0)) == u8(0)
    \tassert shadow(u64(1)) == u8(0)
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "nullary unused halves and hidden toNat or eqi stay instantiated" do
    text = """
    data List (A : Type) : Type where
      lnil : List A
      lcons : A → List A → List A

    data Map (K : Type) (V : Type) : Type where
      empty : Map K V
      cons : K → V → Map K V → Map K V

    def drop : run Π (ys : List Nat) → List Nat × Nat :=
      λ (ys : List Nat) →
        let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                         | wtrue => (lnil, 0)
                         | wfalse => (lnil, 1)) in
          (ys, n)

    def ton : run Π (k : Nat) → Nat :=
      λ (k : Nat) →
        let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                         | wtrue => (lnil, 0)
                         | wfalse => (lnil, 1)) in
          match k motive (λ _ → Nat)
            | 0 => 0
            | suc h =>
                match xs motive (λ _ → Nat)
                  | lnil => 0
                  | lcons h t => toNat h

    def eqnat : run Π (k : Nat) → Nat :=
      λ (k : Nat) →
        let (xs, n) = (match wtrue motive (λ _ → List U8 × Nat)
                         | wtrue => (lnil, 0)
                         | wfalse => (lnil, 1)) in
          match k motive (λ _ → Nat)
            | 0 => 0
            | suc h =>
                match xs motive (λ _ → Nat)
                  | lnil => 0
                  | lcons h t =>
                      match (eqi h (toU8 1)) motive (λ _ → Nat)
                        | wtrue => 1
                        | wfalse => 0

    def keynat : run Π (k : Nat) → Nat :=
      λ (k : Nat) →
        let (xs, n) = (match wtrue motive (λ _ → Map U8 Nat × Nat)
                         | wtrue => (empty, 0)
                         | wfalse => (empty, 1)) in
          match k motive (λ _ → Nat)
            | 0 => 0
            | suc h =>
                match xs motive (λ _ → Nat)
                  | empty => 0
                  | cons h _ _ => toNat h
    """

    dir = emit_text!("dictnull.muro", text)
    src = File.read!(Path.join(dir, "dictnull.v"))

    assert src =~
             "MuroPair[List[u8], u64]{fst: List[u8](Lnil[u8]{}), snd: u64(0)}"

    assert src =~
             "MuroPair[Map[u8, u64], u64]{fst: Map[u8, u64](Empty[u8, u64]{}), snd: u64(0)}"

    assert src =~ "Lnil[u8] {"
    assert src =~ "Lcons[u8] {"
    assert src =~ "Empty[u8, u64] {"
    assert src =~ "Cons[u8, u64] {"
    refute src =~ "List(Lnil{})"
    refute src =~ "Map(Empty{})"
    refute src =~ "MuroPair[List,"
    refute src =~ "MuroPair[Map,"
    refute src =~ "List[T]("
    refute src =~ "Map[T, U]("
    refute src =~ "Lnil {"
    refute src =~ "Lcons {"
    refute src =~ "Empty {"
    refute src =~ "Cons {"
    refute src =~ "Map[u64, u8]"

    File.write!(Path.join(dir, "dictnull_test.v"), """
    module dictnull

    fn test_nullary_hidden() {
    \tys := List[u64](Lnil[u64]{})
    \tassert drop(ys) == MuroPair[List[u64], u64]{fst: ys, snd: u64(0)}
    \tassert ton(u64(0)) == u64(0)
    \tassert ton(u64(1)) == u64(0)
    \tassert eqnat(u64(0)) == u64(0)
    \tassert eqnat(u64(1)) == u64(0)
    \tassert keynat(u64(0)) == u64(0)
    \tassert keynat(u64(1)) == u64(0)
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
  end

  test "direct Opt match, mixed wsome/wnone constructors, and duplicate pair-open binders run" do
    text = """
    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    data Row : Type where
      rnil : Row
      rcons : Π (+ v : U32) → Π (rest : Row) → Row

    data List (A : Type) : Type where
      lnil : List A
      lcons : A → List A → List A

    data Pair1 (A : Type) : Type where
      mkp : A → A → Pair1 A

    def mkOpt : run Opt Row := wsome rnil
    def mkRow : run Row := rnil

    def bothNone : run Row :=
      match (match wtrue motive (λ _ → Opt Row)
               | wtrue => wnone
               | wfalse => wnone) motive (λ _ → Row)
        | wsome r => r
        | wnone => rnil

    def noneVar : run Π (o : Opt Row) → Row :=
      λ (o : Opt Row) →
        match (match wfalse motive (λ _ → Opt Row)
                 | wtrue => wnone
                 | wfalse => o) motive (λ _ → Row)
          | wsome r => r
          | wnone => rnil

    def noneCall : run Row :=
      match (match wfalse motive (λ _ → Opt Row)
               | wtrue => wnone
               | wfalse => mkOpt) motive (λ _ → Row)
        | wsome r => r
        | wnone => rnil

    def nestMatch : run Opt Row :=
      match (match wtrue motive (λ _ → Opt (Opt Row))
               | wtrue => wsome wnone
               | wfalse => wnone) motive (λ _ → Opt Row)
        | wsome inner => inner
        | wnone => wnone

    def optListNil : run List U8 :=
      match (match wtrue motive (λ _ → Opt (List U8))
               | wtrue => wsome lnil
               | wfalse => wsome lnil) motive (λ _ → List U8)
        | wsome xs => xs
        | wnone => lnil

    def sumBesideNone : run Π (r : Row) → Row :=
      λ (r : Row) →
        match (match wtrue motive (λ _ → Opt Row)
                 | wtrue => wsome (match r motive (λ _ → Row)
                                     | rnil => mkRow
                                     | rcons _ rest => rest)
                 | wfalse => wnone) motive (λ _ → Row)
          | wsome x => x
          | wnone => rnil

    def listUnfold : run Stream (List (Opt Row)) :=
      unfold (lcons (wsome rnil) (lcons wnone lnil))
        (λ (+ xs : List (Opt Row)) → (xs, xs))

    def pair1Unfold : run Stream (Pair1 (Opt Row)) :=
      unfold (mkp (wsome rnil) wnone)
        (λ (+ p : Pair1 (Opt Row)) → (p, p))

    def dupBinder : run Π (xs : List U8) → List Nat :=
      λ (xs : List U8) →
        let (x, x) = (match wtrue motive (λ _ → List U8 × List Nat)
                        | wtrue => (lnil, lnil)
                        | wfalse => (xs, lnil)) in
          x
    """

    dir = emit_text!("opt_tparam_dup.muro", text)
    src = File.read!(Path.join(dir, "opt_tparam_dup.v"))
    refute src =~ "MuroOpt[u8]"
    refute src =~ "MuroOpt[List]"
    refute src =~ "MuroPair[List[u64], List[u64]]"
    refute src =~ "List(Lnil{})"
    refute src =~ "MuroUnit"

    File.write!(Path.join(dir, "opt_tparam_dup_test.v"), """
    module opt_tparam_dup

    fn test_opt_tparam_dup() {
    \tassert both_none() == Row(Rnil{})
    \tr1 := Row(Rcons{v: u32(5), rest: muro__box(Row(Rnil{}))})
    \tassert none_var(MuroOpt[Row]{ok: true, val: r1}) == r1
    \tassert none_call() == Row(Rnil{})
    \tassert nest_match().ok == false
    \tassert opt_list_nil() == List[u8](Lnil[u8]{})
    \tassert sum_beside_none(r1) == Row(Rnil{})
    \tlu := list_unfold()
    \tassert lu.step(lu.seed).fst == lu.seed
    \tpu := pair1_unfold()
    \tassert pu.step(pu.seed).fst == Pair1[MuroOpt[Row]]{muro__f_0_2: MuroOpt[Row]{ok: true, val: Row(Rnil{})}, muro__f_1_2: MuroOpt[Row]{}}
    \txs := List[u8](Lcons[u8]{muro__f_0: u8(2), muro__f_1: muro__box(List[u8](Lnil[u8]{}))})
    \tassert dup_binder(xs) == List[u64](Lnil[u64]{})
    }
    """)

    vtest!(dir, ["-cc", "gcc", "-prod", "test", "."])
  end

  defp word_shapes do
    binary = for {op, _} <- @plain ++ @opts ++ @cmps, do: {op, :bin}
    binary ++ [{:not, :un}, {:shl, :shift}, {:shr, :shift}]
  end

  defp word_defs(tn) do
    l = String.downcase(tn)
    sig2 = "Π (a : #{tn}) → Π (b : #{tn}) →"
    lam2 = "λ (a : #{tn}) → λ (b : #{tn}) →"

    plain =
      for {op, kw} <- @plain, do: "def #{op}#{l} : run #{sig2} #{tn} :=\n  #{lam2} #{kw} a b\n"

    opts =
      for {op, kw} <- @opts,
          do: "def #{op}#{l} : run #{sig2} Opt #{tn} :=\n  #{lam2} #{kw} a b\n"

    cmps =
      for {op, kw} <- @cmps do
        "def #{op}#{l} : run #{sig2} U64 :=\n  #{lam2}\n" <>
          "    match (#{kw} a b) motive (λ _ → U64)\n" <>
          "      | wtrue => toU64 1\n      | wfalse => toU64 0\n"
      end

    shifts =
      for {op, kw} <- [shl: "shli", shr: "shri"] do
        "def #{op}#{l} : run Π (a : #{tn}) → Π (n : Nat) → #{tn} :=\n" <>
          "  λ (a : #{tn}) → λ (n : Nat) → #{kw} a n\n"
      end

    notd = "def not#{l} : run Π (a : #{tn}) → #{tn} :=\n  λ (a : #{tn}) → noti a\n"
    Enum.join(plain ++ opts ++ cmps ++ shifts ++ [notd], "\n")
  end

  defp word_test(funs, k, w, vals, op, shape) do
    amounts = Enum.uniq([0, 1, 2, w - 1, w, w + 1, 100])

    arg_sets =
      case shape do
        :bin -> for a <- vals, b <- vals, do: [wv(k, a), wv(k, b)]
        :un -> for a <- vals, do: [wv(k, a)]
        :shift -> for a <- vals, n <- amounts, do: [wv(k, a), {:nat, n}]
      end

    name = "#{op}#{k}"

    asserts =
      Enum.map_join(arg_sets, "\n", fn args ->
        call = "#{name}(#{Enum.map_join(args, ", ", &vlit/1)})"
        expect_line(call, ev!(funs, name, args))
      end)

    "fn test_#{op}_#{k}() {\n#{asserts}\n}"
  end

  defp wv(k, n), do: {:word, k, Muro.Word.residue(k, n)}

  defp vlit({:nat, n}), do: "u64(#{n})"
  defp vlit({:word, :i64, n}), do: i64_lit(n)
  defp vlit({:word, k, n}), do: "#{k}(#{n})"

  defp i64_lit(n) do
    v = signed_i64(n)
    if v == @min_i, do: "i64(u64(9223372036854775808))", else: "i64(#{v})"
  end

  defp expect_line(call, :none), do: "\tassert #{call}.ok == false"

  defp expect_line(call, {:some, {:word, k, n}}),
    do: "\tassert #{call}.ok\n\tassert #{call}.val == #{vlit({:word, k, n})}"

  defp expect_line(call, {:word, k, n}), do: "\tassert #{call} == #{vlit({:word, k, n})}"
  defp expect_line(call, {:nat, n}), do: "\tassert #{call} == u64(#{n})"
  defp expect_line(call, other), do: flunk("no V line for #{call}: #{inspect(other)}")

  defp write_asserts!(dir, mod, cases, funs) do
    body =
      Enum.map_join(cases, "\n", fn {call, name, args} ->
        line(call, ev!(funs, name, args))
      end)

    File.write!(Path.join(dir, "#{mod}_test.v"), """
    module #{mod}
    fn test_agrees() {
    #{body}
    }
    """)
  end

  defp line(call, {:nat, n}), do: "\tassert #{call} == u64(#{n})"

  defp line(call, :none), do: "\tassert #{call}.ok == false"

  defp line(call, {:some, {:word, :i64, n}}) do
    "\tassert #{call}.ok\n\tassert #{call}.val == i64(#{signed_i64(n)})"
  end

  defp line(call, other), do: flunk("no V line for #{call}: #{inspect(other)}")

  defp w(n) when n < 0, do: {:word, :i64, n + @mod}
  defp w(n), do: {:word, :i64, n}

  defp signed_i64(n) do
    n = rem(n, @mod)
    n = if n < 0, do: n + @mod, else: n
    if n >= 9_223_372_036_854_775_808, do: n - @mod, else: n
  end

  defp emit_book!(rel, name) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.cp!(rel, path)
    assert {:ok, [file]} = Muro.emit_v(path)
    assert File.regular?(file)
    dir
  end

  defp emit_text!(name, text) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.write!(path, text)
    assert {:ok, [file]} = Muro.emit_v(path)
    assert File.regular?(file)
    dir
  end

  # Books that fail the positivity check never reach emit_v. Rendering
  # the parse still emits the boxed field, which V can compile.
  defp emit_parsed!(name, text) do
    dir = fresh!()
    assert {:ok, book} = Muro.Parser.parse(text)
    assert {:ok, src} = Muro.Emit.V.render(book, name, [])
    File.write!(Path.join(dir, Path.basename(name, ".muro") <> ".v"), src)
    dir
  end

  defp open_funs!(path), do: open_book!(elem(Muro.Load.file(path), 1))

  defp open_text!(name, text) do
    path = Path.join(fresh!(), name)
    File.write!(path, text)
    {:ok, book} = Muro.Load.file(path)
    open_book!(book)
  end

  defp open_book!(book) do
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    Enum.map(funs, &Muro.IR.normalize_fun/1)
  end

  defp ev!(funs, name, args) do
    case Muro.IR.Eval.call(funs, name, args) do
      {:ok, value} -> value
      {:error, reason} -> flunk("eval #{name} #{inspect(args)}: #{inspect(reason)}")
    end
  end

  defp vtest!(dir, args), do: v!(dir, args)

  defp v!(dir, args) do
    {out, code} = System.cmd(@v || "v", args, cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    out
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-v-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
