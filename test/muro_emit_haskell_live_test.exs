defmodule Muro.EmitHaskellLiveTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 600_000

  # Resolved when this file is compiled. Both values are read together
  # so a present ghc does not drop the environment check as unused.
  @ghc System.find_executable("ghc")
  @require System.get_env("MURO_REQUIRE_GHC") == "1"
  @ghc_mode (case {@ghc, @require} do
               {nil, true} -> :fail
               {nil, false} -> :skip
               {_bin, _} -> :run
             end)

  if @ghc_mode == :skip do
    @moduletag skip: "ghc is not available"
  end

  if @ghc_mode == :fail do
    setup_all do
      flunk("MURO_REQUIRE_GHC=1 but ghc was not found on PATH")
    end
  end

  @qualifiers MapSet.new(~w(MuroP MuroNat MuroWord MuroInt MuroBits))
  @controls %{
    0 => "\\NUL",
    1 => "\\SOH",
    2 => "\\STX",
    3 => "\\ETX",
    4 => "\\EOT",
    5 => "\\ENQ",
    6 => "\\ACK",
    7 => "\\a",
    8 => "\\b",
    9 => "\\t",
    10 => "\\n",
    11 => "\\v",
    12 => "\\f",
    13 => "\\r",
    14 => "\\SO",
    15 => "\\SI",
    16 => "\\DLE",
    17 => "\\DC1",
    18 => "\\DC2",
    19 => "\\DC3",
    20 => "\\DC4",
    21 => "\\NAK",
    22 => "\\SYN",
    23 => "\\ETB",
    24 => "\\CAN",
    25 => "\\EM",
    26 => "\\SUB",
    27 => "\\ESC",
    28 => "\\FS",
    29 => "\\GS",
    30 => "\\RS",
    31 => "\\US",
    127 => "\\DEL"
  }

  test "compiled programs agree with the evaluator" do
    dir = fresh!()
    big = Bitwise.bsl(1, 80)

    books = [
      {"examples/half_ok.muro", "HalfOk"},
      {"examples/tree.muro", "Tree"},
      {"examples/either_run.muro", "EitherRun"},
      {"examples/pair.muro", "Pair"},
      {"examples/internal_ok.muro", "InternalOk"},
      {"examples/nats.muro", "Nats"},
      {"examples/zeros.muro", "Zeros"},
      {"examples/higher_order.muro", "HigherOrder"},
      {"examples/word_match.muro", "WordMatch"},
      {"examples/bytes.muro", "Bytes"},
      {"examples/string.muro", "String"},
      {"examples/vec.muro", "Vec"},
      {write_muro!(dir, "arith.muro", minus_src()), "Arith"},
      {write_muro!(dir, "words.muro", words_src()), "Words"},
      {write_muro!(dir, "mangle.muro", mangle_src()), "Mangle"}
    ]

    funs =
      Map.new(books, fn {path, mod} ->
        {mod, emit!(dir, path, mod)}
      end)

    half = funs["HalfOk"]
    tree = funs["Tree"]
    either = funs["EitherRun"]
    pair = funs["Pair"]
    internal = funs["InternalOk"]
    nats = funs["Nats"]
    zeros = funs["Zeros"]
    higher = funs["HigherOrder"]
    word = funs["WordMatch"]
    bytes = funs["Bytes"]
    string = funs["String"]
    vec = funs["Vec"]
    arith = funs["Arith"]
    words = funs["Words"]
    mangle = funs["Mangle"]

    t2 = ev!(tree, "t2", [])
    ones = ev!(vec, "ones1", [])
    ab = {:bytes, "ab"}
    list1 = {:con, "List", "cons", [{:nat, 0}, {:con, "List", "nil", []}]}
    list7 = {:con, "List", "cons", [{:nat, 7}, {:con, "List", "nil", []}]}

    rows = [
      row("half0", "HalfOk.half 0", ev!(half, "half", [{:nat, 0}])),
      row("half1", "HalfOk.half 1", ev!(half, "half", [{:nat, 1}])),
      row("half4", "HalfOk.half 4", ev!(half, "half", [{:nat, 4}])),
      row("half7", "HalfOk.half 7", ev!(half, "half", [{:nat, 7}])),
      row("plus", "HalfOk.plus 2 3", ev!(half, "plus", [{:nat, 2}, {:nat, 3}])),
      {"big", "HalfOk.plus #{big} 3", Integer.to_string(big + 3)},
      row("t2", "Tree.t2", t2),
      row("size", "Tree.sizze Tree.t2", ev!(tree, "size", [t2])),
      row(
        "left",
        "EitherRun.fromLeft (EitherRun.Either_Left' 3)",
        ev!(either, "fromLeft", [{:con, "Either", "left", [{:nat, 3}]}])
      ),
      row(
        "right",
        "EitherRun.fromLeft (EitherRun.Either_Right' ())",
        ev!(either, "fromLeft", [{:con, "Either", "right", [:tt]}])
      ),
      row(
        "addPair",
        "Pair.addPair (Pair.Muro__Pair 1 2)",
        ev!(pair, "addPair", [{:pair, {:nat, 1}, {:nat, 2}}])
      ),
      row(
        "swap",
        "Pair.swap (Pair.Muro__Pair 1 2)",
        ev!(pair, "swap", [{:pair, {:nat, 1}, {:nat, 2}}])
      ),
      row("three", "Pair.three", ev!(pair, "three", [])),
      row("inc", "InternalOk.inc 4", ev!(internal, "inc", [{:nat, 4}])),
      stream_row("nats0", "takeNats 0 (Nats.natsFrom 3)", nats, "natsFrom", [{:nat, 3}], 0),
      stream_row("nats5", "takeNats 5 (Nats.natsFrom 3)", nats, "natsFrom", [{:nat, 3}], 5),
      stream_row("nats8", "takeNats 8 (Nats.natsFrom 0)", nats, "natsFrom", [{:nat, 0}], 8),
      stream_row("zeros4", "takeZeros 4 Zeros.zzeros", zeros, "zeros", [], 4),
      stream_row("hnats", "takeHo 5 HigherOrder.nats", higher, "nats", [], 5),
      row("add2", "HigherOrder.add2", ev!(higher, "add2", [])),
      row("lenone", "HigherOrder.lenzdone", ev!(higher, "len-one", [])),
      row(
        "fromNone",
        "HigherOrder.fromMaybe (0 :: Natural) HigherOrder.Maybe_Nothing'",
        ev!(higher, "fromMaybe", [{:nat, 0}, {:con, "Maybe", "nothing", []}])
      ),
      row(
        "fromJust",
        "HigherOrder.fromMaybe (0 :: Natural) (HigherOrder.Maybe_Just' 4)",
        ev!(higher, "fromMaybe", [{:nat, 0}, {:con, "Maybe", "just", [{:nat, 4}]}])
      ),
      row(
        "length",
        "HigherOrder.length (HigherOrder.List_Cons' (0 :: Natural) HigherOrder.List_Nil')",
        ev!(higher, "length", [list1])
      ),
      row(
        "isJust",
        "HigherOrder.isJust HigherOrder.Maybe_Nothing'",
        ev!(higher, "isJust", [{:con, "Maybe", "nothing", []}])
      ),
      row("adder", "HigherOrder.adder 2 3", ev!(higher, "adder", [{:nat, 2}, {:nat, 3}])),
      row(
        "lookup",
        "HigherOrder.lookup 0 (HigherOrder.List_Cons' (7 :: Natural) HigherOrder.List_Nil')",
        ev!(higher, "lookup", [{:nat, 0}, list7])
      ),
      row("pickT", "WordMatch.pick True", ev!(word, "pick", [true])),
      row("pickF", "WordMatch.pick False", ev!(word, "pick", [false])),
      row(
        "unwrap",
        "WordMatch.unwrap (WordMatch.Muro__Some 9)",
        ev!(word, "unwrap", [{:some, {:word, :u64, 9}}])
      ),
      row("unwrap0", "WordMatch.unwrap WordMatch.Muro__None", ev!(word, "unwrap", [:none])),
      row(
        "eqByte",
        "WordMatch.eqByte 1 1",
        ev!(word, "eqByte", [{:word, :u8, 1}, {:word, :u8, 1}])
      ),
      row(
        "eqByte0",
        "WordMatch.eqByte 1 2",
        ev!(word, "eqByte", [{:word, :u8, 1}, {:word, :u8, 2}])
      ),
      row(
        "nested",
        "WordMatch.nested True (WordMatch.Muro__Some 4)",
        ev!(word, "nested", [true, {:some, {:word, :u64, 4}}])
      ),
      row("helloB", "Bytes.hello", ev!(bytes, "hello", [])),
      row("partsB", "Bytes.parts", ev!(bytes, "parts", [])),
      row("nhello", "Bytes.nzuhello", ev!(bytes, "n_hello", [])),
      row("past", "Bytes.past", ev!(bytes, "past", [])),
      row("at0", "Bytes.at0", ev!(bytes, "at0", [])),
      row("miss", "Bytes.miss", ev!(bytes, "miss", [])),
      row("bytesYes", "Bytes.yes", ev!(bytes, "yes", [])),
      row("accentB", "Bytes.accent", ev!(bytes, "accent", [])),
      row("helloS", "MuroString.hello", ev!(string, "hello", [])),
      row("partsS", "MuroString.parts", ev!(string, "parts", [])),
      row("nl", "MuroString.nl", ev!(string, "nl", [])),
      row("quoted", "MuroString.quoted", ev!(string, "quoted", [])),
      row("slash", "MuroString.slash", ev!(string, "slash", [])),
      row("nul", "MuroString.nul", ev!(string, "nul", [])),
      row("accentS", "MuroString.accent", ev!(string, "accent", [])),
      row("wave", "MuroString.wave", ev!(string, "wave", [])),
      row("emptyS", "MuroString.empty", ev!(string, "empty", [])),
      row("tag", "MuroString.tag", ev!(string, "tag", [])),
      row("slen", "MuroString.n", ev!(string, "n", [])),
      row("two", "MuroString.two", ev!(string, "two", [])),
      row("strYes", "MuroString.yes", ev!(string, "yes", [])),
      row("strNo", "MuroString.no", ev!(string, "no", [])),
      row("sid", "MuroString.id \"ab\"", ev!(string, "id", [{:str, "ab"}])),
      row("twice", "MuroString.twice \"ab\"", ev!(string, "twice", [{:str, "ab"}])),
      row("ones1", "Vec.ones1", ones),
      row("vhead", "Vec.vhead Vec.ones1", ev!(vec, "vhead", [ones])),
      row(
        "vlookup",
        "Vec.lookup (Vec.Fin_Fzzero' 0) Vec.ones1",
        ev!(vec, "lookup", [{:con, "Fin", "fzero", [{:nat, 0}]}, ones])
      ),
      row("sub", "Arith.minus 10 3", ev!(arith, "minus", [{:nat, 10}, {:nat, 3}])),
      row("trunc", "Arith.minus 3 10", ev!(arith, "minus", [{:nat, 3}, {:nat, 10}])),
      {"bigsub", "Arith.minus #{big} 5", Integer.to_string(big - 5)},
      row("qdiv", "Words.qdiv", ev!(words, "qdiv", [])),
      row("odiv", "Words.odiv", ev!(words, "odiv", [])),
      row("minw", "Words.minw", ev!(words, "minw", [])),
      row("neg1", "Words.neg1", ev!(words, "neg1", [])),
      row("shu", "Words.shu", ev!(words, "shu", [])),
      row("sh8", "Words.sh8", ev!(words, "sh8", [])),
      row("wrap", "Words.wrap", ev!(words, "wrap", [])),
      row("under", "Words.under", ev!(words, "under", [])),
      row("headByte", "WordMatch.headByte #{bytes_expr("ab")}", ev!(word, "headByte", [ab])),
      row("mcase", "Mangle.case_k", ev!(mangle, "case", [])),
      row("mmap", "Mangle.map", ev!(mangle, "map", [])),
      row("mfoo", "Mangle.foozq", ev!(mangle, "foo'", [])),
      row("mtrue", "Mangle.true_c", ev!(mangle, "True", [])),
      row("msize", "Mangle.sizze", ev!(mangle, "size", [])),
      row("mtree", "Mangle.t", ev!(mangle, "t", [])),
      row("mbush", "Mangle.b", ev!(mangle, "b", [])),
      row("muroP", "Mangle.m", ev!(mangle, "m", [])),
      row("mabort", "Mangle.murozuzuabort", ev!(mangle, "muro__abort", [])),
      row("mplus", "Mangle.plus 2 3", ev!(mangle, "plus", [{:nat, 2}, {:nat, 3}]))
    ]

    File.write!(Path.join(dir, "Main.hs"), main_src(rows))
    ghc!(dir, ["-Wall", "-Werror", "-O0", "-o", "driver", "Main.hs"])
    {out, code} = System.cmd(Path.join(dir, "driver"), [], cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    assert_rows(out, rows)
  end

  test "a strict accumulator finishes inside a small stack and heap" do
    dir = fresh!()
    path = write_muro!(dir, "strict.muro", strict_src())
    emit!(dir, path, "Strict")
    n = 1_000_000

    File.write!(Path.join(dir, "Main.hs"), """
    module Main (main) where
    import qualified Strict
    main :: IO ()
    main = do
      print (Strict.sumTo 10)
      print (Strict.sumTo #{n})
    """)

    ghc!(dir, ["-Wall", "-Werror", "-O", "-rtsopts", "-o", "strict", "Main.hs"])

    {out, code} =
      System.cmd(Path.join(dir, "strict"), ["+RTS", "-K1m", "-M64m"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert code == 0, out
    assert out == "55\n#{div(n * (n + 1), 2)}\n"

    assert {:nat, 55} == ev!(open_funs!(path), "sumTo", [{:nat, 10}])
  end

  # Eval reports {:error, :abort}. The image binds `muro__abort` to itself,
  # so GHC prints `<<loop>>` and exits 1. A value of builtin `Empty` is the
  # token `Muro__Empty`; evaluation does not check types and is given `tt`.
  test "an unused abort in a pair, an option, a list, or a match aborts like evaluation" do
    dir = fresh!()
    path = write_muro!(dir, "abort.muro", abort_src())
    src = render!(path)
    File.write!(Path.join(dir, "Abort.hs"), src)
    funs = open_funs!(path)

    assert src =~ "let !_ = muro__deep"
    refute src =~ "muro__force"
    assert src =~ "in Muro__Some"

    for {name, args} <- [
          {"boom", [:tt, {:nat, 4}]},
          {"someBoom", [:tt]},
          {"listBoom", [:tt]},
          {"go", [:tt, {:nat, 0}]}
        ] do
      assert {:error, :abort} = Muro.IR.Eval.call(funs, name, args)
    end

    assert {:ok, {:nat, 1}} = Muro.IR.Eval.call(funs, "go", [:tt, {:nat, 1}])
    assert {:ok, {:nat, 3}} = Muro.IR.Eval.call(funs, "readOne", [])

    File.write!(Path.join(dir, "Main.hs"), abort_main())
    ghc!(dir, ["-Wall", "-Werror", "-O0", "-o", "abort", "Main.hs"])
    bin = Path.join(dir, "abort")

    for flag <- ["boom", "some", "list", "go0"] do
      {out, code} = System.cmd("timeout", ["5", bin, flag], cd: dir, stderr_to_stdout: true)
      assert code == 1, "#{flag}\n#{out}"
      assert out =~ "<<loop>>", "#{flag}\n#{out}"
    end

    {out, code} = System.cmd(bin, ["go1"], cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    assert String.trim(out) == "1"

    {out, code} = System.cmd(bin, ["read"], cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    assert String.trim(out) == "3"
  end

  # Parameters before `:` are types to the checker, so this telescope is
  # elaborated from the parse. The emitter keeps the full spine and prints
  # only the `Type` parameters.
  test "a type parameter after a value parameter compiles and matches evaluation" do
    dir = fresh!()
    path = write_muro!(dir, "foo_ix.muro", foo_src())
    {:ok, parsed} = Muro.Parser.parse(File.read!(path))
    book = parsed |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    assert {:ok, src} = Muro.Emit.Haskell.render(book, path, [])
    File.write!(Path.join(dir, "FooIx.hs"), src)
    assert src =~ "val :: Foo MuroNat.Natural"
    assert src =~ "get :: (Foo MuroNat.Natural) -> MuroNat.Natural"
    refute src =~ "val :: Foo\n"

    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    funs = Enum.map(funs, &Muro.IR.normalize_fun/1)
    assert {:ok, val} = Muro.IR.Eval.call(funs, "val", [])
    assert {:ok, {:nat, 2}} = Muro.IR.Eval.call(funs, "get", [val])

    File.write!(Path.join(dir, "Main.hs"), foo_main())
    ghc!(dir, ["-Wall", "-Werror", "-O0", "-o", "foo", "Main.hs"])
    {out, code} = System.cmd(Path.join(dir, "foo"), [], cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    assert String.trim(out) == "2"
  end

  # Every example under examples/ is emitted or refused with a documented
  # reason. Accepted modules typecheck together under ghc -Wall -Werror.
  # The synthetic modules are the ones whose helpers and binders used to
  # warn: one stream helper each, and user names that collided with the
  # old fixed binders.
  test "every accepted example typechecks under -Wall" do
    dir = fresh!()
    root = Path.expand("examples")

    {accepted, refused, failed} =
      root
      |> Path.join("**/*.muro")
      |> Path.wildcard()
      |> Enum.sort()
      |> Enum.reduce({[], [], []}, fn path, {ok, refused, failed} ->
        rel = Path.relative_to(path, root)

        case classify(path) do
          {:compile, src, mod} -> {[{mod, rel, src} | ok], refused, failed}
          {:refuse, msg} -> {ok, [{rel, msg} | refused], failed}
          {:load, msg} -> {ok, [{rel, msg} | refused], failed}
          {:bad, msg} -> {ok, refused, [{rel, msg} | failed]}
        end
      end)

    assert failed == [], Enum.map_join(failed, "\n", fn {rel, msg} -> "#{rel}: #{msg}" end)

    assert Enum.any?(refused, fn {rel, msg} ->
             rel == "ping.muro" and msg =~ "haskell: conform"
           end)

    assert Enum.any?(refused, fn {rel, msg} ->
             rel == "bad_alias.muro" and is_binary(msg)
           end)

    assert Enum.any?(refused, fn {rel, msg} ->
             rel == "nx_add.muro" and msg =~ "haskell: machine"
           end)

    assert Enum.any?(refused, fn {rel, msg} ->
             rel == "gpu_f32_kernels.muro" and msg =~ "haskell: machine in saxpy (fadd)"
           end)

    assert Enum.any?(accepted, fn {_mod, rel, _src} -> rel == "half_ok.muro" end)

    synthetics = [
      {"WallLive", "wall_live.muro", stream_live_src()},
      {"WallLazy", "wall_lazy.muro", stream_l_src()},
      {"WallErased", "wall_erased.muro", stream_e_src()},
      {"WallBoth", "wall_both.muro", stream_el_src()},
      {"WallNames", "wall_names.muro", names_src()}
    ]

    extra =
      Enum.map(synthetics, fn {mod, name, text} ->
        path = write_muro!(dir, name, text)
        src = render!(path)
        {mod, name, src}
      end)

    compile_wall(dir, accepted ++ extra, "wall")

    linear =
      Enum.map(accepted, fn {mod, rel, _src} ->
        {mod, rel, render_linear!(Path.join(root, rel))}
      end) ++
        Enum.map(synthetics, fn {mod, name, _text} ->
          {mod, name, render_linear!(Path.join(dir, name))}
        end)

    assert Enum.any?(linear, fn {_mod, rel, src} ->
             rel == "grades.muro" and src =~ ", LinearTypes #-" and src =~ "%1 ->"
           end)

    assert Enum.any?(accepted, fn {_mod, rel, src} ->
             rel == "half_ok.muro" and not (src =~ ", LinearTypes")
           end)

    assert Enum.any?(accepted, fn {_mod, rel, src} ->
             rel == "linear.muro" and src =~ "data Muro__Chan"
           end)

    compile_wall(dir, linear, "lin")
  end

  test "a binary session, a choice, and a recursive session run and meet" do
    assert meet_ok?(ping_book()) == :ok
    assert meet_ok?(pick_book()) == :ok
    assert meet_ok?(echo_book()) == :ok

    ping = run_session!("Ping", ping_emit(), ping_main())
    assert String.trim(ping) == "0\n1"

    pick = run_session!("Pick", pick_emit(), pick_main())
    assert String.trim(pick) == "7"

    echo = run_session!("Echo", echo_emit(), echo_main())
    assert String.trim(echo) == "4\n9"
  end

  test "a send out of order, a wrong payload, and a missing label do not compile" do
    dir = fresh!()
    write_hs!(dir, "Ping", render_text!("ping.muro", ping_emit()))
    write_hs!(dir, "Pick", render_text!("pick.muro", pick_emit()))

    order =
      ghc_fail!(dir, ["-Wall", "-Werror", "-O0", "-c", "Ping.hs", "BadOrder.hs"], bad_order())

    assert order =~ "Couldn't match"
    assert order =~ "Muro__Send"
    assert order =~ "Muro__Recv"

    payload =
      ghc_fail!(dir, ["-Wall", "-Werror", "-O0", "-c", "Ping.hs", "BadType.hs"], bad_type())

    assert payload =~ "Couldn't match"
    assert payload =~ "Bool"
    assert payload =~ "Natural"

    label =
      ghc_fail!(dir, ["-Wall", "-Werror", "-O0", "-c", "Pick.hs", "BadLabel.hs"], bad_label())

    assert label =~ "Couldn't match"
    assert label =~ "pick0"
    assert label =~ "nope"
  end

  test "a linear binder used twice is refused by muro and by GHC" do
    dir = fresh!()
    path = write_muro!(dir, "twice.muro", twice_src())
    assert {:error, msg} = Muro.check_file(path)
    assert msg =~ "used twice"

    assert {:ok, book} = Muro.Parser.parse(twice_src())

    src =
      case Muro.Emit.Haskell.render(book, path, linear: true) do
        {:ok, src} -> src
        {:error, reason} -> flunk(reason)
      end

    assert src =~ "%1 ->"
    err = ghc_fail!(dir, ["-Wall", "-Werror", "-O0", "-c", "Twice.hs"], src)
    assert err =~ "Couldn't match type"
    assert err =~ "Many"
    assert err =~ "One"

    dropped = write_muro!(dir, "drop.muro", drop_src())
    assert {:error, drop_msg} = Muro.check_file(dropped)
    assert drop_msg =~ "linear variable unused"

    assert {:ok, raw} = Muro.Parser.parse(drop_src())
    {:ok, fall} = Muro.Emit.Haskell.render(raw, dropped, linear: true)

    assert fall =~
             "-- muro__linear_fallback: n is Many because an unused linear binder is not a GHC use"

    write_hs!(dir, "Drop", fall)
    ghc!(dir, ["-Wall", "-Werror", "-O0", "-c", "Drop.hs"])

    unit_src = """
    def consumeUnit : run Π (%1 u : Unit) → Nat :=
      λ (%1 u : Unit) → match u motive (λ _ → Nat) | tt => 7

    def consumeUnitAffine : run Π (u : Unit) → Nat :=
      λ (u : Unit) → match u motive (λ _ → Nat) | tt => 7
    """

    unit_path = write_muro!(dir, "unit_lin.muro", unit_src)
    assert Muro.check_file(unit_path) == :ok
    unit_hs = render_linear!(unit_path)
    assert unit_hs =~ "consumeUnit :: () %1 -> MuroNat.Natural"
    write_hs!(dir, "UnitLin", unit_hs)
    ghc!(dir, ["-Wall", "-Werror", "-O0", "-c", "UnitLin.hs"])
  end

  test "a string literal that mentions qualifiers compiles under -Wall" do
    dir = fresh!()
    path = write_muro!(dir, "marks.muro", marks_src())
    src = render!(path)
    File.write!(Path.join(dir, "Marks.hs"), src)
    funs = open_funs!(path)

    assert src =~ "see MuroNat.Natural"
    assert src =~ "import qualified Prelude as MuroP"
    refute src =~ "import qualified Numeric.Natural"
    refute src =~ "import qualified Data.Word"
    refute src =~ "import qualified Data.Int"
    refute src =~ "import qualified Data.Bits"

    File.write!(Path.join(dir, "Main.hs"), marks_main())
    ghc!(dir, ["-Wall", "-Werror", "-O0", "-o", "marks", "Main.hs"])
    {out, code} = System.cmd(Path.join(dir, "marks"), [], cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    assert String.trim(out) == "False"
    assert ev!(funs, "go", []) == false
  end

  test "a dropped instance with no deriving compiles under -Wall" do
    for {name, text} <- no_derive_cases() do
      dir = fresh!()
      path = write_muro!(dir, name, text)
      src = render!(path)
      mod = Path.basename(name, ".muro") |> Macro.camelize()
      File.write!(Path.join(dir, mod <> ".hs"), src)

      refute src =~ "import qualified Prelude as MuroP", src
      refute src =~ "muro__deep ::", src
      refute src =~ "instance Muro__Rnf ", src

      File.write!(Path.join(dir, "Main.hs"), no_derive_main(mod))
      ghc!(dir, ["-Wall", "-Werror", "-O0", "-o", "go", "Main.hs"])
      {out, code} = System.cmd(Path.join(dir, "go"), [], cd: dir, stderr_to_stdout: true)
      assert code == 0, "#{name}: " <> out
      assert String.trim(out) == "0", "#{name}: " <> out
    end
  end

  test "an unused stream does not run an aborting first head" do
    dir = fresh!()
    path = write_muro!(dir, "lazyhead.muro", lazy_head_src())
    src = render!(path)
    File.write!(Path.join(dir, "Lazyhead.hs"), src)
    funs = open_funs!(path)

    assert src =~ "muro__stream muro__g0 !muro__g1 = Muro__Stream muro__g2 muro__g3"
    refute src =~ "muro__streamL"
    refute src =~ "go seed"

    {:ok, stream} = Muro.IR.Eval.call(funs, "bad", [:tt])
    assert {:ok, {:nat, 0}} = Muro.IR.Eval.call(funs, "ignore", [stream])
    assert {:error, :abort} = Muro.IR.Eval.call(funs, "useHead", [stream])

    File.write!(Path.join(dir, "Main.hs"), lazy_main())
    ghc!(dir, ["-Wall", "-Werror", "-O0", "-o", "lazy", "Main.hs"])
    bin = Path.join(dir, "lazy")

    {out, code} = System.cmd(bin, ["ignore"], cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    assert String.trim(out) == "0"

    {out, code} = System.cmd("timeout", ["5", bin, "use"], cd: dir, stderr_to_stdout: true)
    assert code == 1, out
    assert out =~ "<<loop>>", out
  end

  test "a million-element list is deep-forced in constant stack" do
    dir = fresh!()
    path = write_muro!(dir, "spine.muro", spine_src())
    emit!(dir, path, "Spine")
    funs = open_funs!(path)
    one = {:nat, 1}
    empty = {:con, "List", "nil", []}
    two = {:con, "List", "cons", [one, {:con, "List", "cons", [one, empty]}]}

    assert {:nat, 1} == ev!(funs, "head0", [two])
    assert {:nat, 0} == ev!(funs, "touch", [two])

    File.write!(Path.join(dir, "Main.hs"), spine_main())
    ghc!(dir, ["-Wall", "-Werror", "-O", "-rtsopts", "-o", "spine", "Main.hs"])

    {out, code} =
      System.cmd(Path.join(dir, "spine"), ["+RTS", "-K1m", "-M64m"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert code == 0, out
    assert out == "1\n0\n1\n0\n"
  end

  defp classify(path) do
    case Muro.Load.file(path) do
      {:ok, book} ->
        book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

        case Muro.Emit.Haskell.render(book, path, []) do
          {:ok, src} ->
            case Regex.run(~r/^module ([A-Za-z][A-Za-z0-9_']*)/m, src) do
              [_, mod] -> {:compile, src, mod}
              _ -> {:bad, "no module name"}
            end

          {:error, msg} when is_binary(msg) ->
            if documented_refusal?(msg), do: {:refuse, msg}, else: {:bad, msg}

          other ->
            {:bad, inspect(other)}
        end

      {:error, msg} ->
        {:load, msg}
    end
  end

  defp documented_refusal?(msg) do
    String.contains?(msg, "has no run to emit") or
      String.contains?(msg, "c:mayfail") or
      Regex.match?(
        ~r/haskell: (session|choreography|family|temporal|conform|meet|host|erased|unsupported|opaque|machine|f32)\b/,
        msg
      )
  end

  defp render_linear!(path) do
    {:ok, book} = Muro.Load.file(path)
    book = Muro.Prelude.for_emit(book)

    case Muro.Emit.Haskell.render(book, path, linear: true) do
      {:ok, src} -> src
      {:error, msg} -> flunk("linear emit #{path}: #{msg}")
    end
  end

  defp render_text!(name, text) do
    dir = fresh!()
    path = write_muro!(dir, name, text)
    render!(path)
  end

  defp compile_wall(dir, items, prefix) do
    groups =
      items
      |> Enum.group_by(fn {mod, _rel, _src} -> mod end)
      |> Map.values()
      |> Enum.map(&Enum.with_index/1)

    batches =
      groups
      |> Enum.flat_map(fn indexed ->
        Enum.map(indexed, fn {item, slot} -> {slot, item} end)
      end)
      |> Enum.group_by(fn {slot, _} -> slot end, fn {_, item} -> item end)
      |> Map.values()

    Enum.each(Enum.with_index(batches), fn {batch, i} ->
      sub = Path.join(dir, "#{prefix}#{i}")
      File.mkdir_p!(sub)

      files =
        Enum.map(batch, fn {mod, _rel, src} ->
          name = mod <> ".hs"
          File.write!(Path.join(sub, name), src)
          name
        end)

      ghc!(sub, ["-Wall", "-Werror", "-O0", "-fno-code" | files])
    end)
  end

  defp stream_nu do
    """
    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A
    """
  end

  defp stream_live_src do
    stream_nu() <>
      """
      def natsFrom : run Π (n : Nat) → Stream Nat :=
        λ (n : Nat) → unfold n (λ (+ k : Nat) → (k, suc k))
      """
  end

  defp stream_l_src do
    stream_nu() <>
      """
      def loop : run Π (+ mk : Nat → Stream Nat) → Π (n : Nat) → Stream (Stream Nat) :=
        λ (+ mk : Nat → Stream Nat) → λ (n : Nat) →
          unfold n (λ (+ k : Nat) → (mk k, suc k))
      """
  end

  defp stream_e_src do
    stream_nu() <>
      """
      def zerosE : run Stream Nat :=
        unfold 0 (λ (- _ : Nat) → (0, 0))
      """
  end

  defp stream_el_src do
    stream_nu() <>
      """
      def hold : run Π (+ mk : Nat → Stream Nat) → Stream (Stream Nat) :=
        λ (+ mk : Nat → Stream Nat) →
          unfold 0 (λ (- _ : Nat) → (mk 0, 0))
      """
  end

  defp names_src do
    """
    import "std:maybe.muro"

    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A

    def h : run Nat := 0
    def t : run Nat := suc 0
    def b : run Nat := suc (suc 0)
    def x0 : run Nat := suc (suc (suc 0))
    def muro__b0 : run Nat := 4

    def both : run Π (a : WBool) → Π (b : WBool) → WBool :=
      λ (a : WBool) → λ (b : WBool) →
        let (x, y) = (a, b) in
          match x motive (λ _ → WBool)
            | wtrue => y
            | wfalse => wfalse

    def either : run Π (a : WBool) → Π (b : WBool) → WBool :=
      λ (a : WBool) → λ (b : WBool) →
        let (x, y) = (a, b) in
          match x motive (λ _ → WBool)
            | wtrue => wtrue
            | wfalse => y

    def nest : run Π (a : WBool) → Π (b : WBool) → Π (c : WBool) → Nat :=
      λ (a : WBool) → λ (b : WBool) → λ (c : WBool) →
        match (both (either a b) c) motive (λ _ → Nat)
          | wtrue => suc 0
          | wfalse => 0

    ν Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    def nats : run Π (n : Nat) → Stream Nat :=
      λ (n : Nat) → unfold n (λ (+ k : Nat) → (k, suc k))

    def skip : run Π (s : Stream Nat) → Nat :=
      λ (s : Stream Nat) → let (u, v) = uncons s in h

    def one : run Maybe (U8 × Slice) := sliceUncons b"ab"

    def touchP : run Π (p : Nat × Opt Nat) → Nat :=
      λ (p : Nat × Opt Nat) →
        let (a, o) = p in
          match o motive (λ _ → Nat)
            | wsome n => a
            | wnone => 0
    """
  end

  defp lazy_head_src do
    stream_nu() <>
      """
      def bad : run Π (v : Empty) → Stream Nat :=
        λ (v : Empty) →
          unfold 0 (λ (+ k : Nat) → (matchEmpty v motive (λ _ → Nat), suc k))

      def ignore : run Π (_ : Stream Nat) → Nat :=
        λ (_ : Stream Nat) → 0

      def useHead : run Π (s : Stream Nat) → Nat :=
        λ (s : Stream Nat) →
          let (h, _) = uncons s in h
      """
  end

  defp lazy_main do
    """
    module Main (main) where

    import qualified Lazyhead
    import System.Environment (getArgs)
    import Prelude

    main :: IO ()
    main = do
      args <- getArgs
      case args of
        ["ignore"] -> print (Lazyhead.ignore (Lazyhead.bad Lazyhead.Muro__Empty))
        ["use"] -> print (Lazyhead.useHead (Lazyhead.bad Lazyhead.Muro__Empty))
        _ -> putStrLn "usage"
    """
  end

  defp spine_src do
    """
    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A

    def touch : run Π (xs : List Nat) → Nat :=
      λ (xs : List Nat) → 0

    def head0 : run Π (xs : List Nat) → Nat :=
      λ (xs : List Nat) →
        match xs motive (λ _ → Nat)
          | nil => 0
          | cons n _ => n
    """
  end

  defp spine_main do
    """
    module Main (main) where

    import qualified Spine
    import Numeric.Natural (Natural)
    import Prelude

    one :: Natural
    one = 1

    build :: Int -> Spine.List Natural
    build n = go n Spine.List_Nil'
      where
        go 0 acc = acc
        go k acc = go (k - 1) (Spine.List_Cons' one acc)

    main :: IO ()
    main = do
      print (Spine.head0 (build 2))
      print (Spine.touch (build 2))
      print (Spine.head0 (build 1000000))
      print (Spine.touch (build 1000000))
    """
  end

  defp row(label, expr, value), do: {label, expr, show(value)}

  defp stream_row(label, expr, funs, name, args, n) do
    stream = ev!(funs, name, args)

    case Muro.IR.Eval.take(funs, stream, n) do
      {:ok, heads} -> {label, expr, show_list(heads)}
      {:error, reason} -> flunk("take #{name}: #{inspect(reason)}")
    end
  end

  defp assert_rows(out, rows) do
    got =
      out
      |> String.split("\n", trim: true)
      |> Map.new(fn line ->
        case String.split(line, "=", parts: 2) do
          [k, v] -> {k, v}
          _ -> flunk("bad driver line: #{line}\n#{out}")
        end
      end)

    Enum.each(rows, fn {label, _expr, expected} ->
      case Map.fetch(got, label) do
        {:ok, ^expected} -> :ok
        {:ok, other} -> flunk("#{label}\nexpected: #{expected}\ngot:      #{other}")
        :error -> flunk("missing #{label} in:\n#{out}")
      end
    end)
  end

  defp main_src(rows) do
    body =
      Enum.map_join(rows, "\n", fn {label, expr, _} ->
        "  putStrLn (\"#{label}=\" ++ show (#{expr}))"
      end)

    """
    module Main (main) where

    import qualified HalfOk
    import qualified Tree
    import qualified EitherRun
    import qualified Pair
    import qualified InternalOk
    import qualified Nats
    import qualified Zeros
    import qualified HigherOrder
    import qualified WordMatch
    import qualified Bytes
    import qualified String as MuroString
    import qualified Vec
    import qualified Arith
    import qualified Words
    import qualified Mangle
    import Numeric.Natural (Natural)

    takeNats :: Int -> Nats.Muro__Stream a -> [a]
    takeNats n s
      | n <= 0 = []
      | otherwise = case s of
          Nats.Muro__Stream h t -> h : takeNats (n - 1) t

    takeZeros :: Int -> Zeros.Muro__Stream a -> [a]
    takeZeros n s
      | n <= 0 = []
      | otherwise = case s of
          Zeros.Muro__Stream h t -> h : takeZeros (n - 1) t

    takeHo :: Int -> HigherOrder.Muro__Stream a -> [a]
    takeHo n s
      | n <= 0 = []
      | otherwise = case s of
          HigherOrder.Muro__Stream h t -> h : takeHo (n - 1) t

    main :: IO ()
    main = do
    #{body}
    """
  end

  defp emit!(dir, path, mod) do
    src = render!(path)
    File.write!(Path.join(dir, mod <> ".hs"), src)
    open_funs!(path)
  end

  defp render!(path) do
    {:ok, book} = Muro.Load.file(path)
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    case Muro.Emit.Haskell.render(book, path, []) do
      {:ok, src} -> src
      {:error, msg} -> flunk("emit #{path}: #{msg}")
    end
  end

  defp open_funs!(path) do
    {:ok, book} = Muro.Load.file(path)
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

  defp ghc!(dir, args) do
    {out, code} = System.cmd(ghc_bin!(), args, cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    out
  end

  defp ghc_fail!(dir, args, source) do
    file = List.last(args)
    File.write!(Path.join(dir, file), source)
    {out, code} = System.cmd(ghc_bin!(), args, cd: dir, stderr_to_stdout: true)
    assert code != 0, out
    out
  end

  # @ghc is nil when ghc is missing; System.cmd/3 does not accept nil.
  # Tests in this file skip or flunk first, but the helpers must still
  # pass a binary path to the typer.
  defp ghc_bin! do
    case @ghc do
      bin when is_binary(bin) -> bin
      _ -> raise "ghc was not found on PATH"
    end
  end

  defp write_hs!(dir, mod, src) do
    File.write!(Path.join(dir, mod <> ".hs"), src)
  end

  defp run_session!(mod, text, main) do
    dir = fresh!()
    src = render_text!(String.downcase(mod) <> ".muro", text)
    write_hs!(dir, mod, src)
    File.write!(Path.join(dir, "Main.hs"), main)
    ghc!(dir, ["-Wall", "-Werror", "-O0", "-o", "go", "Main.hs"])
    {out, code} = System.cmd(Path.join(dir, "go"), [], cd: dir, stderr_to_stdout: true)
    assert code == 0, out
    out
  end

  defp meet_ok?(text) do
    dir = fresh!()
    path = write_muro!(dir, "meet.muro", text)
    {:ok, book} = Muro.Load.file(path)
    [left, right] = Enum.filter(book, &(Map.get(&1, :kind) == :conform))
    Muro.Meet.meets(left.proc, right.proc, book)
  end

  defp ping_emit do
    """
    session ping := recv Nat (send Nat end)
    session back := dual ping
    """
  end

  defp ping_book do
    ping_emit() <>
      """
      conform pong : ping := get (n : Nat) (put 1 done)
      conform caller : back := put 0 (get (m : Nat) done)
      """
  end

  defp pick_emit do
    """
    session pick := choose end (send Nat end)
    session back := dual pick
    """
  end

  defp pick_book do
    pick_emit() <>
      """
      conform chosen : pick := pick1 (put 7 done)
      conform offered : back := cover done (get (n : Nat) done)
      """
  end

  defp echo_emit do
    """
    session echo := rec X. recv Nat (send Nat X)
    session back := dual echo
    """
  end

  defp echo_book do
    echo_emit() <>
      """
      conform server : echo := rec X. get (n : Nat) (put n X)
      conform client : back := rec Y. put 4 (get (m : Nat) Y)
      """
  end

  defp ping_main do
    """
    module Main where
    import qualified Prelude as P
    import qualified Ping
    main :: P.IO ()
    main = do
      (c, d) <- Ping.muro__open_ping
      d1 <- Ping.muro__send d 0
      (n, c1) <- Ping.muro__recv c
      c2 <- Ping.muro__send c1 (n P.+ 1)
      (m, d2) <- Ping.muro__recv d1
      Ping.muro__end c2
      Ping.muro__end d2
      P.print n
      P.print m
    """
  end

  defp pick_main do
    """
    module Main where
    import qualified Prelude as P
    import qualified Pick
    main :: P.IO ()
    main = do
      (c, d) <- Pick.muro__open_pick
      c1 <- Pick.muro__pick1 c Pick.muro__lab1
      br <- Pick.muro__offer d
      case br of
        Pick.Muro__Br1 d1 -> do
          c2 <- Pick.muro__send c1 7
          (n, d2) <- Pick.muro__recv d1
          Pick.muro__end c2
          Pick.muro__end d2
          P.print n
        Pick.Muro__Br0 d0 -> do
          Pick.muro__end d0
          P.putStrLn "wrong"
    """
  end

  defp echo_main do
    """
    module Main where
    import qualified Prelude as P
    import qualified Echo
    main :: P.IO ()
    main = do
      (c, d) <- Echo.muro__open_echo
      d1 <- Echo.muro__send (Echo.muro__unfold d) 4
      (n, c1) <- Echo.muro__recv (Echo.muro__unfold c)
      c2 <- Echo.muro__send c1 n
      (m, d2) <- Echo.muro__recv d1
      d3 <- Echo.muro__send (Echo.muro__unfold d2) 9
      (n2, c3) <- Echo.muro__recv (Echo.muro__unfold c2)
      _ <- Echo.muro__send c3 n2
      (m2, _) <- Echo.muro__recv d3
      P.print m
      P.print m2
    """
  end

  defp bad_order do
    """
    module Main where
    import qualified Ping
    main :: IO ()
    main = do
      (c, _) <- Ping.muro__open_ping
      _ <- Ping.muro__send c 0
      return ()
    """
  end

  defp bad_type do
    """
    module Main where
    import qualified Ping
    main :: IO ()
    main = do
      (_, d) <- Ping.muro__open_ping
      _ <- Ping.muro__send d True
      return ()
    """
  end

  defp bad_label do
    """
    {-# LANGUAGE DataKinds #-}
    module Main where
    import qualified Data.Proxy as Proxy
    import qualified Pick
    main :: IO ()
    main = do
      (c, _) <- Pick.muro__open_pick
      _ <- Pick.muro__pick0 c (Proxy.Proxy :: Proxy.Proxy "nope")
      return ()
    """
  end

  defp twice_src do
    """
    def twice : run Π (n : (1, 0) Nat) → Nat :=
      λ (n : (1, 0) Nat) → plus n n
    """
  end

  defp drop_src do
    """
    def drop : run Π (n : (1, 0) Nat) → Nat :=
      λ (n : (1, 0) Nat) → 0
    """
  end

  defp write_muro!(dir, name, text) do
    path = Path.join(dir, name)
    File.write!(path, text)
    path
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-hs-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  defp bytes_expr(bin) do
    bin
    |> :binary.bin_to_list()
    |> Enum.reverse()
    |> Enum.reduce("WordMatch.Muro__BytesNil", fn b, acc ->
      "(WordMatch.Muro__BytesCons #{b} #{acc})"
    end)
  end

  defp show(v), do: showp(v, 0)

  defp show_list(xs), do: "[" <> Enum.map_join(xs, ",", &show/1) <> "]"

  defp showp({:nat, n}, d), do: num(n, d)
  defp showp(true, _), do: "True"
  defp showp(false, _), do: "False"
  defp showp(:tt, _), do: "()"
  defp showp(:none, _), do: "Muro__None"
  defp showp({:word, :i64, n}, d), do: num(signed_i64(n), d)
  defp showp({:word, _, n}, d), do: num(n, d)
  defp showp({:str, bin}, _), do: show_string(bin)
  defp showp({:some, v}, d), do: app_show("Muro__Some", [v], d)
  defp showp({:pair, a, b}, d), do: app_show("Muro__Pair", [a, b], d)
  defp showp({:bytes, bin}, d), do: paren(d > 10 and bin != "", bytes_text(bin))
  defp showp({:con, data, ctor, fields}, d), do: app_show(ctor_name(data, ctor), fields, d)

  defp showp(other, _) do
    flunk("no Show for #{inspect(other)}")
  end

  defp app_show(name, [], _), do: name

  defp app_show(name, fields, d) do
    inner = name <> " " <> Enum.map_join(fields, " ", &showp(&1, 11))
    paren(d > 10, inner)
  end

  defp bytes_text(""), do: "Muro__BytesNil"

  defp bytes_text(bin) do
    bin
    |> :binary.bin_to_list()
    |> Enum.reverse()
    |> Enum.reduce("Muro__BytesNil", fn b, acc ->
      "Muro__BytesCons #{b} " <> paren(acc != "Muro__BytesNil", acc)
    end)
  end

  defp num(n, d) when is_integer(n) and n < 0 and d > 6, do: "(" <> Integer.to_string(n) <> ")"
  defp num(n, _), do: Integer.to_string(n)

  defp paren(true, s), do: "(" <> s <> ")"
  defp paren(false, s), do: s

  defp signed_i64(n) do
    mod = 18_446_744_073_709_551_616
    n = rem(n, mod)
    n = if n < 0, do: n + mod, else: n
    if n >= 9_223_372_036_854_775_808, do: n - mod, else: n
  end

  defp show_string(bin) do
    chars = String.to_charlist(bin)

    body =
      chars
      |> Enum.with_index()
      |> Enum.map_join(fn {c, i} ->
        lit = show_char(c)
        nxt = Enum.at(chars, i + 1)

        if c > 127 and is_integer(nxt) and nxt in ?0..?9 do
          lit <> "\\&"
        else
          lit
        end
      end)

    "\"" <> body <> "\""
  end

  defp show_char(?"), do: "\\\""
  defp show_char(?\\), do: "\\\\"
  defp show_char(c) when c >= 32 and c <= 126, do: <<c>>
  defp show_char(c) when c > 127, do: "\\" <> Integer.to_string(c)
  defp show_char(c), do: Map.fetch!(@controls, c)

  defp ctor_name(data, ctor) do
    type_name(data) <> "_" <> type_base(ctor)
  end

  defp type_name(name) do
    base = type_base(name)
    if MapSet.member?(@qualifiers, base), do: base <> "_2", else: base
  end

  defp type_base(name) do
    enc = Muro.Emit.Name.encode(name)

    cond do
      enc =~ ~r/^[A-Z]/ -> enc
      enc =~ ~r/^[a-z]/ -> upfirst(enc) <> "'"
      true -> "N" <> enc
    end
  end

  defp upfirst(s) do
    {a, b} = String.split_at(s, 1)
    String.upcase(a) <> b
  end

  defp minus_src do
    """
    def minus : run Π (m : Nat) → Π (n : Nat) → Nat :=
      λ (m : Nat) → λ (n : Nat) →
        match n motive (λ _ → Nat)
          | 0 => m
          | suc q =>
              (match m motive (λ _ → Nat)
                | 0 => 0
                | suc p => minus p q)
    """
  end

  defp words_src do
    """
    def qdiv : run Opt U64 := divi (toU64 1) (toU64 0)

    def odiv : run Opt U64 := divi (toU64 7) (toU64 2)

    def minw : run I64 := toI64 9223372036854775808

    def neg1 : run I64 := subi (toI64 0) (toI64 1)

    def shu : run U32 := shli (toU32 1) 32

    def sh8 : run U8 := shli (toU8 1) 8

    def wrap : run U8 := addi (toU8 255) (toU8 1)

    def under : run U8 := subi (toU8 0) (toU8 1)
    """
  end

  defp strict_src do
    """
    def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) →
        match n motive (λ _ → Nat)
          | 0 => m
          | suc n1 => suc (plus n1 m)

    def loop : run Π (+ n : Nat) → Π (acc : Nat) → Nat :=
      λ (+ n : Nat) → λ (acc : Nat) →
        match n motive (λ _ → Nat)
          | 0 => acc
          | suc p => loop p (plus acc n)

    def sumTo : run Π (n : Nat) → Nat :=
      λ (n : Nat) → loop n 0
    """
  end

  defp mangle_src do
    """
    data Tree : Type where
      leaf : Tree
      node : Tree → Tree → Tree

    data Bush : Type where
      twig : Bush

    data MuroP : Type where
      c : MuroP

    def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
      λ (n : Nat) → λ (m : Nat) →
        match n motive (λ _ → Nat)
          | 0 => m
          | suc n1 => suc (plus n1 m)

    def case : run Nat := 0

    def of : run Nat := 0

    def let : run Nat := 0

    def in : run Nat := 0

    def module : run Nat := 0

    def type : run Nat := 0

    def class : run Nat := 0

    def map : run Nat := suc 0

    def foo' : run Nat := suc (suc 0)

    def id : run Nat := 0

    def True : run Nat := suc 0

    def size : run Nat := 0

    def t : run Tree := leaf

    def b : run Bush := twig

    def muro__abort : run Nat := 0

    def m : run MuroP := c
    """
  end

  defp abort_src do
    """
    def boom : run Π (v : Empty) → Π (n : Nat) → Nat :=
      λ (v : Empty) → λ (n : Nat) →
        let (x, y) = (matchEmpty v motive (λ _ → Nat), n) in y

    def pack : run Π (v : Empty) → Opt String :=
      λ (v : Empty) → wsome (matchEmpty v motive (λ _ → String))

    def someBoom : run Π (v : Empty) → Nat :=
      λ (v : Empty) →
        match (pack v) motive (λ _ → Nat)
          | wsome _ => 1
          | wnone => 0

    data List (A : Type) : Type where
      nil : List A
      cons : A → List A → List A

    def build : run Π (v : Empty) → List (String × Nat) :=
      λ (v : Empty) → cons ("hi", matchEmpty v motive (λ _ → Nat)) nil

    def listBoom : run Π (v : Empty) → Nat :=
      λ (v : Empty) →
        match (build v) motive (λ _ → Nat)
          | nil => 0
          | cons _ _ => 0

    def go : run Π (v : Empty) → Π (+ n : Nat) → Nat :=
      λ (v : Empty) → λ (+ n : Nat) →
        let (x, y) = (match n motive (λ _ → Nat) | 0 => matchEmpty v motive (λ _ → Nat) | suc m => m, n) in y

    def built : run List (String × Nat) := cons ("hi", 3) nil

    def readOne : run Nat :=
      match built motive (λ _ → Nat)
        | nil => 0
        | cons p _ => let (s, k) = p in k
    """
  end

  defp abort_main do
    """
    module Main (main) where

    import qualified Abort
    import System.Environment (getArgs)
    import Prelude

    main :: IO ()
    main = do
      args <- getArgs
      case args of
        ["boom"] -> print (Abort.boom Abort.Muro__Empty 4)
        ["some"] -> print (Abort.someBoom Abort.Muro__Empty)
        ["list"] -> print (Abort.listBoom Abort.Muro__Empty)
        ["go0"] -> print (Abort.go Abort.Muro__Empty 0)
        ["go1"] -> print (Abort.go Abort.Muro__Empty 1)
        ["read"] -> print (Abort.readOne)
        _ -> Prelude.putStrLn "usage"
    """
  end

  defp foo_src do
    """
    data Foo (n : Nat) (A : Type) : Type where
      mk : A → Foo n A

    def val : run Foo 0 Nat := mk (suc (suc 0))

    def get : run Π (a : Foo 0 Nat) → Nat :=
      λ (a : Foo 0 Nat) → match a motive (λ _ → Nat) | mk x => x
    """
  end

  defp no_derive_cases do
    [
      {"fn_one.muro",
       """
       data FnOne : Type where
         mk : (Nat → Nat) → FnOne

       def go : run Nat := 0
       """},
      {"fn_two.muro",
       """
       data FnTwo : Type where
         mk : (Nat → Nat) → (Nat → Nat) → FnTwo

       def go : run Nat := 0
       """},
      {"str_one.muro",
       """
       data StrOne : Type where
         mk : Stream Nat → StrOne

       def go : run Nat := 0
       """},
      {"str_nat.muro",
       """
       data StrNat : Type where
         mk : Nat → Stream Nat → StrNat

       def go : run Nat := 0
       """},
      {"str_two.muro",
       """
       data StrTwo : Type where
         mk : Nat → Nat → Stream Nat → StrTwo

       def go : run Nat := 0
       """}
    ]
  end

  defp no_derive_main(mod) do
    """
    module Main (main) where

    import qualified #{mod}
    import Prelude

    main :: IO ()
    main = print #{mod}.go
    """
  end

  defp marks_src do
    """
    def go : run WBool :=
      strEq
        "see MuroNat.Natural MuroWord.Word8 MuroInt.Int64 MuroBits.shiftL MuroP.Eq MuroP.Show"
        "x"
    """
  end

  defp marks_main do
    """
    module Main (main) where

    import qualified Marks
    import Prelude

    main :: IO ()
    main = print Marks.go
    """
  end

  defp foo_main do
    """
    module Main (main) where

    import qualified FooIx
    import Prelude

    main :: IO ()
    main = print (FooIx.get FooIx.val)
    """
  end
end
