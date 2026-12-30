defmodule Muro.RunTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  @moduletag timeout: 180_000

  @ramanujan_book "examples/ramanujan.muro"
  @ramanujan_prefix "262537412640768743.99999999999925"
  @ramanujan_lo_40 "262537412640768743.9999999999992500720049825225599919528261"
  @ramanujan_hi_40_outward "262537412640768743.9999999999992500726254822511329652764645"

  describe "acceptance: ramanujanAt 120 16 160 --decimal 40" do
    test "muro run prints outward-rounded bounds matching the Ramanujan test" do
      args = ["run", @ramanujan_book, "ramanujanAt", "120", "16", "160", "--decimal", "40"]
      {out, err, code} = cli(args)

      assert code == 0
      assert err == ""
      assert out == "[#{@ramanujan_lo_40}, #{@ramanujan_hi_40_outward}]\n"

      assert [_, lo_str, hi_str] = Regex.run(~r/\A\[([^,]+), ([^\]]+)\]\n\z/, out)
      assert String.starts_with?(lo_str, @ramanujan_prefix)
      assert String.starts_with?(hi_str, @ramanujan_prefix)
      assert String.starts_with?(hi_str, "262537412640768743.")
      assert lo_str < hi_str

      # Verify outward rounding explicitly against the exact stored endpoints:
      # lo_rounded <= lo_exact < lo_rounded + 10^-40
      # hi_rounded - 10^-40 < hi_exact <= hi_rounded
      mod = Module.concat(Muro, "RamVerify#{System.unique_integer([:positive])}")
      assert {:ok, src} = Muro.emit_file(@ramanujan_book, mod)

      try do
        {[{^mod, _}], _} = Code.with_diagnostics(fn -> Code.compile_string(src) end)

        assert {:iv, {:rq, :posS, lo_n, lo_d}, {:rq, :posS, hi_n, hi_d}} =
                 mod.ramanujanAt(120, 16, 160)

        lo_den = lo_d + 1
        hi_den = hi_d + 1
        scale = Integer.pow(10, 40)

        lo_scaled = parse_decimal_scaled(lo_str, 40)
        hi_scaled = parse_decimal_scaled(hi_str, 40)

        # Remainder is nonzero at 40 places, so strict inequalities hold on both sides.
        assert rem(lo_n * scale, lo_den) != 0
        assert rem(hi_n * scale, hi_den) != 0

        assert lo_scaled * lo_den < lo_n * scale
        assert lo_n * scale < (lo_scaled + 1) * lo_den

        assert (hi_scaled - 1) * hi_den < hi_n * scale
        assert hi_n * scale < hi_scaled * hi_den
      after
        :code.purge(mod)
        :code.delete(mod)
        :code.purge(mod)
      end

      # Mix task agrees byte for byte.
      {mix_out, mix_err} =
        capture_mix(fn ->
          Mix.Tasks.Muro.Run.run([
            @ramanujan_book,
            "ramanujanAt",
            "120",
            "16",
            "160",
            "--decimal",
            "40"
          ])
        end)

      assert mix_out == out
      assert mix_err == ""
    end
  end

  describe "Muro.Run.format_decimal/4 exact rounding" do
    test "outward rounding (:down and :up) on positive, negative, zero, and carry cases" do
      # Positive inexact
      assert Muro.Run.format_decimal(1, 3, 2, :down) == "0.33"
      assert Muro.Run.format_decimal(1, 3, 2, :up) == "0.34"
      assert Muro.Run.format_decimal(2, 3, 2, :down) == "0.66"
      assert Muro.Run.format_decimal(2, 3, 2, :up) == "0.67"

      # Negative inexact: down goes further negative, up goes toward zero
      assert Muro.Run.format_decimal(-1, 3, 2, :down) == "-0.34"
      assert Muro.Run.format_decimal(-1, 3, 2, :up) == "-0.33"
      assert Muro.Run.format_decimal(-2, 3, 2, :down) == "-0.67"
      assert Muro.Run.format_decimal(-2, 3, 2, :up) == "-0.66"

      # Exact endpoints are unchanged by :down and :up
      assert Muro.Run.format_decimal(1, 4, 2, :down) == "0.25"
      assert Muro.Run.format_decimal(1, 4, 2, :up) == "0.25"
      assert Muro.Run.format_decimal(-3, 4, 2, :down) == "-0.75"
      assert Muro.Run.format_decimal(-3, 4, 2, :up) == "-0.75"

      # Tiny values near zero never print -0.00
      assert Muro.Run.format_decimal(1, 1000, 2, :down) == "0.00"
      assert Muro.Run.format_decimal(1, 1000, 2, :up) == "0.01"
      assert Muro.Run.format_decimal(-1, 1000, 2, :down) == "-0.01"
      assert Muro.Run.format_decimal(-1, 1000, 2, :up) == "0.00"
      assert Muro.Run.format_decimal(0, 7, 3, :down) == "0.000"
      assert Muro.Run.format_decimal(0, 7, 3, :up) == "0.000"

      # Zero decimal places
      assert Muro.Run.format_decimal(1, 3, 0, :down) == "0"
      assert Muro.Run.format_decimal(1, 3, 0, :up) == "1"
      assert Muro.Run.format_decimal(-1, 3, 0, :down) == "-1"
      assert Muro.Run.format_decimal(-1, 3, 0, :up) == "0"
      assert Muro.Run.format_decimal(-3, 3, 0, :down) == "-1"
      assert Muro.Run.format_decimal(-3, 3, 0, :up) == "-1"
      assert Muro.Run.format_decimal(0, 1, 0, :down) == "0"

      # Carry across the decimal point
      assert Muro.Run.format_decimal(999, 1000, 2, :down) == "0.99"
      assert Muro.Run.format_decimal(999, 1000, 2, :up) == "1.00"
      assert Muro.Run.format_decimal(-999, 1000, 2, :down) == "-1.00"
      assert Muro.Run.format_decimal(-999, 1000, 2, :up) == "-0.99"
    end

    test "round half to even (:nearest_even) on ties and large numbers" do
      assert Muro.Run.format_decimal(1, 2, 0, :nearest_even) == "0"
      assert Muro.Run.format_decimal(3, 2, 0, :nearest_even) == "2"
      assert Muro.Run.format_decimal(5, 2, 0, :nearest_even) == "2"
      assert Muro.Run.format_decimal(7, 2, 0, :nearest_even) == "4"
      assert Muro.Run.format_decimal(-1, 2, 0, :nearest_even) == "0"
      assert Muro.Run.format_decimal(-3, 2, 0, :nearest_even) == "-2"
      assert Muro.Run.format_decimal(-5, 2, 0, :nearest_even) == "-2"

      assert Muro.Run.format_decimal(1, 20, 1, :nearest_even) == "0.0"
      assert Muro.Run.format_decimal(3, 20, 1, :nearest_even) == "0.2"
      assert Muro.Run.format_decimal(25, 100, 1, :nearest_even) == "0.2"
      assert Muro.Run.format_decimal(35, 100, 1, :nearest_even) == "0.4"
      assert Muro.Run.format_decimal(-1, 1000, 2, :nearest_even) == "0.00"

      # Exact big-integer arithmetic (100+ digits)
      big = Integer.pow(10, 100) + 1
      assert Muro.Run.format_decimal(big, 3, 5, :down) == String.duplicate("3", 100) <> ".66666"
      assert Muro.Run.format_decimal(big, 3, 5, :up) == String.duplicate("3", 100) <> ".66667"
    end
  end

  describe "evaluating run definitions across types" do
    test "evaluates Nat, pairs, strings, bytes, slices, and machine words" do
      assert {"4\n", "", 0} == cli(["run", "examples/half_ok.muro", "half", "8"])
      assert {"0\n", "", 0} == cli(["run", "examples/half_ok.muro", "half", "0"])
      assert {"2166136261\n", "", 0} == cli(["run", "examples/fnv.muro", "hashEmpty"])
      assert {"3826002220\n", "", 0} == cli(["run", "examples/fnv_slice.muro", "hash", ~s(b"a")])
      assert {"-2\n", "", 0} == cli(["run", "examples/nx_add.muro", "addI", "-5", "3"])
      assert {"\"hihi\"\n", "", 0} == cli(["run", "examples/string.muro", "twice", "hi"])
      assert {"just (97, b\"b\")\n", "", 0} == cli(["run", "examples/bytes-uncons.muro", "one"])
      assert {"b\"a\"\n", "", 0} == cli(["run", "examples/word_match.muro", "pickBytes", "wtrue"])

      assert {"b\"b\"\n", "", 0} ==
               cli(["run", "examples/word_match.muro", "pickBytes", "wfalse"])
    end

    test "evaluates matches on the result of a Nat match via Muro.Run.eval" do
      dir = tmp_dir()

      book =
        write_book(dir, "nested_nat_run.muro", """
        import "std:bool.muro"
        import "std:maybe.muro"

        def u8eq : run Π (x : U8) → Π (y : U8) → Bool :=
          λ (x : U8) → λ (y : U8) →
            match (eqi x y) motive (λ _ → Bool)
              | wtrue => true
              | wfalse => false

        def u64eq : run Π (x : U64) → Π (y : U64) → Bool :=
          λ (x : U64) → λ (y : U64) →
            match (eqi x y) motive (λ _ → Bool)
              | wtrue => true
              | wfalse => false

        def u8lt : run Π (x : U8) → Π (y : U8) → Bool :=
          λ (x : U8) → λ (y : U8) →
            match (lti x y) motive (λ _ → Bool)
              | wtrue => true
              | wfalse => false

        def lower : run Π (+ b : U8) → U8 :=
          λ (+ b : U8) →
            match (and (not (u8lt b (toU8 65))) (not (u8lt (toU8 90) b))) motive (λ _ → U8)
              | true => addi b (toU8 32)
              | false => b

        def u64nil : run Π (n : U64) → Bool :=
          λ (n : U64) → u64eq n (toU64 0)

        def byteAt : run Π (+ s : Slice) → Π (i : U64) → U8 :=
          λ (+ s : Slice) → λ (i : U64) →
            match (sliceGet s i) motive (λ _ → U8)
              | wsome b => b
              | wnone => toU8 0

        def nameEqStep : run Π (a : Slice) → Π (target : Slice) → Π (b : U8) → Π (r : Slice) → Π (+ acc : U64) → U64 :=
          λ (a : Slice) → λ (target : Slice) → λ (b : U8) → λ (r : Slice) → λ (+ acc : U64) →
            match (u64nil acc) motive (λ _ → U64)
              | true =>
                  (match (u8eq (lower b) (lower (byteAt target (subi (sliceLen a) (addi (sliceLen r) (toU64 1)))))) motive (λ _ → U64)
                    | true => toU64 0
                    | false => toU64 1)
              | false => acc

        def nameEq : run Π (+ a : Slice) → Π (+ b : Slice) → Bool :=
          λ (+ a : Slice) → λ (+ b : Slice) →
            match (u64eq (sliceLen a) (sliceLen b)) motive (λ _ → Bool)
              | true =>
                  u64nil
                    (sliceFold U64 (toU64 0)
                      (λ (c : U8) → λ (r : Slice) → λ (acc : U64) → nameEqStep a b c r acc)
                      a)
              | false => false

        def pick : run Π (n : Nat) → Π (m : Nat) → Nat :=
          λ (n : Nat) → λ (m : Nat) →
            match (match n motive (λ _ → Nat) | 0 => 0 | suc p => p) motive (λ _ → Nat)
              | 0 => m
              | suc q => q

        def checkNatSlice : run Π (n : Nat) → Bool :=
          λ (n : Nat) →
            nameEq (match n motive (λ _ → Slice) | 0 => b"Host" | suc _ => b"Other") b"host"
        """)

      assert {:ok, "7"} == Muro.Run.eval(book, "pick", ["1", "7"])
      assert {:ok, "1"} == Muro.Run.eval(book, "pick", ["3", "7"])
      assert {:ok, "true"} == Muro.Run.eval(book, "checkNatSlice", ["0"])
      assert {:ok, "false"} == Muro.Run.eval(book, "checkNatSlice", ["1"])
      assert {"7\n", "", 0} == cli(["run", book, "pick", "0", "7"])
      assert {"true\n", "", 0} == cli(["run", book, "checkNatSlice", "0"])
    end

    test "evaluates rationals, intervals, dyadics, and outward decimal rounding" do
      dir = tmp_dir()

      book =
        write_book(dir, "rats.muro", """
        data Sign : Type where
          posS : Sign
          negS : Sign

        data Rq : Type where
          rq : Π (s : Sign) → Π (n : Nat) → Π (d : Nat) → Rq

        data Iv : Type where
          pt : Π (r : Rq) → Iv
          iv : Π (lo : Rq) → Π (hi : Rq) → Iv

        data Q : Type where
          dyad : Π (n : Nat) → Π (e : Nat) → Q

        def idRq : run Π (r : Rq) → Rq := λ (r : Rq) → r
        def idIv : run Π (i : Iv) → Iv := λ (i : Iv) → i
        def unreduced : run Rq := rq posS 6 3
        def zeroNeg : run Rq := rq negS 0 4
        def twoInt : run Rq := rq posS 2 0
        def posBox : run Iv := iv (rq posS 1 2) (rq posS 2 2)
        def negBox : run Iv := iv (rq negS 2 2) (rq negS 1 2)
        def crossBox : run Iv := iv (rq negS 1 2) (rq posS 1 2)
        def carryBox : run Iv := iv (rq posS 0 0) (rq posS 999 999)
        def ptThird : run Iv := pt (rq posS 1 2)
        def ptHalf : run Iv := pt (rq posS 1 1)
        def dyadVal : run Q := dyad 3 2
        """)

      # Reduced rational printing
      assert {"3/2\n", "", 0} == cli(["run", book, "unreduced"])
      assert {"0\n", "", 0} == cli(["run", book, "zeroNeg"])
      assert {"2\n", "", 0} == cli(["run", book, "twoInt"])
      assert {"3/4\n", "", 0} == cli(["run", book, "dyadVal"])

      # Rational argument forms (integer, fraction, negative, decimal)
      assert {"-3/4\n", "", 0} == cli(["run", book, "idRq", "-3/4"])
      assert {"3/2\n", "", 0} == cli(["run", book, "idRq", "1.5"])
      assert {"-1/4\n", "", 0} == cli(["run", book, "idRq", "-0.25"])
      assert {"-5\n", "", 0} == cli(["run", book, "idRq", "-5"])
      assert {"0\n", "", 0} == cli(["run", book, "idRq", "0/5"])

      # Interval printing and argument forms
      assert {"[1/3, 2/3]\n", "", 0} == cli(["run", book, "posBox"])
      assert {"[-2/3, -1/3]\n", "", 0} == cli(["run", book, "negBox"])
      assert {"[1/3, 1/3]\n", "", 0} == cli(["run", book, "ptThird"])
      assert {"[-1/2, 3/4]\n", "", 0} == cli(["run", book, "idIv", "[-1/2, 3/4]"])
      assert {"[3/2, 3/2]\n", "", 0} == cli(["run", book, "idIv", "1.5"])

      # --decimal on single rationals and dyadics (round half to even)
      assert {"1.50\n", "", 0} == cli(["run", book, "unreduced", "--decimal", "2"])
      assert {"2\n", "", 0} == cli(["run", book, "unreduced", "--decimal", "0"])
      assert {"0.000\n", "", 0} == cli(["run", book, "zeroNeg", "--decimal", "3"])
      assert {"0.75\n", "", 0} == cli(["run", book, "dyadVal", "--decimal", "2"])
      assert {"0.8\n", "", 0} == cli(["run", book, "dyadVal", "--decimal", "1"])

      # --decimal on intervals (outward rounding)
      assert {"[0.33, 0.67]\n", "", 0} == cli(["run", book, "posBox", "--decimal", "2"])
      assert {"[0, 1]\n", "", 0} == cli(["run", book, "posBox", "--decimal", "0"])
      assert {"[-0.67, -0.33]\n", "", 0} == cli(["run", book, "negBox", "--decimal", "2"])
      assert {"[-1, 0]\n", "", 0} == cli(["run", book, "negBox", "--decimal", "0"])
      assert {"[-0.34, 0.34]\n", "", 0} == cli(["run", book, "crossBox", "--decimal", "2"])
      assert {"[0.00, 1.00]\n", "", 0} == cli(["run", book, "carryBox", "--decimal", "2"])
      assert {"[0.33, 0.34]\n", "", 0} == cli(["run", book, "ptThird", "--decimal", "2"])
      assert {"[0.50, 0.50]\n", "", 0} == cli(["run", book, "ptHalf", "--decimal", "2"])

      # Flag before positional args works too
      assert {"[0.33, 0.67]\n", "", 0} == cli(["run", "--decimal", "2", book, "posBox"])
    end

    test "evaluates lists, constructors, words, atoms, unit, aliases, and reserved names" do
      dir = tmp_dir()

      book =
        write_book(dir, "all.muro", """
        import "std:bool.muro"
        import "std:list.muro"

        data Tree : Type where
          leaf : Nat → Tree
          node : Tree → Tree → Tree

        data State : Type where
          is-on : State
          is-off : State

        def Count : spec Type := Nat
        def Fn : spec Type := Π (n : Nat) → Nat

        def flip-state : run Π (s : State) → State :=
          λ (s : State) →
            match s motive (λ _ → State)
              | is-on => is-off
              | is-off => is-on

        def nums : run List Nat := cons 1 (cons 2 (cons 3 nil))
        def emptyList : run List Nat := nil
        def nested : run List (List Nat) := cons (cons 1 nil) (cons nil nil)
        def sampleTree : run Tree := node (leaf 1) (node (leaf 2) (leaf 3))
        def maybeJust : run Maybe (Maybe Nat) := just (just 7)
        def maybeNothing : run Maybe Nat := nothing
        def addU8 : run Π (a : U8) → Π (b : U8) → U8 := λ (a : U8) → λ (b : U8) → addi a b
        def addU32 : run Π (a : U32) → Π (b : U32) → U32 := λ (a : U32) → λ (b : U32) → addi a b
        def addU64 : run Π (a : U64) → Π (b : U64) → U64 := λ (a : U64) → λ (b : U64) → addi a b
        def divU8 : run Π (a : U8) → Π (b : U8) → Opt U8 := λ (a : U8) → λ (b : U8) → divi a b
        def isNoneU8 : run Π (x : Opt U8) → WBool :=
          λ (x : Opt U8) →
            match x motive (λ _ → WBool)
              | wsome _ => wfalse
              | wnone => wtrue
        def isNoneI64 : run Π (x : Opt I64) → WBool :=
          λ (x : Opt I64) →
            match x motive (λ _ → WBool)
              | wsome _ => wfalse
              | wnone => wtrue
        def isNoneBool : run Π (x : Opt Bool) → WBool :=
          λ (x : Opt Bool) →
            match x motive (λ _ → WBool)
              | wsome _ => wfalse
              | wnone => wtrue
        def idI64 : run Π (x : I64) → I64 := λ (x : I64) → x
        def idUnit : run Π (u : Unit) → Unit := λ (u : Unit) → u
        def idAtom : run Π (a : Atom) → Atom := λ (a : Atom) → a
        def idCount : run Π (c : Count) → Count := λ (c : Count) → c
        def incFn : run Fn := λ (n : Nat) → suc n
        def isNilNat : run Π (xs : List Nat) → Bool :=
          λ (xs : List Nat) →
            match xs motive (λ _ → Bool)
              | nil => true
              | cons _ _ => false
        """)

      # Lists and constructors
      assert {"[1, 2, 3]\n", "", 0} == cli(["run", book, "nums"])
      assert {"[]\n", "", 0} == cli(["run", book, "emptyList"])
      assert {"[[1], []]\n", "", 0} == cli(["run", book, "nested"])

      assert {"node (leaf 1) (node (leaf 2) (leaf 3))\n", "", 0} ==
               cli(["run", book, "sampleTree"])

      assert {"just (just 7)\n", "", 0} == cli(["run", book, "maybeJust"])
      assert {"nothing\n", "", 0} == cli(["run", book, "maybeNothing"])

      # Hyphenated names and constructors
      assert {"is-off\n", "", 0} == cli(["run", book, "flip-state", "is-on"])
      assert {"is-on\n", "", 0} == cli(["run", book, "flip-state", "is-off"])

      # Imported Elixir-reserved run names (not, and, or from std:bool.muro)
      assert {"false\n", "", 0} == cli(["run", book, "not", "true"])
      assert {"true\n", "", 0} == cli(["run", book, "not", "false"])
      assert {"false\n", "", 0} == cli(["run", book, "and", "true", "false"])
      assert {"true\n", "", 0} == cli(["run", book, "or", "false", "true"])

      # Machine words (plain and prefixed) and Opt
      assert {"0\n", "", 0} == cli(["run", book, "addU8", "255", "1"])
      assert {"42\n", "", 0} == cli(["run", book, "addU8", "U8#40", "U8#2"])
      assert {"0\n", "", 0} == cli(["run", book, "addU32", "4294967295", "1"])
      assert {"0\n", "", 0} == cli(["run", book, "addU64", "18446744073709551615", "1"])
      assert {"wsome 2\n", "", 0} == cli(["run", book, "divU8", "5", "2"])
      assert {"wnone\n", "", 0} == cli(["run", book, "divU8", "5", "0"])
      assert {"wtrue\n", "", 0} == cli(["run", book, "isNoneU8", "wnone"])
      assert {"wtrue\n", "", 0} == cli(["run", book, "isNoneI64", "wnone"])

      # I64#n signed boundary values
      assert {"9223372036854775807\n", "", 0} ==
               cli(["run", book, "idI64", "I64#9223372036854775807"])

      assert {"-1\n", "", 0} == cli(["run", book, "idI64", "I64#-1"])

      assert {"-9223372036854775808\n", "", 0} ==
               cli(["run", book, "idI64", "I64#-9223372036854775808"])

      # Word Opt and non-word Opt both accept wnone and wsome literals
      assert {"wfalse\n", "", 0} == cli(["run", book, "isNoneU8", "wsome 1"])
      assert {"wfalse\n", "", 0} == cli(["run", book, "isNoneI64", "wsome 1"])
      assert {"wtrue\n", "", 0} == cli(["run", book, "isNoneBool", "wnone"])
      assert {"wfalse\n", "", 0} == cli(["run", book, "isNoneBool", "wsome true"])

      # Unit, Atom, spec type aliases, curried alias, empty list input
      assert {"tt\n", "", 0} == cli(["run", book, "idUnit", "tt"])
      assert {":ok\n", "", 0} == cli(["run", book, "idAtom", ":ok"])
      assert {":foo-bar\n", "", 0} == cli(["run", book, "idAtom", ":foo-bar"])
      assert {"9\n", "", 0} == cli(["run", book, "idCount", "9"])
      assert {"5\n", "", 0} == cli(["run", book, "incFn", "4"])
      assert {"true\n", "", 0} == cli(["run", book, "isNilNat", "[]"])
      assert {"true\n", "", 0} == cli(["run", book, "isNilNat", "nil"])
    end

    test "evaluates indexed data (Vec) return values cleanly" do
      assert {"vcons 0 1 vnil\n", "", 0} ==
               cli(["run", "examples/vec.muro", "ones1"])

      dir = tmp_dir()

      book =
        write_book(dir, "erased_vec.muro", """
        data EVec (A : Type) : Nat → Type where
          evnil  : EVec A 0
          evcons : Π (-n : Nat) → A → EVec A n → EVec A suc(n)

        def pairVec : run EVec Nat 2 := evcons 1 10 (evcons 0 20 evnil)
        def takeEmpty : run Π (v : EVec Nat 0) → Nat := λ (v : EVec Nat 0) → 0
        """)

      assert {"evcons 10 (evcons 20 evnil)\n", "", 0} == cli(["run", book, "pairVec"])

      # Nullary constructors of indexed data types are not accepted as literal arguments.
      assert {"", err, 1} = cli(["run", book, "takeEmpty", "evnil"])
      assert err =~ "unsupported literal argument"
    end

    test "accepts wsome and wnone literal arguments for Opt parameters" do
      dir = tmp_dir()

      book =
        write_book(dir, "opt_args.muro", """
        import "std:bool.muro"
        import "std:list.muro"

        data Sign : Type where
          posS : Sign
          negS : Sign

        data Rq : Type where
          rq : Π (s : Sign) → Π (n : Nat) → Π (d : Nat) → Rq

        data Iv : Type where
          pt : Π (r : Rq) → Iv
          iv : Π (lo : Rq) → Π (hi : Rq) → Iv

        def Count : spec Type := Nat
        def OptCount : spec Type := Opt Count
        def OptArg : spec Π (x : Opt WBool) → Type :=
          λ (x : Opt WBool) →
            match x motive (λ _ → Type)
              | wsome b =>
                (match b motive (λ _ → Type)
                  | wtrue => Nat
                  | wfalse => Unit)
              | wnone => WBool

        def depOpt : run Π (x : Opt WBool) → Π (y : OptArg x) → Nat :=
          λ (x : Opt WBool) →
            match x motive (λ (z : Opt WBool) → Π (y : OptArg z) → Nat)
              | wsome b =>
                (match b motive (λ (b2 : WBool) →
                    Π (y : match b2 motive (λ _ → Type)
                      | wtrue => Nat
                      | wfalse => Unit) → Nat)
                  | wtrue => λ (n : Nat) → plus n 1
                  | wfalse => λ (_ : Unit) → 2)
              | wnone =>
                λ (flag : WBool) →
                  match flag motive (λ _ → Nat)
                    | wtrue => 3
                    | wfalse => 4

        def o : run Opt Nat := wsome 3
        def idOptNat : run Π (x : Opt Nat) → Opt Nat := λ (x : Opt Nat) → x
        def addTenOpt : run Π (x : Opt Nat) → Nat :=
          λ (x : Opt Nat) →
            match x motive (λ _ → Nat)
              | wsome n => plus n 10
              | wnone => 0
        def idOpt2Nat : run Π (x : Opt (Opt Nat)) → Opt (Opt Nat) := λ (x : Opt (Opt Nat)) → x
        def unwrap2Nat : run Π (x : Opt (Opt Nat)) → Nat :=
          λ (x : Opt (Opt Nat)) →
            match x motive (λ _ → Nat)
              | wsome inner =>
                (match inner motive (λ _ → Nat)
                  | wsome n => plus n 100
                  | wnone => 1)
              | wnone => 0
        def idOpt3Nat : run Π (x : Opt (Opt (Opt Nat))) → Opt (Opt (Opt Nat)) :=
          λ (x : Opt (Opt (Opt Nat))) → x
        def idOptU8 : run Π (x : Opt U8) → Opt U8 := λ (x : Opt U8) → x
        def idOpt2U8 : run Π (x : Opt (Opt U8)) → Opt (Opt U8) := λ (x : Opt (Opt U8)) → x
        def idOptI64 : run Π (x : Opt I64) → Opt I64 := λ (x : Opt I64) → x
        def idOptWBool : run Π (x : Opt WBool) → Opt WBool := λ (x : Opt WBool) → x
        def idOptUnit : run Π (x : Opt Unit) → Opt Unit := λ (x : Opt Unit) → x
        def idOptAtom : run Π (x : Opt Atom) → Opt Atom := λ (x : Opt Atom) → x
        def idOptString : run Π (x : Opt String) → Opt String := λ (x : Opt String) → x
        def idOpt2String : run Π (x : Opt (Opt String)) → Opt (Opt String) :=
          λ (x : Opt (Opt String)) → x
        def idOptBytes : run Π (x : Opt Bytes) → Opt Bytes := λ (x : Opt Bytes) → x
        def idOptBool : run Π (x : Opt Bool) → Opt Bool := λ (x : Opt Bool) → x
        def idOptList : run Π (x : Opt (List Nat)) → Opt (List Nat) := λ (x : Opt (List Nat)) → x
        def idOptRq : run Π (x : Opt Rq) → Opt Rq := λ (x : Opt Rq) → x
        def idOptIv : run Π (x : Opt Iv) → Opt Iv := λ (x : Opt Iv) → x
        def idOptCount : run Π (x : OptCount) → OptCount := λ (x : OptCount) → x
        def isNonePair : run Π (x : Opt (Nat × Nat)) → WBool :=
          λ (x : Opt (Nat × Nat)) →
            match x motive (λ _ → WBool)
              | wsome _ => wfalse
              | wnone => wtrue
        def takeOptFn : run Π (x : Opt (Nat → Nat)) → Nat := λ (x : Opt (Nat → Nat)) → 0
        def idMaybeNat : run Π (x : Maybe Nat) → Maybe Nat := λ (x : Maybe Nat) → x
        def idNat : run Π (x : Nat) → Nat := λ (x : Nat) → x
        def idU8 : run Π (x : U8) → U8 := λ (x : U8) → x
        def takeFn : run Π (f : Nat → Nat) → Nat := λ (f : Nat → Nat) → f 0
        """)

      # Issue #541 reproduction: Nat Opt with wsome and wnone
      assert {"wsome 3\n", "", 0} == cli(["run", book, "o"])
      assert {"wsome 3\n", "", 0} == cli(["run", book, "idOptNat", "wsome 3"])
      assert {"wsome 0\n", "", 0} == cli(["run", book, "idOptNat", "wsome 0"])
      assert {"wsome 3\n", "", 0} == cli(["run", book, "idOptNat", "wsome (3)"])
      assert {"wnone\n", "", 0} == cli(["run", book, "idOptNat", "wnone"])
      assert {"13\n", "", 0} == cli(["run", book, "addTenOpt", "wsome 3"])
      assert {"0\n", "", 0} == cli(["run", book, "addTenOpt", "wnone"])

      # Nested Opt forms (2 and 3 levels)
      assert {"wnone\n", "", 0} == cli(["run", book, "idOpt2Nat", "wnone"])
      assert {"wsome wnone\n", "", 0} == cli(["run", book, "idOpt2Nat", "wsome wnone"])
      assert {"wsome wnone\n", "", 0} == cli(["run", book, "idOpt2Nat", "wsome (wnone)"])
      assert {"wsome (wsome 3)\n", "", 0} == cli(["run", book, "idOpt2Nat", "wsome (wsome 3)"])
      assert {"wsome (wsome 3)\n", "", 0} == cli(["run", book, "idOpt2Nat", "wsome ((wsome 3))"])
      assert {"wsome (wsome 3)\n", "", 0} == cli(["run", book, "idOpt2Nat", "wsome ( wsome 3 )"])
      assert {"103\n", "", 0} == cli(["run", book, "unwrap2Nat", "wsome (wsome 3)"])
      assert {"1\n", "", 0} == cli(["run", book, "unwrap2Nat", "wsome wnone"])
      assert {"0\n", "", 0} == cli(["run", book, "unwrap2Nat", "wnone"])

      assert {"wsome (wsome (wsome 3))\n", "", 0} ==
               cli(["run", book, "idOpt3Nat", "wsome (wsome (wsome 3))"])

      assert {"wsome (wsome wnone)\n", "", 0} ==
               cli(["run", book, "idOpt3Nat", "wsome (wsome wnone)"])

      # Word Opt and nested word Opt with plain, prefixed, and signed values
      assert {"wsome 255\n", "", 0} == cli(["run", book, "idOptU8", "wsome 255"])
      assert {"wsome 42\n", "", 0} == cli(["run", book, "idOptU8", "wsome U8#42"])
      assert {"wnone\n", "", 0} == cli(["run", book, "idOptU8", "wnone"])
      assert {"wsome (wsome 255)\n", "", 0} == cli(["run", book, "idOpt2U8", "wsome (wsome 255)"])
      assert {"wsome (wsome 7)\n", "", 0} == cli(["run", book, "idOpt2U8", "wsome (wsome U8#7)"])
      assert {"wsome wnone\n", "", 0} == cli(["run", book, "idOpt2U8", "wsome wnone"])
      assert {"wsome -1\n", "", 0} == cli(["run", book, "idOptI64", "wsome -1"])

      assert {"wsome -9223372036854775808\n", "", 0} ==
               cli(["run", book, "idOptI64", "wsome I64#-9223372036854775808"])

      assert {"wsome 9223372036854775807\n", "", 0} ==
               cli(["run", book, "idOptI64", "wsome I64#9223372036854775807"])

      # Other literal-supporting inner types and spec aliases
      assert {"wsome wtrue\n", "", 0} == cli(["run", book, "idOptWBool", "wsome wtrue"])
      assert {"wsome tt\n", "", 0} == cli(["run", book, "idOptUnit", "wsome tt"])
      assert {"wsome :foo-bar\n", "", 0} == cli(["run", book, "idOptAtom", "wsome :foo-bar"])
      assert {"wsome \"hi\"\n", "", 0} == cli(["run", book, "idOptString", "wsome hi"])
      assert {"wsome \"(hi)\"\n", "", 0} == cli(["run", book, "idOptString", "wsome (hi)"])

      assert {"wsome (wsome \"hi\")\n", "", 0} ==
               cli(["run", book, "idOpt2String", "wsome (wsome hi)"])

      assert {"wsome b\"a b\"\n", "", 0} == cli(["run", book, "idOptBytes", ~s(wsome b"a b")])
      assert {"wsome b\")\"\n", "", 0} == cli(["run", book, "idOptBytes", ~s|wsome (b")")|])
      assert {"wsome true\n", "", 0} == cli(["run", book, "idOptBool", "wsome true"])
      assert {"wsome []\n", "", 0} == cli(["run", book, "idOptList", "wsome []"])
      assert {"wsome []\n", "", 0} == cli(["run", book, "idOptList", "wsome nil"])
      assert {"wsome -3/4\n", "", 0} == cli(["run", book, "idOptRq", "wsome -3/4"])
      assert {"wsome [1/2, 3/4]\n", "", 0} == cli(["run", book, "idOptIv", "wsome [1/2, 3/4]"])
      assert {"wsome 42\n", "", 0} == cli(["run", book, "idOptCount", "wsome 42"])
      assert {"wnone\n", "", 0} == cli(["run", book, "idOptCount", "wnone"])
      assert {"7\n", "", 0} == cli(["run", book, "depOpt", "wsome wtrue", "6"])
      assert {"2\n", "", 0} == cli(["run", book, "depOpt", "wsome wfalse", "tt"])
      assert {"3\n", "", 0} == cli(["run", book, "depOpt", "wnone", "wtrue"])
      assert {"4\n", "", 0} == cli(["run", book, "depOpt", "wnone", "wfalse"])
      assert {"wtrue\n", "", 0} == cli(["run", book, "isNonePair", "wnone"])
      assert {"0\n", "", 0} == cli(["run", book, "takeOptFn", "wnone"])

      # Malformed wsome forms, invalid/out-of-range inner literals, and non-Opt rejection
      for {args, needle} <- [
            {["idOptNat", "wsome"], "expected literal after wsome for Opt Nat"},
            {["idOptNat", "wsome   "], "expected literal after wsome for Opt Nat"},
            {["idOptNat", "wsome ()"], "expected literal after wsome for Opt Nat"},
            {["idOptNat", "wsome3"], "expected Opt Nat literal (wnone or wsome <literal>)"},
            {["idOptNat", "wnone 3"], "expected Opt Nat literal (wnone or wsome <literal>)"},
            {["idOptNat", "foo"], "expected Opt Nat literal (wnone or wsome <literal>)"},
            {["idOptNat", "(wsome 3)"], "expected Opt Nat literal (wnone or wsome <literal>)"},
            {["idOptNat", "wsome -1"], "expected Nat literal"},
            {["idOptNat", "wsome abc"], "expected Nat literal"},
            {["idOptNat", "wsome 1 2"], "expected Nat literal"},
            {["idOptNat", "wsome (3"], "expected Nat literal"},
            {["idOptNat", "wsome 3)"], "expected Nat literal"},
            {["idOptNat", "wsome (1) (2)"], "expected Nat literal"},
            {["idOptNat", "wsome wnone"], "expected Nat literal"},
            {["idOptNat", "wsome (wsome 3)"], "expected Nat literal"},
            {["idOpt2Nat", "wsome"], "expected literal after wsome for Opt (Opt Nat)"},
            {["idOpt2Nat", "wsome (wsome)"], "expected literal after wsome for Opt Nat"},
            {["idOpt2Nat", "wsome (wsome -1)"], "expected Nat literal"},
            {["idOpt2Nat", "wsome (wsome 3"],
             "expected Opt Nat literal (wnone or wsome <literal>)"},
            {["idOpt2Nat", "wsome (wsome 3))"],
             "expected Opt Nat literal (wnone or wsome <literal>)"},
            {["idOpt2Nat", "wsome 3"], "expected Opt Nat literal (wnone or wsome <literal>)"},
            {["idOptU8", "wsome 256"], "U8 literal out of range"},
            {["idOptU8", "wsome -1"], "expected U8 literal"},
            {["idOptU8", "wsome U32#1"], "expected U8 literal"},
            {["idOpt2U8", "wsome (wsome 256)"], "U8 literal out of range"},
            {["idOptI64", "wsome 9223372036854775808"], "I64 literal out of range"},
            {["idOptI64", "wsome I64#-9223372036854775809"], "I64 literal out of range"},
            {["idOptBool", "wsome maybe"], "expected Bool literal"},
            {["idOptRq", "wsome 1/0"], "denominator cannot be zero"},
            {["isNonePair", "wsome (1, 2)"], "unsupported literal argument"},
            {["takeOptFn", "wsome f"], "unsupported literal argument"},
            {["idNat", "wsome 3"], "expected Nat literal"},
            {["idU8", "wsome 3"], "expected U8 literal"},
            {["not", "wsome true"], "expected Bool literal"},
            {["idMaybeNat", "wsome 3"], "expected Maybe Nat literal"},
            {["takeFn", "wsome 3"], "unsupported literal argument"}
          ] do
        {out, err, code} = cli(["run", book | args])
        assert code == 1, "expected exit 1 for #{inspect(args)}, got #{code}"
        assert out == ""

        assert err =~ needle,
               "for #{inspect(args)}: expected #{inspect(needle)} in #{inspect(err)}"
      end
    end
  end

  describe "error handling" do
    test "refuses books that do not check with the checker's diagnostics" do
      {out, err, code} = cli(["run", "examples/bad_dup.muro", "Foo"])
      assert code == 1
      assert out == ""
      assert err =~ "duplicate name Foo"

      dir = tmp_dir()
      bad = write_book(dir, "bad.muro", "def x : run Nat := true\n")
      {out, err, code} = cli(["run", bad, "x"])
      assert code == 1
      assert out == ""
      assert err =~ "1:"

      missing = Path.join(dir, "missing.muro")
      {out, err, code} = cli(["run", missing, "x"])
      assert code == 1
      assert out == ""
      assert err != ""
    end

    test "refuses unknown definitions, non-run definitions, run internal, and erased args" do
      dir = tmp_dir()

      book =
        write_book(dir, "modes.muro", """
        import "std:bool.muro"
        import "std:list.muro"

        data Color : Type where
          red : Color
          blue : Color

        session ping := recv Nat end

        def S : spec Nat := 1
        def E : evidence {0 ≡ 0 : Nat} := refl
        def priv : run internal Nat := 1
        def pub : run Nat := priv
        def higher : run Π (f : Nat → Nat) → Nat := λ (f : Nat → Nat) → f 0
        def s : run Stream Nat := unfold 0 (λ (+ n : Nat) → (n, suc n))
        def sPair : run Nat × Stream Nat := (1, unfold 0 (λ (+ n : Nat) → (n, suc n)))
        def fnPair : run Nat × (Nat → Nat) := (1, λ (n : Nat) → n)
        def matchAtom : run Π (a : Atom) → Nat :=
          λ (a : Atom) →
            match a motive (λ _ → Nat)
              | :yes => 1
              | :no => 0
        """)

      for {def_name, needle} <- [
            {"nope", "unknown definition: nope"},
            {"S", "S is spec, not a run definition"},
            {"E", "E is evidence, not a run definition"},
            {"Color", "Color is a data type, not a run definition"},
            {"red", "red is a constructor, not a run definition"},
            {"ping", "ping is session, not a run definition"},
            {"priv", "priv is run internal"},
            {"plus", "plus is run internal"},
            {"sym", "sym is evidence, not a run definition"},
            {"length", "length takes an erased argument"},
            {"s", "s returns a stream"},
            {"sPair", "cannot print stream value"},
            {"fnPair", "cannot print function value"}
          ] do
        {out, err, code} = cli(["run", book, def_name])
        assert code == 1, "expected exit 1 for #{def_name}, got #{code} (#{out} / #{err})"
        assert out == ""
        assert err =~ needle, "for #{def_name}: expected #{inspect(needle)} in #{inspect(err)}"
      end

      assert {"1\n", "", 0} == cli(["run", book, "pub"])

      {out, err, code} = cli(["run", book, "higher", "x"])
      assert code == 1
      assert out == ""
      assert err =~ "unsupported literal argument"

      # Unhandled atom triggers a runtime exception and exits 1 with "evaluation failed".
      assert {"1\n", "", 0} == cli(["run", book, "matchAtom", ":yes"])
      assert {"", err, 1} = cli(["run", book, "matchAtom", ":other"])
      assert err =~ "evaluation failed:"
    end

    test "refuses wrong arity, non-literal arguments, out-of-range words, and bad flags" do
      dir = tmp_dir()

      book =
        write_book(dir, "args.muro", """
        import "std:bool.muro"

        data Sign : Type where
          posS : Sign
          negS : Sign

        data Rq : Type where
          rq : Π (s : Sign) → Π (n : Nat) → Π (d : Nat) → Rq

        data Iv : Type where
          pt : Π (r : Rq) → Iv
          iv : Π (lo : Rq) → Π (hi : Rq) → Iv

        def zero : run Nat := 0
        def f1 : run Π (n : Nat) → Nat := λ (n : Nat) → n
        def f2 : run Π (a : Nat) → Π (b : Nat) → Nat := λ (a : Nat) → λ (b : Nat) → plus a b
        def u8f : run Π (x : U8) → U8 := λ (x : U8) → x
        def i64f : run Π (x : I64) → I64 := λ (x : I64) → x
        def wbf : run Π (b : WBool) → WBool := λ (b : WBool) → b
        def uf : run Π (u : Unit) → Unit := λ (u : Unit) → u
        def af : run Π (a : Atom) → Atom := λ (a : Atom) → a
        def bf : run Π (b : Bytes) → Bytes := λ (b : Bytes) → b
        def rqf : run Π (r : Rq) → Rq := λ (r : Rq) → r
        def ivf : run Π (i : Iv) → Iv := λ (i : Iv) → i
        """)

      # Arity errors
      assert {_, err, 1} = cli(["run", book, "zero", "1"])
      assert err =~ "zero expects 0 arguments, got 1"

      assert {_, err, 1} = cli(["run", book, "f1"])
      assert err =~ "f1 expects 1 argument, got 0"

      assert {_, err, 1} = cli(["run", book, "f2", "1"])
      assert err =~ "f2 expects 2 arguments, got 1"

      assert {_, err, 1} = cli(["run", book, "f2", "1", "2", "3"])
      assert err =~ "f2 expects 2 arguments, got 3"

      # Non-literal / out-of-range arguments
      for {args, needle} <- [
            {["f1", "abc"], "expected Nat literal"},
            {["f1", "-1"], "expected Nat literal"},
            {["f1", "1.5"], "expected Nat literal"},
            {["f1", "suc 0"], "expected Nat literal"},
            {["u8f", "256"], "U8 literal out of range"},
            {["u8f", "-1"], "expected U8 literal"},
            {["u8f", "U32#1"], "expected U8 literal"},
            {["i64f", "9223372036854775808"], "I64 literal out of range"},
            {["i64f", "-9223372036854775809"], "I64 literal out of range"},
            {["i64f", "I64#9223372036854775808"], "I64 literal out of range"},
            {["i64f", "I64#18446744073709551615"], "I64 literal out of range"},
            {["i64f", "I64#-9223372036854775809"], "I64 literal out of range"},
            {["i64f", "nope"], "expected I64 literal"},
            {["wbf", "true"], "expected WBool literal"},
            {["uf", "0"], "expected Unit literal"},
            {["af", "ok"], "expected Atom literal"},
            {["bf", "hello"], "expected Bytes literal"},
            {["bf", ~S(b"\xGG")], "expected Bytes literal"},
            {["not", "maybe"], "expected Bool literal"},
            {["rqf", "1/0"], "denominator cannot be zero"},
            {["rqf", "abc"], "expected rational literal"},
            {["rqf", ".5"], "expected rational literal"},
            {["rqf", "5."], "expected rational literal"},
            {["ivf", "[1/0, 2]"], "denominator cannot be zero"},
            {["ivf", "[1, 2, 3]"], "expected interval literal"},
            {["ivf", "abc"], "expected interval literal"}
          ] do
        {out, err, code} = cli(["run", book | args])
        assert code == 1, "expected exit 1 for #{inspect(args)}, got #{code}"
        assert out == ""

        assert err =~ needle,
               "for #{inspect(args)}: expected #{inspect(needle)} in #{inspect(err)}"
      end

      # --decimal errors
      {out, err, code} = cli(["run", book, "zero", "--decimal", "2"])
      assert code == 1
      assert out == ""
      assert err =~ "--decimal applies only to rational or interval values"

      {out, err, code} = cli(["run", book, "zero", "--decimal", "-1"])
      assert code == 1
      assert out == ""
      assert err =~ "--decimal must be a non-negative integer"

      # --fuel errors
      {out, err, code} = cli(["run", book, "zero", "--fuel", "0"])
      assert code == 1
      assert out == ""
      assert err =~ "--fuel must be a positive integer"

      # Usage errors name `muro run` in executable and `mix muro.run` in Mix
      {out, err, code} = cli(["run"])
      assert code == 1
      assert out == ""
      assert err =~ "usage: muro run path.muro DEF"
      refute err =~ "mix muro"

      {out, err, code} = cli(["run", book])
      assert code == 1
      assert out == ""
      assert err =~ "usage: muro run path.muro DEF"

      assert_raise Mix.Error, ~r/usage: mix muro\.run path\.muro DEF/, fn ->
        Mix.Tasks.Muro.Run.run([book])
      end
    end

    test "refuses F32 operator runs cleanly" do
      dir = tmp_dir()

      book =
        write_book(dir, "f32op.muro", """
        def addf : run F32 := fadd (f32 1.0) (f32 2.0)
        """)

      {out, err, code} = cli(["run", book, "addf"])
      assert code == 1
      assert out == ""
      assert err =~ "c:machine in addf (fadd)"

      caller_book =
        write_book(dir, "f32caller.muro", """
        def addf : run F32 := fadd (f32 1.0) (f32 2.0)
        def usef : run F32 := addf
        """)

      {out, err, code} = cli(["run", caller_book, "usef"])
      assert code == 1
      assert out == ""
      assert err =~ "c:machine in usef (fadd)"
    end

    test "limits F32 refusal to the requested run and its transitive dependencies" do
      dir = tmp_dir()

      book =
        write_book(dir, "f32_scoped.muro", """
        import "std:bool.muro"

        data Tag : Type where
          ok : Tag
          err : Tag

        def checkTag : run Π (b : Bool) → Tag :=
          λ (b : Bool) →
            match b motive (λ _ → Tag)
              | true => ok
              | false => err

        session proto :=
          recv (b : Bool) (case (checkTag b)
            | ok => end
            | err => end)

        def addf : run F32 := fadd (f32 1.0) (f32 2.0)
        def useAddf : run F32 := addf
        def deepUse : run F32 := useAddf
        def directAndCaller : run F32 := fmul useAddf (f32 3.0)
        def intF32 : run internal F32 := fadd (f32 1.0) (f32 2.0)
        def intWrap : run internal F32 := intF32
        def pubViaInt : run F32 := intWrap
        def otherCaller : run F32 := addf
        def targetCaller : run F32 := addf
        def dropf : run Π (x : F32) → Nat := λ (x : F32) → 42
        def natViaF32 : run Nat := dropf addf
        def cmpf : run WBool := flt (f32 1.0) (f32 2.0)
        def natViaCmp : run Nat :=
          match cmpf motive (λ _ → Nat)
            | wtrue => 1
            | wfalse => 0
        def plain : run Nat := 5
        def plainPlus : run Π (n : Nat) → Nat := λ (n : Nat) → plus n plain
        """)

      # Unrelated F32 operator runs, callers, and session-referenced runs do not block plain runs.
      assert {"5\n", "", 0} == cli(["run", book, "plain"])
      assert {"12\n", "", 0} == cli(["run", book, "plainPlus", "7"])

      # Direct F32 operator run names itself, not an unrelated caller in the book.
      assert {"", err, 1} = cli(["run", book, "addf"])
      assert err == "c:machine in addf (fadd)\n"

      # Direct F32 operator that also calls an F32 caller names its own operator.
      assert {"", err, 1} = cli(["run", book, "directAndCaller"])
      assert err == "c:machine in directAndCaller (fmul)\n"

      # Direct and multi-hop transitive callers (including via run internal) are still refused.
      assert {"", err, 1} = cli(["run", book, "useAddf"])
      assert err == "c:machine in useAddf (fadd)\n"

      assert {"", err, 1} = cli(["run", book, "deepUse"])
      assert err == "c:machine in useAddf (fadd)\n"

      assert {"", err, 1} = cli(["run", book, "pubViaInt"])
      assert err == "c:machine in intWrap (fadd)\n"

      # An earlier unrelated caller does not hijack the refusal for another caller.
      assert {"", err, 1} = cli(["run", book, "targetCaller"])
      assert err == "c:machine in targetCaller (fadd)\n"

      # Non-F32-returning runs that reach an F32 operator are still refused.
      assert {"", err, 1} = cli(["run", book, "natViaF32"])
      assert err == "c:machine in natViaF32 (fadd)\n"

      assert {"", err, 1} = cli(["run", book, "natViaCmp"])
      assert err == "c:machine in natViaCmp (flt)\n"
    end

    test "allows non-F32 runs when an imported file contains F32 operators and callers" do
      dir = tmp_dir()

      write_book(dir, "f32_lib.muro", """
      def addf : run F32 := fadd (f32 1.0) (f32 2.0)
      def useAddf : run F32 := addf
      def helper : run Nat := 10
      """)

      entry =
        write_book(dir, "f32_main.muro", """
        import "f32_lib.muro"

        def plain : run Nat := plus helper 5
        """)

      assert {"15\n", "", 0} == cli(["run", entry, "plain"])

      assert {"", err, 1} = cli(["run", entry, "useAddf"])
      assert err == "c:machine in useAddf (fadd)\n"

      # Real GPU F32 kernel book: non-F32 imported run succeeds, F32 kernel run is refused.
      assert {"vcons 1 (fzero 1) (vcons 0 (fsuc 1 (fzero 0)) vnil)\n", "", 0} ==
               cli(["run", "examples/gpu_f32_kernels.muro", "fins", "2"])

      assert {"", err, 1} = cli(["run", "examples/gpu_f32_kernels.muro", "halves", "2"])
      assert err == "c:machine in halves (f32)\n"
    end

    test "out of fuel from checker is refused" do
      {out, err, code} = cli(["run", "examples/half_ok.muro", "half", "8", "--fuel", "1"])
      assert code == 1
      assert out == ""
      assert err =~ "out of fuel"
    end
  end

  describe "in-process module cleanup" do
    test "unloads parent and child session modules and does not grow loaded count across repeated evals" do
      assert {:ok, src} = Muro.emit_file("examples/meet.muro", MeetCleanupCheck)
      assert src =~ "defmodule Ping do"
      assert src =~ "defmodule GrantEnd do"

      # Warm up lazy-loaded Muro/Elixir modules on the first eval, and verify
      # no temporary eval modules remain even on the first call.
      assert {:ok, "0"} == Muro.Run.eval("examples/meet.muro", "kept")
      assert eval_modules() == []

      before = loaded_modules()
      assert {:ok, "0"} == Muro.Run.eval("examples/meet.muro", "kept")
      after_one = loaded_modules()

      assert eval_modules() == []
      assert MapSet.difference(after_one, before) == MapSet.new()
      assert MapSet.size(after_one) <= MapSet.size(before)

      for _ <- 1..5 do
        assert {:ok, "0"} == Muro.Run.eval("examples/meet.muro", "kept")
      end

      after_many = loaded_modules()
      assert eval_modules() == []
      assert MapSet.difference(after_many, before) == MapSet.new()
      assert MapSet.size(after_many) <= MapSet.size(before)
    end

    test "unloads choreography, choreography-family, and keyed-family child modules on success and error paths" do
      assert {:ok, rollout_src} = Muro.emit_file("examples/release-rollout.muro", RolloutCheck)
      assert rollout_src =~ "defmodule Plan do"
      assert rollout_src =~ "defmodule Rollout do"

      assert {:ok, "0"} == Muro.Run.eval("examples/release-rollout.muro", "kept")
      assert eval_modules() == []

      before_rollout = loaded_modules()

      for _ <- 1..3 do
        assert {:ok, "0"} == Muro.Run.eval("examples/release-rollout.muro", "kept")
      end

      after_rollout = loaded_modules()
      assert eval_modules() == []
      assert MapSet.difference(after_rollout, before_rollout) == MapSet.new()
      assert MapSet.size(after_rollout) <= MapSet.size(before_rollout)

      dir = tmp_dir()

      family_book =
        write_book(dir, "family_cleanup.muro", """
        data Step : Type where
          front : Step
          worker : Step

        data Report : Type where
          ok : Report

        session task-work := send Report end
        session server-wait := recv Report end

        conform task : task-work := put ok done
        conform server : server-wait := get (r : Report) done

        meet slot : server with task buffer 1

        family rollout : slot per key of Step
          front never held
          worker held until front resolved

        def okVal : run Nat := 42

        def matchAtom : run Π (a : Atom) → Nat :=
          λ (a : Atom) →
            match a motive (λ _ → Nat)
              | :yes => 1
              | :no => 0

        def fnPair : run Nat × (Nat → Nat) := (1, λ (n : Nat) → n)
        """)

      assert {:ok, fam_src} = Muro.emit_file(family_book, FamilyCleanupCheck)
      assert fam_src =~ "defmodule TaskWork do"
      assert fam_src =~ "defmodule Rollout do"

      # Warm up family checker and exception modules, verifying no eval modules
      # remain even on the first call of each path.
      assert {:ok, "42"} == Muro.Run.eval(family_book, "okVal")
      assert eval_modules() == []
      assert {:error, err_msg} = Muro.Run.eval(family_book, "matchAtom", [":other"])
      assert err_msg =~ "evaluation failed:"
      assert eval_modules() == []
      assert {:error, fn_msg} = Muro.Run.eval(family_book, "fnPair")
      assert fn_msg =~ "cannot print function value"
      assert eval_modules() == []

      before_fam = loaded_modules()

      for _ <- 1..3 do
        assert {:ok, "42"} == Muro.Run.eval(family_book, "okVal")
        assert {:error, err_msg} = Muro.Run.eval(family_book, "matchAtom", [":other"])
        assert err_msg =~ "evaluation failed:"
        assert {:error, fn_msg} = Muro.Run.eval(family_book, "fnPair")
        assert fn_msg =~ "cannot print function value"
      end

      after_fam = loaded_modules()
      assert eval_modules() == []
      assert MapSet.difference(after_fam, before_fam) == MapSet.new()
      assert MapSet.size(after_fam) <= MapSet.size(before_fam)
    end
  end

  # -- helpers ----------------------------------------------------------------

  defp loaded_modules do
    :code.all_loaded()
    |> Enum.map(&elem(&1, 0))
    |> MapSet.new()
  end

  defp eval_modules do
    for {mod, _} <- :code.all_loaded(),
        String.starts_with?(Atom.to_string(mod), "Elixir.Muro.Run.Eval.") do
      mod
    end
  end

  defp parse_decimal_scaled(str, places) do
    [int_s, frac_s] = String.split(str, ".")
    assert byte_size(frac_s) == places
    String.to_integer(int_s <> frac_s)
  end

  defp cli(argv) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            send(parent, {:code, Muro.CLI.main(argv)})
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    assert_received {:code, code}
    {stdout, stderr, code}
  end

  defp capture_mix(fun) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr =
          capture_io(:stderr, fn ->
            fun.()
          end)

        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    {Muro.Test.MixOutput.drop_project_headers(stdout), stderr}
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_run_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp write_book(dir, name, content) do
    path = Path.join(dir, name)
    File.write!(path, content)
    path
  end
end
