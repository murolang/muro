defmodule Muro.EmitVContractsTest do
  use ExUnit.Case, async: true

  # Bytes of `Muro.Emit.V.render/2` on the erased book, before contracts.
  # The generator version in the first line is replaced before hashing.
  @golden %{
    "examples/half_ok.muro" => "99d9a37675024e7c3e1190884c373ff19c456484e02492c0a6925f0f59c89d8a",
    "examples/word_kind.muro" =>
      "0490224911b98ca42ba5bf0055b903433dd5ba12ca96da129974297bde29445a",
    "examples/ping.muro" => "4760de073fe7a6baf47904e42cca950b84aad7d20a594ad150db3ea69972664b"
  }

  test "default render matches the pre-change bytes" do
    for {rel, hash} <- @golden do
      raw = load!(rel)
      plain = render_erased!(raw, rel)
      normalized = version_free(plain)
      assert sha(normalized) == hash, rel
      assert normalized =~ "muro VERSION. DO NOT EDIT."
      refute normalized =~ ~r/muro \d+\.\d+\.\d+\. DO NOT EDIT\./
      assert plain == render!(raw, rel, contracts: false)
      assert plain == render!(raw, rel, module: nil)
      assert plain == render!(raw, rel, contracts: true)
      refute plain =~ "requires and ensures"
    end
  end

  test "inc, words, sliceLen, shifts, and bitwise land between the signature and the brace" do
    {plain, src} =
      pair!(~s"""
      def inc : run Π (n : U32) → U32 := λ (n : U32) → addi n (toU32 1)
      def inc-ok : evidence Π (n : U32) → Π (h : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → {inc n ≡ addi n (toU32 1) : U32} :=
        λ (n : U32) → λ (h : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → refl
      def flag : run Π (n : U32) → U32 := λ (n : U32) → n
      def flag-no : evidence Π (n : U32) → Π (h : {lti n (toU32 1) ≡ wfalse : WBool}) → {flag n ≡ n : U32} :=
        λ (n : U32) → λ (h : {lti n (toU32 1) ≡ wfalse : WBool}) → refl
      def wide : run Π (n : I64) → I64 := λ (n : I64) → addi n (toI64 1)
      def wide-ok : evidence Π (n : I64) → Π (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → {wide n ≡ addi n (toI64 1) : I64} :=
        λ (n : I64) → λ (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → refl
      def b : run Π (n : U8) → U8 := λ (n : U8) → addi n (toU8 1)
      def b-ok : evidence Π (n : U8) → Π (h : {lti n (toU8 255) ≡ wtrue : WBool}) → {b n ≡ addi n (toU8 1) : U8} :=
        λ (n : U8) → λ (h : {lti n (toU8 255) ≡ wtrue : WBool}) → refl
      def w : run Π (n : U64) → U64 := λ (n : U64) → addi n (toU64 1)
      def w-ok : evidence Π (n : U64) → Π (h : {lti n (toU64 18446744073709551615) ≡ wtrue : WBool}) → {w n ≡ addi n (toU64 1) : U64} :=
        λ (n : U64) → λ (h : {lti n (toU64 18446744073709551615) ≡ wtrue : WBool}) → refl
      def sl : run Π (s : Slice) → U64 := λ (s : Slice) → sliceLen s
      def sl-ok : evidence Π (s : Slice) → {sl s ≡ sliceLen s : U64} :=
        λ (s : Slice) → refl
      def sh1 : run Π (n : U32) → U32 := λ (n : U32) → shli n 1
      def sh1-ok : evidence Π (n : U32) → {sh1 n ≡ shli n 1 : U32} :=
        λ (n : U32) → refl
      def mask : run Π (n : U32) → U32 := λ (n : U32) → andi n (toU32 7)
      def mask-ok : evidence Π (n : U32) → {mask n ≡ andi n (toU32 7) : U32} :=
        λ (n : U32) → refl
      def yes : run Π (n : U32) → WBool := λ (n : U32) → wtrue
      def yes-ok : evidence Π (n : U32) → {yes n ≡ wtrue : WBool} :=
        λ (n : U32) → refl
      def no : run Π (n : U32) → WBool := λ (n : U32) → wfalse
      def no-ok : evidence Π (n : U32) → {no n ≡ wfalse : WBool} :=
        λ (n : U32) → refl
      """)

    assert src =~
             "pub fn inc(n u32) u32\n\trequires n < u32(4294967295)\n\tensures result == n + 1\n{"

    assert src =~ "return u32(u64(n) + u64(u32(1)))"
    assert src =~ "pub fn flag(n u32) u32\n\trequires !(n < 1)\n\tensures result == n\n{"
    assert fun_chunk(src, "wide") == fun_chunk(plain, "wide")
    refute fun_chunk(src, "wide") =~ "requires"
    refute fun_chunk(src, "wide") =~ "ensures"
    assert src =~ "pub fn b(n u8) u8\n\trequires n < 255\n\tensures result == n + 1\n{"
    assert fun_chunk(src, "w") == fun_chunk(plain, "w")
    refute fun_chunk(src, "w") =~ "requires"
    assert src =~ "pub fn sl(s []u8) u64\n\tensures result == u64(s.len)\n{"
    assert fun_chunk(src, "sh1") == fun_chunk(plain, "sh1")
    refute fun_chunk(src, "sh1") =~ "ensures"
    assert src =~ "pub fn mask(n u32) u32\n\tensures result == n & 7\n{"
    assert src =~ "pub fn yes(_muro__u_0 u32) bool\n\tensures result\n{"
    assert src =~ "pub fn no(_muro__u_0 u32) bool\n\tensures !result\n{"

    assert src =~
             "This module uses requires and ensures. It needs a V that accepts them. Check it with v verify."

    refute plain =~ "\trequires"
    refute plain =~ "\tensures"
    refute plain =~ "requires and ensures"
  end

  test "equal hypothesis lists merge and a unique longer list wins" do
    {_plain, src} =
      pair!(~s"""
      def id : run Π (n : U32) → U32 := λ (n : U32) → n
      def one : evidence Π (n : U32) → Π (h : {lei n n ≡ wtrue : WBool}) → {id n ≡ n : U32} :=
        λ (n : U32) → λ (h : {lei n n ≡ wtrue : WBool}) → refl
      def two : evidence Π (n : U32) → Π (h : {lei n n ≡ wtrue : WBool}) → {id n ≡ n : U32} :=
        λ (n : U32) → λ (h : {lei n n ≡ wtrue : WBool}) → refl
      """)

    assert count(src, "\trequires ") == 1
    assert count(src, "\tensures ") == 1
    assert src =~ "requires n <= n\n\tensures result == n\n{"

    {_plain, longer} =
      pair!(~s"""
      def id : run Π (n : U32) → U32 := λ (n : U32) → n
      def short : evidence Π (n : U32) → Π (h : {lti n (toU32 10) ≡ wtrue : WBool}) → {id n ≡ n : U32} :=
        λ (n : U32) → λ (h : {lti n (toU32 10) ≡ wtrue : WBool}) → refl
      def long : evidence Π (n : U32) → Π (h1 : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → Π (h2 : {lei n n ≡ wtrue : WBool}) → {id n ≡ n : U32} :=
        λ (n : U32) → λ (h1 : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → λ (h2 : {lei n n ≡ wtrue : WBool}) → refl
      """)

    assert longer =~ "requires n < u32(4294967295)\n\trequires n <= n\n\tensures result == n\n{"
    refute longer =~ "n < 10"
  end

  test "incomparable hypothesis lists and a tied length attach nothing" do
    {plain, tie} =
      pair!(~s"""
      def id : run Π (n : U32) → U32 := λ (n : U32) → n
      def left : evidence Π (n : U32) → Π (h : {lti n (toU32 10) ≡ wtrue : WBool}) → {id n ≡ n : U32} :=
        λ (n : U32) → λ (h : {lti n (toU32 10) ≡ wtrue : WBool}) → refl
      def right : evidence Π (n : U32) → Π (h : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → {id n ≡ n : U32} :=
        λ (n : U32) → λ (h : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → refl
      """)

    assert tie == plain

    {plain, perm} =
      pair!(~s"""
      def id : run Π (n : U32) → U32 := λ (n : U32) → n
      def ab : evidence Π (n : U32) → Π (h1 : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → Π (h2 : {lei n n ≡ wtrue : WBool}) → {id n ≡ n : U32} :=
        λ (n : U32) → λ (h1 : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → λ (h2 : {lei n n ≡ wtrue : WBool}) → refl
      def ba : evidence Π (n : U32) → Π (h1 : {lei n n ≡ wtrue : WBool}) → Π (h2 : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → {id n ≡ n : U32} :=
        λ (n : U32) → λ (h1 : {lei n n ≡ wtrue : WBool}) → λ (h2 : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → refl
      """)

    assert perm == plain
  end

  test "axiom, spec, other runs, Nat, divi, and a non-literal shift are omitted" do
    assert unchanged?(~s"""
           def inc : run Π (n : U32) → U32 := λ (n : U32) → addi n (toU32 1)
           axiom trust : evidence Π (n : U32) → {inc n ≡ addi n (toU32 1) : U32}
           def via : evidence Π (n : U32) → {inc n ≡ addi n (toU32 1) : U32} :=
             λ (n : U32) → trust n
           """)

    assert unchanged?(~s"""
           def IsEven : spec Π (n : Nat) → Type :=
             λ (n : Nat) →
               match n motive (λ _ → Type)
                 | 0 => Unit
                 | suc _ => Empty
           def idn : run Π (n : Nat) → Nat := λ (n : Nat) → n
           def idn-even : evidence Π (n : Nat) → Π (h : IsEven n) → {idn n ≡ n : Nat} :=
             λ (n : Nat) → λ (h : IsEven n) → refl
           """)

    assert unchanged?(~s"""
           def id : run Π (n : U32) → U32 := λ (n : U32) → n
           def call : run Π (n : U32) → U32 := λ (n : U32) → id n
           def call-ok : evidence Π (n : U32) → {call n ≡ id n : U32} :=
             λ (n : U32) → refl
           """)

    assert unchanged?(~s"""
           def bump : run Π (n : Nat) → Nat := λ (n : Nat) → suc n
           def bump-ok : evidence Π (n : Nat) → {bump n ≡ suc n : Nat} :=
             λ (n : Nat) → refl
           """)

    assert unchanged?(~s"""
           def q : run Π (a : I64) → Π (b : I64) → Opt I64 :=
             λ (a : I64) → λ (b : I64) → divi a b
           def q-ok : evidence Π (a : I64) → Π (b : I64) → {q a b ≡ divi a b : Opt I64} :=
             λ (a : I64) → λ (b : I64) → refl
           """)

    assert unchanged?(~s"""
           def sh : run Π (n : U32) → Π (k : Nat) → U32 :=
             λ (n : U32) → λ (k : Nat) → shli n k
           def sh-ok : evidence Π (n : U32) → Π (k : Nat) → {sh n k ≡ shli n k : U32} :=
             λ (n : U32) → λ (k : Nat) → refl
           """)

    assert unchanged?(~s"""
           def id : run Π (n : U32) → U32 := λ (n : U32) → n
           def bad : evidence Π (n : U32) → {id n ≡ id n : U32} :=
             λ (n : U32) → refl
           """)
  end

  test "helper bodies, lossy casts, and an unbounded wrap get no contract" do
    assert unchanged?(~s"""
           def wide : run Π (n : I64) → I64 := λ (n : I64) → addi n (toI64 1)
           def wide-ok : evidence Π (n : I64) → Π (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → {wide n ≡ addi n (toI64 1) : I64} :=
             λ (n : I64) → λ (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → refl
           def w : run Π (n : U64) → U64 := λ (n : U64) → addi n (toU64 1)
           def w-ok : evidence Π (n : U64) → Π (h : {lti n (toU64 18446744073709551615) ≡ wtrue : WBool}) → {w n ≡ addi n (toU64 1) : U64} :=
             λ (n : U64) → λ (h : {lti n (toU64 18446744073709551615) ≡ wtrue : WBool}) → refl
           def wide2 : run Π (n : I64) → I64 := λ (n : I64) → subi n (toI64 1)
           def wide2-ok : evidence Π (n : I64) → Π (h : {lti (toI64 9223372036854775808) n ≡ wtrue : WBool}) → {wide2 n ≡ subi n (toI64 1) : I64} :=
             λ (n : I64) → λ (h : {lti (toI64 9223372036854775808) n ≡ wtrue : WBool}) → refl
           def dec : run Π (n : U32) → U32 := λ (n : U32) → subi n (toU32 1)
           def dec-ok : evidence Π (n : U32) → Π (h : {lei (toU32 1) n ≡ wtrue : WBool}) → {dec n ≡ subi n (toU32 1) : U32} :=
             λ (n : U32) → λ (h : {lei (toU32 1) n ≡ wtrue : WBool}) → refl
           def sh1 : run Π (n : U32) → U32 := λ (n : U32) → shli n 1
           def sh1-ok : evidence Π (n : U32) → {sh1 n ≡ shli n 1 : U32} :=
             λ (n : U32) → refl
           def sh8 : run Π (n : U8) → U8 := λ (n : U8) → shli n 1
           def sh8-ok : evidence Π (n : U8) → {sh8 n ≡ shli n 1 : U8} :=
             λ (n : U8) → refl
           def shr8 : run Π (n : I64) → I64 := λ (n : I64) → shri n 1
           def shr8-ok : evidence Π (n : I64) → {shr8 n ≡ shri n 1 : I64} :=
             λ (n : I64) → refl
           def shl64 : run Π (n : U64) → U64 := λ (n : U64) → shli n 1
           def shl64-ok : evidence Π (n : U64) → {shl64 n ≡ shli n 1 : U64} :=
             λ (n : U64) → refl
           def shr64 : run Π (n : U64) → U64 := λ (n : U64) → shri n 1
           def shr64-ok : evidence Π (n : U64) → {shr64 n ≡ shri n 1 : U64} :=
             λ (n : U64) → refl
           def open : run Π (n : U32) → U32 := λ (n : U32) → addi n (toU32 1)
           def open-ok : evidence Π (n : U32) → {open n ≡ addi n (toU32 1) : U32} :=
             λ (n : U32) → refl
           """)

    {plain, src} =
      pair!(~s"""
      def dbl : run Π (n : U32) → U32 := λ (n : U32) → muli n (toU32 2)
      def dbl-ok : evidence Π (n : U32) → Π (h : {lei n (toU32 2147483647) ≡ wtrue : WBool}) → {dbl n ≡ muli n (toU32 2) : U32} :=
        λ (n : U32) → λ (h : {lei n (toU32 2147483647) ≡ wtrue : WBool}) → refl
      def mask : run Π (n : U32) → U32 := λ (n : U32) → andi n (toU32 7)
      def mask-ok : evidence Π (n : U32) → {mask n ≡ andi n (toU32 7) : U32} :=
        λ (n : U32) → refl
      def id : run Π (n : U32) → U32 := λ (n : U32) → n
      def id-ok : evidence Π (n : U32) → {id n ≡ n : U32} :=
        λ (n : U32) → refl
      def idn : run Π (n : Nat) → Nat := λ (n : Nat) → n
      def idn-ok : evidence Π (n : Nat) → {idn n ≡ n : Nat} :=
        λ (n : Nat) → refl
      def idi : run Π (n : I64) → I64 := λ (n : I64) → n
      def idi-ok : evidence Π (n : I64) → Π (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → {idi n ≡ n : I64} :=
        λ (n : I64) → λ (h : {lti n (toI64 9223372036854775807) ≡ wtrue : WBool}) → refl
      """)

    assert src =~
             "pub fn dbl(n u32) u32\n\trequires n <= 2147483647\n\tensures result == n * 2\n{"

    assert src =~ "return u32(u64(n) * u64(u32(2)))"
    assert src =~ "pub fn mask(n u32) u32\n\tensures result == n & 7\n{"
    assert src =~ "pub fn id(n u32) u32\n\tensures result == n\n{"
    assert src =~ "pub fn idn(n u64) u64\n\tensures result == n\n{"

    assert src =~
             "pub fn idi(n i64) i64\n\trequires n < i64(9223372036854775807)\n\tensures result == n\n{"

    refute plain =~ "\trequires"
  end

  test "an I64 literal at or below -2^63 is a signed i64, never i64(u64(N))" do
    {plain, src} =
      pair!(~s"""
      def lo : run Π (n : I64) → I64 := λ (n : I64) → n
      def lo-ok : evidence Π (n : I64) → Π (h : {lei (toI64 9223372036854775808) n ≡ wtrue : WBool}) → {lo n ≡ n : I64} :=
        λ (n : I64) → λ (h : {lei (toI64 9223372036854775808) n ≡ wtrue : WBool}) → refl
      def hi : run Π (n : I64) → I64 := λ (n : I64) → n
      def hi-ok : evidence Π (n : I64) → Π (h : {lei n (toI64 9223372036854775809) ≡ wtrue : WBool}) → {hi n ≡ n : I64} :=
        λ (n : I64) → λ (h : {lei n (toI64 9223372036854775809) ≡ wtrue : WBool}) → refl
      def above : run Π (n : I64) → I64 := λ (n : I64) → n
      def above-ok : evidence Π (n : I64) → Π (h : {lti (toI64 9223372036854775809) n ≡ wtrue : WBool}) → {above n ≡ n : I64} :=
        λ (n : I64) → λ (h : {lti (toI64 9223372036854775809) n ≡ wtrue : WBool}) → refl
      def neg : run Π (n : I64) → I64 := λ (n : I64) → n
      def neg-ok : evidence Π (n : I64) → Π (h : {lti n (toI64 9223372036854775808) ≡ wfalse : WBool}) → {neg n ≡ n : I64} :=
        λ (n : I64) → λ (h : {lti n (toI64 9223372036854775808) ≡ wfalse : WBool}) → refl
      def past : run Π (n : I64) → I64 := λ (n : I64) → n
      def past-ok : evidence Π (n : I64) → Π (h : {lei n (toI64 18446744073709551615) ≡ wtrue : WBool}) → {past n ≡ n : I64} :=
        λ (n : I64) → λ (h : {lei n (toI64 18446744073709551615) ≡ wtrue : WBool}) → refl
      """)

    assert src =~
             "pub fn lo(n i64) i64\n\trequires i64(-9223372036854775808) <= n\n\tensures result == n\n{"

    assert src =~
             "pub fn hi(n i64) i64\n\trequires n <= i64(-9223372036854775807)\n\tensures result == n\n{"

    assert src =~
             "pub fn above(n i64) i64\n\trequires i64(-9223372036854775807) < n\n\tensures result == n\n{"

    assert src =~
             "pub fn neg(n i64) i64\n\trequires !(n < i64(-9223372036854775808))\n\tensures result == n\n{"

    assert src =~ "pub fn past(n i64) i64\n\trequires n <= -1\n\tensures result == n\n{"
    refute clauses(src) =~ "i64(u64("
    refute plain =~ "\trequires"

    assert unchanged?(~s"""
           def big : run Π (n : I64) → I64 := λ (n : I64) → toI64 9223372036854775808
           def big-ok : evidence Π (n : I64) → {big n ≡ toI64 9223372036854775808 : I64} :=
             λ (n : I64) → refl
           def big2 : run Π (n : I64) → I64 := λ (n : I64) → toI64 9223372036854775809
           def big2-ok : evidence Π (n : I64) → {big2 n ≡ toI64 9223372036854775809 : I64} :=
             λ (n : I64) → refl
           """)
  end

  test "a byte-building run and a parameter named requires get no contract" do
    {plain, src} =
      pair!(~s"""
      def cat : run Π (a : Bytes) → Π (b : Bytes) → Bytes :=
        λ (a : Bytes) → λ (b : Bytes) → bytesCat a b
      """)

    assert src == plain
    assert src =~ "mut muro__out []u8"
    refute src =~ "\trequires"
    refute src =~ "\tensures"

    {plain, named} =
      pair!(~s"""
      def keep : run Π (requires : U32) → U32 := λ (requires : U32) → requires
      def keep-ok : evidence Π (requires : U32) → {keep requires ≡ requires : U32} :=
        λ (requires : U32) → refl
      """)

    assert named == plain
    assert named =~ "fn keep(requires u32)"
    refute named =~ "\trequires"
    refute named =~ "\tensures"
  end

  test "unsatisfiable requires are omitted" do
    {plain, src} =
      pair!(~s"""
      def pluseq : run Π (n : U32) → U32 := λ (n : U32) → n
      def pluseq-ok : evidence Π (n : U32) → Π (h1 : {lti n (toU32 10) ≡ wtrue : WBool}) → Π (h2 : {eqi (addi n (toU32 1)) n ≡ wtrue : WBool}) → {pluseq n ≡ n : U32} :=
        λ (n : U32) → λ (h1 : {lti n (toU32 10) ≡ wtrue : WBool}) → λ (h2 : {eqi (addi n (toU32 1)) n ≡ wtrue : WBool}) → refl
      def sumlt : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → n
      def sumlt-ok : evidence Π (n : U32) → Π (m : U32) → Π (h1 : {lti n (toU32 10) ≡ wtrue : WBool}) → Π (h2 : {lti m (toU32 10) ≡ wtrue : WBool}) → Π (h3 : {lti (addi n m) (toU32 0) ≡ wtrue : WBool}) → {sumlt n m ≡ n : U32} :=
        λ (n : U32) → λ (m : U32) → λ (h1 : {lti n (toU32 10) ≡ wtrue : WBool}) → λ (h2 : {lti m (toU32 10) ≡ wtrue : WBool}) → λ (h3 : {lti (addi n m) (toU32 0) ≡ wtrue : WBool}) → refl
      def cross : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → n
      def cross-ok : evidence Π (n : U32) → Π (m : U32) → Π (h1 : {lti n m ≡ wtrue : WBool}) → Π (h2 : {lei m n ≡ wtrue : WBool}) → {cross n m ≡ n : U32} :=
        λ (n : U32) → λ (m : U32) → λ (h1 : {lti n m ≡ wtrue : WBool}) → λ (h2 : {lei m n ≡ wtrue : WBool}) → refl
      def ltself : run Π (n : U32) → U32 := λ (n : U32) → n
      def ltself-ok : evidence Π (n : U32) → Π (h : {lti n n ≡ wtrue : WBool}) → {ltself n ≡ n : U32} :=
        λ (n : U32) → λ (h : {lti n n ≡ wtrue : WBool}) → refl
      def neself : run Π (n : U32) → U32 := λ (n : U32) → n
      def neself-ok : evidence Π (n : U32) → Π (h : {eqi n n ≡ wfalse : WBool}) → {neself n ≡ n : U32} :=
        λ (n : U32) → λ (h : {eqi n n ≡ wfalse : WBool}) → refl
      def leself : run Π (n : U32) → U32 := λ (n : U32) → n
      def leself-ok : evidence Π (n : U32) → Π (h : {lei n n ≡ wfalse : WBool}) → {leself n ≡ n : U32} :=
        λ (n : U32) → λ (h : {lei n n ≡ wfalse : WBool}) → refl
      def lenlt : run Π (s : Slice) → U64 := λ (s : Slice) → sliceLen s
      def lenlt-ok : evidence Π (s : Slice) → Π (h : {lti (sliceLen s) (toU64 0) ≡ wtrue : WBool}) → {lenlt s ≡ sliceLen s : U64} :=
        λ (s : Slice) → λ (h : {lti (sliceLen s) (toU64 0) ≡ wtrue : WBool}) → refl
      def biteq : run Π (n : U32) → U32 := λ (n : U32) → n
      def biteq-ok : evidence Π (n : U32) → Π (h : {eqi (andi n (toU32 1)) (toU32 2) ≡ wtrue : WBool}) → {biteq n ≡ n : U32} :=
        λ (n : U32) → λ (h : {eqi (andi n (toU32 1)) (toU32 2) ≡ wtrue : WBool}) → refl
      """)

    assert src == plain

    for name <- ~w(pluseq sumlt cross ltself neself leself lenlt biteq) do
      chunk = fun_chunk(src, name)
      refute String.contains?(chunk, "\trequires"), name
      refute String.contains?(chunk, "\tensures"), name
    end
  end

  test "a bitwise not of a u8 is omitted, and a u32 not stays" do
    {plain, src} =
      pair!(~s"""
      def eq254 : run Π (n : U8) → U8 := λ (n : U8) → n
      def eq254-ok : evidence Π (n : U8) → Π (h : {eqi (noti n) (toU8 254) ≡ wtrue : WBool}) → {eq254 n ≡ n : U8} :=
        λ (n : U8) → λ (h : {eqi (noti n) (toU8 254) ≡ wtrue : WBool}) → refl
      def notle : run Π (n : U8) → U8 := λ (n : U8) → n
      def notle-ok : evidence Π (n : U8) → Π (h : {lei (noti n) (toU8 249) ≡ wfalse : WBool}) → {notle n ≡ n : U8} :=
        λ (n : U8) → λ (h : {lei (noti n) (toU8 249) ≡ wfalse : WBool}) → refl
      def lt249 : run Π (n : U8) → U8 := λ (n : U8) → n
      def lt249-ok : evidence Π (n : U8) → Π (h : {lti (toU8 249) (noti n) ≡ wtrue : WBool}) → {lt249 n ≡ n : U8} :=
        λ (n : U8) → λ (h : {lti (toU8 249) (noti n) ≡ wtrue : WBool}) → refl
      def le250 : run Π (n : U8) → U8 := λ (n : U8) → n
      def le250-ok : evidence Π (n : U8) → Π (h : {lei (toU8 250) (noti n) ≡ wtrue : WBool}) → {le250 n ≡ n : U8} :=
        λ (n : U8) → λ (h : {lei (toU8 250) (noti n) ≡ wtrue : WBool}) → refl
      def gone : run Π (n : U8) → U8 := λ (n : U8) → noti n
      def gone-ok : evidence Π (n : U8) → {gone n ≡ noti n : U8} :=
        λ (n : U8) → refl
      def under : run Π (n : U8) → U8 := λ (n : U8) → n
      def under-ok : evidence Π (n : U8) → Π (h : {lti n (toU8 10) ≡ wtrue : WBool}) → {under n ≡ n : U8} :=
        λ (n : U8) → λ (h : {lti n (toU8 10) ≡ wtrue : WBool}) → refl
      def keep : run Π (n : U32) → U32 := λ (n : U32) → noti n
      def keep-ok : evidence Π (n : U32) → {keep n ≡ noti n : U32} :=
        λ (n : U32) → refl
      def keepreq : run Π (n : U32) → U32 := λ (n : U32) → n
      def keepreq-ok : evidence Π (n : U32) → Π (h : {eqi (noti n) (toU32 4294967294) ≡ wtrue : WBool}) → {keepreq n ≡ n : U32} :=
        λ (n : U32) → λ (h : {eqi (noti n) (toU32 4294967294) ≡ wtrue : WBool}) → refl
      """)

    for name <- ~w(eq254 notle lt249 le250 gone) do
      assert fun_chunk(src, name) == fun_chunk(plain, name)
      refute fun_chunk(src, name) =~ "\trequires"
      refute fun_chunk(src, name) =~ "\tensures"
    end

    assert src =~ "pub fn under(n u8) u8\n\trequires n < 10\n\tensures result == n\n{"
    assert src =~ "pub fn keep(n u32) u32\n\tensures result == ~n\n{"

    assert src =~
             "pub fn keepreq(n u32) u32\n\trequires ~n == u32(4294967294)\n\tensures result == n\n{"

    for line <- [
          "requires ~n == u8(254)",
          "requires !(~n <= u8(249))",
          "requires u8(249) < ~n",
          "requires u8(250) <= ~n"
        ] do
      refute Muro.Emit.V.Contracts.provable?(
               "\treturn n",
               [line, "ensures result == n"],
               [{"n", :u8}],
               :u8
             ),
             line
    end

    refute Muro.Emit.V.Contracts.provable?(
             "\treturn n",
             ["requires ~n == u16(65534)"],
             [{"n", :u16}],
             :u16
           )

    assert Muro.Emit.V.Contracts.provable?(
             "\treturn n",
             ["requires n < 10", "ensures result == n"],
             [{"n", :u8}],
             :u8
           )

    assert Muro.Emit.V.Contracts.provable?(
             "\treturn (~n)",
             ["ensures result == ~n"],
             [{"n", :u32}],
             :u32
           )
  end

  test "a witnessed comparison, mask, and slice length keep the contract" do
    {_plain, src} =
      pair!(~s"""
      def under : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → andi n m
      def under-ok : evidence Π (n : U32) → Π (m : U32) → Π (h : {lti n m ≡ wtrue : WBool}) → {under n m ≡ andi n m : U32} :=
        λ (n : U32) → λ (m : U32) → λ (h : {lti n m ≡ wtrue : WBool}) → refl
      def band : run Π (n : U32) → U32 := λ (n : U32) → n
      def band-ok : evidence Π (n : U32) → Π (h : {eqi (andi n (toU32 1)) (toU32 1) ≡ wtrue : WBool}) → {band n ≡ n : U32} :=
        λ (n : U32) → λ (h : {eqi (andi n (toU32 1)) (toU32 1) ≡ wtrue : WBool}) → refl
      def short : run Π (s : Slice) → U64 := λ (s : Slice) → sliceLen s
      def short-ok : evidence Π (s : Slice) → Π (h : {lti (sliceLen s) (toU64 10) ≡ wtrue : WBool}) → {short s ≡ sliceLen s : U64} :=
        λ (s : Slice) → λ (h : {lti (sliceLen s) (toU64 10) ≡ wtrue : WBool}) → refl
      """)

    assert src =~
             "pub fn under(n u32, m u32) u32\n\trequires n < m\n\tensures result == n & m\n{"

    assert src =~ "pub fn band(n u32) u32\n\trequires n & 1 == u32(1)\n\tensures result == n\n{"

    assert src =~
             "pub fn short(s []u8) u64\n\trequires u64(s.len) < u64(10)\n\tensures result == u64(s.len)\n{"
  end

  test "the example emits with and without the flag" do
    raw = load!("examples/v_contracts.muro")
    plain = render_erased!(raw, "examples/v_contracts.muro")
    src = render!(raw, "examples/v_contracts.muro", contracts: true)
    assert plain != src
    refute plain =~ "\trequires"

    assert src =~
             "pub fn inc(n u32) u32\n\trequires n < u32(4294967295)\n\tensures result == n + 1\n{"

    assert src =~ "pub fn bump(n u8) u8\n\trequires n < 255\n\tensures result == n + 1\n{"
    assert src =~ "pub fn sl(s []u8) u64\n\tensures result == u64(s.len)\n{"
    assert src =~ "pub fn id(n u32) u32 {"
    refute src =~ "fn id(n u32) u32\n\trequires"
  end

  test "emit_v writes the file and the CLI accepts only the V backend" do
    {_raw, path} =
      write!(~s"""
      def inc : run Π (n : U32) → U32 := λ (n : U32) → addi n (toU32 1)
      def inc-ok : evidence Π (n : U32) → Π (h : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → {inc n ≡ addi n (toU32 1) : U32} :=
        λ (n : U32) → λ (h : {lti n (toU32 4294967295) ≡ wtrue : WBool}) → refl
      """)

    assert {:ok, [file]} = Muro.emit_v(path, contracts: true)
    body = File.read!(file)
    assert body =~ "requires n < u32(4294967295)\n"
    assert body =~ "ensures result == n + 1\n"
    assert Path.basename(file) == "t.v"

    assert {:ok, out, ""} = Muro.CLI.Emit.run([path, "--backend", "v", "--contracts"])
    assert String.trim(out) == file

    File.rm!(file)
    assert {:ok, [again]} = Muro.emit_v(path)
    plain = File.read!(again)
    refute plain =~ "\trequires"
    refute plain =~ "requires and ensures"

    assert {:raise, _, msg} = Muro.CLI.Emit.run([path, "--backend", "go", "--contracts"])
    assert msg == "--contracts is only valid with --backend v or --backend rattle"

    help = Muro.CLI.Emit.help()
    assert help =~ "--contracts"
    assert help =~ "v verify"
    assert help =~ "[--contracts]"
    assert Mix.Task.moduledoc(Mix.Tasks.Muro.Emit) =~ "--contracts"
  end

  # Shift clauses share V's product level with `* / % &`. The body calls
  # a helper, so the contract is not attached. `lines/4` still prints it.
  @shifts """
  def shsum : run Π (n : U32) → U32 := λ (n : U32) → shli (addi n (toU32 1)) 1
  def shsum-ok : evidence Π (n : U32) → {shsum n ≡ shli (addi n (toU32 1)) 1 : U32} :=
    λ (n : U32) → refl
  def shsub : run Π (n : U32) → U32 := λ (n : U32) → shri (subi n (toU32 1)) 1
  def shsub-ok : evidence Π (n : U32) → {shsub n ≡ shri (subi n (toU32 1)) 1 : U32} :=
    λ (n : U32) → refl
  def shmul : run Π (n : U32) → U32 := λ (n : U32) → shli (muli n (toU32 2)) 1
  def shmul-ok : evidence Π (n : U32) → {shmul n ≡ shli (muli n (toU32 2)) 1 : U32} :=
    λ (n : U32) → refl
  def shaddl : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → addi (shli n 1) m
  def shaddl-ok : evidence Π (n : U32) → Π (m : U32) → {shaddl n m ≡ addi (shli n 1) m : U32} :=
    λ (n : U32) → λ (m : U32) → refl
  def shaddr : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → addi n (shli m 1)
  def shaddr-ok : evidence Π (n : U32) → Π (m : U32) → {shaddr n m ≡ addi n (shli m 1) : U32} :=
    λ (n : U32) → λ (m : U32) → refl
  def shandl : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → andi (shli n 1) m
  def shandl-ok : evidence Π (n : U32) → Π (m : U32) → {shandl n m ≡ andi (shli n 1) m : U32} :=
    λ (n : U32) → λ (m : U32) → refl
  def shandr : run Π (n : U32) → Π (m : U32) → U32 := λ (n : U32) → λ (m : U32) → andi n (shli m 1)
  def shandr-ok : evidence Π (n : U32) → Π (m : U32) → {shandr n m ≡ andi n (shli m 1) : U32} :=
    λ (n : U32) → λ (m : U32) → refl
  """

  # V's product level is `* / % << >> &` and its sum level is `+ - | ^`,
  # both left-associative. A mix of bitwise and arithmetic, or two
  # different operators at one level, is parenthesized. The same operator
  # stays bare on the left.
  test "mixed arithmetic and bitwise contracts keep V's reading" do
    {_plain, src} = pair!(File.read!("test/fixtures/v_operator_prec.muro"))

    assert fun_chunk(src, "addandl") =~
             "\trequires n < u32(4294967295)\n\tensures result == (n + 1) & u32(7)\n{"

    assert fun_chunk(src, "addorr") =~
             "\trequires m < u32(4294967295)\n\tensures result == n | (m + 1)\n{"

    assert fun_chunk(src, "mulandr") =~
             "\trequires b <= 2147483647\n\tensures result == a & (b * 2)\n{"

    assert fun_chunk(src, "addxorr") =~
             "\trequires m < u32(4294967295)\n\tensures result == n ^ (m + 1)\n{"

    assert fun_chunk(src, "mulxorl") =~
             "\trequires n <= 2147483647\n\tensures result == (n * 2) ^ m\n{"

    assert fun_chunk(src, "addorl") =~
             "\trequires n < u32(4294967295)\n\tensures result == (n + 1) | m\n{"

    assert fun_chunk(src, "mulandl") =~
             "\trequires n <= 2147483647\n\tensures result == (n * 2) & m\n{"

    assert fun_chunk(src, "orxorl") =~ "\tensures result == (a | b) ^ c\n{"
    assert fun_chunk(src, "xororr") =~ "\tensures result == a | (b ^ c)\n{"
    assert fun_chunk(src, "andandl") =~ "\tensures result == a & b & c\n{"
    assert fun_chunk(src, "andandr") =~ "\tensures result == a & (b & c)\n{"

    assert fun_chunk(src, "reqsuband") =~
             "\trequires u32(1) <= n\n\trequires (n - 1) & u32(7) == u32(0)\n\tensures result == n & 7\n{"

    assert fun_chunk(src, "reqsubor") =~
             "\trequires u32(1) <= m\n\trequires n | (m - 1) == u32(0)\n\tensures result == n | m\n{"

    assert fun_chunk(src, "reqsubxorl") =~
             "\trequires u32(1) <= n\n\trequires (n - 1) ^ m == u32(0)\n\tensures result == n ^ m\n{"

    assert fun_chunk(src, "reqsubxorr") =~
             "\trequires u32(1) <= m\n\trequires n ^ (m - 1) == u32(0)\n\tensures result == n ^ m\n{"

    assert fun_chunk(src, "reqmuland") =~
             "\trequires n <= 2147483647\n\trequires (n * 2) & m == u32(0)\n\tensures result == n & m\n{"

    assert fun_chunk(src, "reqmulor") =~
             "\trequires m <= 2147483647\n\trequires n | (m * 2) == u32(0)\n\tensures result == n | m\n{"

    assert fun_chunk(src, "reqaddxor") =~
             "\trequires n < u32(4294967295)\n\trequires (n + 1) ^ m == u32(0)\n\tensures result == n ^ m\n{"

    assert fun_chunk(src, "reqaddand") =~
             "\trequires m < u32(4294967295)\n\trequires n & (m + 1) == u32(0)\n\tensures result == n & m\n{"

    refute src =~ "result == n + 1 &"
    refute src =~ "result == n | m +"
    refute src =~ "result == a & b *"
    refute src =~ "result == n | m ^"
    refute src =~ "result == a | b ^"
  end

  test "a shift clause uses the product level" do
    {raw, _path} = write!(@shifts)
    specs = Muro.Emit.V.Contracts.collect(raw)

    assert clause(specs, "shsum", [{"n", :u32}], :u32) == ["ensures result == (n + 1) << 1"]
    assert clause(specs, "shsub", [{"n", :u32}], :u32) == ["ensures result == (n - 1) >> 1"]
    assert clause(specs, "shmul", [{"n", :u32}], :u32) == ["ensures result == (n * 2) << 1"]

    assert clause(specs, "shaddl", [{"n", :u32}, {"m", :u32}], :u32) == [
             "ensures result == (n << 1) + m"
           ]

    assert clause(specs, "shaddr", [{"n", :u32}, {"m", :u32}], :u32) == [
             "ensures result == n + (m << 1)"
           ]

    assert clause(specs, "shandl", [{"n", :u32}, {"m", :u32}], :u32) == [
             "ensures result == (n << 1) & m"
           ]

    assert clause(specs, "shandr", [{"n", :u32}, {"m", :u32}], :u32) == [
             "ensures result == n & (m << 1)"
           ]
  end

  test "the contract parser uses V's sum level" do
    # `(1 | 2) ^ 3` is 0. A split that binds `^` tighter parses `1 | (2 ^ 3)`, which is 1.
    assert provable?("requires u32(1) | u32(2) ^ u32(3) == u32(0)")

    # `(1 ^ 2) | 3` is 3. The same split parses `1 ^ (2 | 3)`, which is 2.
    assert provable?("requires u32(1) ^ u32(2) | u32(3) == u32(3)")
  end

  defp provable?(req) do
    Muro.Emit.V.Contracts.provable?("return n", [req, "ensures result == n"], [{"n", :u32}], :u32)
  end

  defp clause(specs, name, params, ret) do
    env = Map.new(params, fn {n, lay} -> {n, {n, lay}} end)
    Muro.Emit.V.Contracts.lines(Map.fetch!(specs, name), env, params, ret)
  end

  defp unchanged?(text) do
    {plain, src} = pair!(text)

    src == plain and not String.contains?(src, "\trequires") and
      not String.contains?(src, "\tensures")
  end

  defp pair!(text) do
    {raw, path} = write!(text)
    {render_erased!(raw, path), render!(raw, path, contracts: true)}
  end

  defp render_erased!(raw, path) do
    book = raw |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    render!(book, path)
  end

  defp render!(book, path, opts \\ []) do
    case Muro.Emit.V.render(book, path, opts) do
      {:ok, src} -> src
      {:error, msg} -> flunk(msg)
    end
  end

  defp load!(path) do
    case Muro.Load.file(path) do
      {:ok, book} -> book
      {:error, msg} -> flunk(to_string(msg))
    end
  end

  defp write!(text) do
    dir = Path.join(System.tmp_dir!(), "muro-vc-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    path = Path.join(dir, "t.muro")
    File.write!(path, text)
    {load!(path), path}
  end

  defp fun_chunk(src, name) do
    marker = "pub fn #{name}("
    [_, rest] = String.split(src, marker, parts: 2)
    marker <> (rest |> String.split("\n\n") |> hd())
  end

  defp clauses(src) do
    src
    |> String.split("\n")
    |> Enum.filter(&(String.contains?(&1, "requires") or String.contains?(&1, "ensures")))
    |> Enum.join("\n")
  end

  defp sha(bin), do: :crypto.hash(:sha256, bin) |> Base.encode16(case: :lower)

  defp version_free(bin) do
    String.replace(
      bin,
      ~r/\A\/\/ Code generated by muro \d+\.\d+\.\d+\. DO NOT EDIT\./,
      "// Code generated by muro VERSION. DO NOT EDIT."
    )
  end

  defp count(text, needle) do
    text |> String.split(needle) |> length() |> Kernel.-(1)
  end
end
