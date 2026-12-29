defmodule Muro.LowerRustVerifiedTest do
  use ExUnit.Case, async: true

  alias Muro.Lower.Rust.Lowerer
  alias Muro.Lower.Rust.Parser
  alias Muro.Lower.Rust544Reference
  alias Muro.Lower.RustVerified
  alias Muro.Lower.RustVerified.RustCore

  @book_path "examples/lower-rust-verified/rust-core.muro"
  @committed_module_path "lib/muro/lower/rust_verified/rust_core.ex"

  @rustc (
           path =
             System.find_executable("rustc") ||
               Path.join(System.user_home!(), ".cargo/bin/rustc")

           if is_binary(path) and File.regular?(path), do: path, else: nil
         )

  defp contains_pcheck_arm?({:pCheckArm, _, _, _}), do: true

  defp contains_pcheck_arm?(term) when is_tuple(term) do
    term |> Tuple.to_list() |> Enum.any?(&contains_pcheck_arm?/1)
  end

  defp contains_pcheck_arm?(term) when is_list(term) do
    Enum.any?(term, &contains_pcheck_arm?/1)
  end

  defp contains_pcheck_arm?(_), do: false

  defp rustc_compiles!(programs) do
    assert is_binary(@rustc),
           "rustc is required to validate programs accepted by RustVerified and rejected by #544"

    dir =
      Path.join(
        System.tmp_dir!(),
        "rust_verified_rustc_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)

    try do
      for {src, idx} <- Enum.with_index(programs) do
        rs = Path.join(dir, "case_#{idx}.rs")
        out = Path.join(dir, "case_#{idx}.rmeta")
        File.write!(rs, "#![allow(warnings)]\n" <> src <> "\n")

        {output, code} =
          System.cmd(@rustc, ["--crate-type=lib", "--emit=metadata", "-o", out, rs],
            stderr_to_stdout: true
          )

        assert code == 0,
               "unsound acceptance: rejected by #544 and rustc, accepted by RustVerified:\n#{src}\n#{output}"
      end
    after
      File.rm_rf(dir)
    end
  end

  defp check_muro_source!(source) do
    dir =
      Path.join(
        System.tmp_dir!(),
        "rust_verified_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    path = Path.join(dir, "lowered.muro")
    File.write!(path, source)

    try do
      assert :ok == Muro.check_file(path)
    after
      File.rm_rf(dir)
    end
  end

  test "rust-core.muro type-checks and matches the committed emitted Elixir module" do
    assert :ok == Muro.check_file(@book_path)

    assert {:ok, raw_src} = Muro.emit_file(@book_path, Muro.Lower.RustVerified.RustCore)
    {_formatter, opts} = Mix.Tasks.Format.formatter_for_file(@committed_module_path)
    expected = IO.iodata_to_binary([Code.format_string!(raw_src, opts), "\n"])
    committed = File.read!(@committed_module_path)

    assert committed == expected
  end

  test "agrees byte-for-byte with PR #544 lowering and golden point.muro on first-slice items of point.rs" do
    point_first_slice_rs = """
    pub const ORIGIN_X: i64 = 0;

    pub fn add_wrap_u64(a: u64, b: u64) -> u64 {
        a.wrapping_add(b)
    }

    pub fn neg_wrap_i64(x: i64) -> i64 {
        x.wrapping_neg()
    }

    pub fn add_checked_u64(a: u64, b: u64) -> Option<u64> {
        a.checked_add(b)
    }

    pub fn safe_div_i64(a: i64, b: i64) -> Option<i64> {
        a.checked_div(b)
    }

    pub fn tag_code(code: u8) -> u8 {
        match code {
            0 => 10,
            1 => 20,
            _ => code.wrapping_add(1),
        }
    }
    """

    point_first_slice_laws = """
    def wrap-u64-overflow : evidence {add-wrap-u64 (toU64 18446744073709551615) (toU64 1) ≡ toU64 0 : U64} := refl

    def neg-i64-min-wraps : evidence {neg-wrap-i64 (toI64 9223372036854775808) ≡ toI64 9223372036854775808 : I64} := refl

    def checked-u64-overflow : evidence {add-checked-u64 (toU64 18446744073709551615) (toU64 1) ≡ wnone : Opt U64} := refl

    def checked-u64-fits : evidence {add-checked-u64 (toU64 40) (toU64 2) ≡ wsome (toU64 42) : Opt U64} := refl

    def div-by-zero-none : evidence {safe-div-i64 (toI64 10) (toI64 0) ≡ wnone : Opt I64} := refl

    def div-min-by-neg1-none : evidence {safe-div-i64 (toI64 9223372036854775808) (toI64 18446744073709551615) ≡ wnone : Opt I64} := refl

    def tag-code-zero : evidence {tag-code (toU8 0) ≡ toU8 10 : U8} := refl

    def tag-code-wrap : evidence {tag-code (toU8 255) ≡ toU8 0 : U8} := refl
    """

    expected_golden = """
    -- Lowered from Rust (point.rs) by muro lower --from rust.
    -- Semantics: pure total subset with explicit wrapping/checked integer ops.

    def origin-x : run I64 :=
      toI64 0

    def add-wrap-u64 : run Π (+ a : U64) → Π (+ b : U64) → U64 :=
      λ (+ a : U64) → λ (+ b : U64) →
        addi a b

    def neg-wrap-i64 : run Π (+ x : I64) → I64 :=
      λ (+ x : I64) →
        subi (toI64 0) x

    def add-checked-u64 : run Π (+ a : U64) → Π (+ b : U64) → Opt U64 :=
      λ (+ a : U64) → λ (+ b : U64) →
        addc a b

    def safe-div-i64 : run Π (+ a : I64) → Π (+ b : I64) → Opt I64 :=
      λ (+ a : I64) → λ (+ b : I64) →
        divi a b

    def tag-code : run Π (+ code : U8) → U8 :=
      λ (+ code : U8) →
        match (eqi code (toU8 0)) motive (λ _ → U8)
          | wtrue => toU8 10
          | wfalse => (
            match (eqi code (toU8 1)) motive (λ _ → U8)
              | wtrue => toU8 20
              | wfalse => addi code (toU8 1))

    -- Laws from point.laws

    #{String.trim(point_first_slice_laws)}
    """

    opts = [file: "point.rs", laws: {"point.laws", point_first_slice_laws}]
    assert {:ok, items} = Parser.parse(point_first_slice_rs)
    assert {:ok, pr544_muro} = Rust544Reference.lower(items, opts)
    assert {:ok, verified_muro} = RustVerified.lower(point_first_slice_rs, opts)

    assert verified_muro == pr544_muro
    assert verified_muro == expected_golden
    check_muro_source!(verified_muro)
  end

  test "agrees byte-for-byte with PR #544 lowering across all first-slice widths, ops, let/if, and matches" do
    rust_src = """
    pub const MAX_U64: u64 = 18_446_744_073_709_551_615;
    pub const MIN_I64: i64 = -9_223_372_036_854_775_808;

    pub fn wrapping_suite(a: u32, b: u32, c: u8) -> u32 {
        let sum = a.wrapping_add(b);
        let diff: u32 = sum.wrapping_sub(1);
        let _ = c.wrapping_neg();
        diff.wrapping_mul(3u32).wrapping_neg()
    }

    pub fn checked_suite(a: i64, b: i64) -> Option<i64> {
        match a.checked_add(b) {
            Some(s) => match s.checked_sub(1) {
                Some(d) => match d.checked_mul(-2) {
                    Some(p) => match p.checked_div(b) {
                        Some(q) => q.checked_rem(3),
                        None => None,
                    },
                    None => Option::None,
                },
                None => Some(0),
            },
            None => Option::Some(-1),
        }
    }

    pub fn option_reversed_and_wild(opt: Option<u8>, fallback: u8) -> u8 {
        let first = match opt {
            None => fallback,
            Some(v) => v.wrapping_add(1),
        };
        match Some(first) {
            Some(_) => first,
            None => 0,
        }
    }

    pub fn bool_and_bitwise(x: u64, y: u64, flag: bool) -> bool {
        let masked = (!x & y) | (x ^ 255);
        let ord = (masked == y) || (x != y && x < y) || (x <= y && y > 0 && y >= 1);
        if !flag {
            ord == true
        } else if flag != false {
            ord
        } else {
            false
        }
    }

    pub fn int_match_suite(x: i64, _: u8) -> i64 {
        let direct = match x {
            -1 | 0 => 100,
            -9_223_372_036_854_775_808 => 200,
            7 => 300,
            _ => x.wrapping_add(1),
        };
        match direct.wrapping_sub(1) {
            0 => 0,
            99 => 1,
            k => k.wrapping_mul(2),
        }
    }

    pub fn unit_and_reserved(def: u64, plus: u64) -> () {
        let data = def.wrapping_add(plus);
        data;
        if data > 10 {
            ()
        }
        return;
    }
    """

    assert {:ok, items} = Parser.parse(rust_src)
    assert {:ok, pr544_muro} = Rust544Reference.lower(items, file: "suite.rs")
    assert {:ok, verified_muro} = RustVerified.lower_items(items, file: "suite.rs")

    assert verified_muro == pr544_muro
    check_muro_source!(verified_muro)
  end

  test "direct-variable integer match with variable catch-all is definitionally equal to PR #544 output" do
    # Documented convention difference: when matching a direct local variable
    # with a variable catch-all arm (`other => ...`), `translate-int-arms-var`
    # binds `other` via `tLet` (`((λ (+ other : U64) → ...) x)`) whereas PR #544
    # aliases `other` to `x` in its compile-time map. Both terms β-reduce to the
    # exact same normal form for every `x : U64`.
    rust_src = """
    pub fn classify_var(x: u64) -> u64 {
        match x {
            0 => 42,
            other => other.wrapping_add(1),
        }
    }
    """

    assert {:ok, items} = Parser.parse(rust_src)
    assert {:ok, pr544_muro} = Rust544Reference.lower(items)
    assert {:ok, verified_muro} = RustVerified.lower_items(items)

    renamed_544 = String.replace(pr544_muro, "def classify-var :", "def classify-var-544 :")

    equivalence_book = """
    #{verified_muro}

    #{renamed_544}

    def classify-var-agrees : evidence
      Π (+ x : U64) → {classify-var x ≡ classify-var-544 x : U64} :=
      λ (+ x : U64) → refl
    """

    check_muro_source!(equivalence_book)
  end

  test "deep-embedded RustCore.eval_rfn and RustCore.eval_tfn agree on boundary inputs" do
    rust_src = """
    pub fn safe_step(a: i64, b: i64) -> i64 {
        match a.checked_div(b) {
            Some(q) => q.wrapping_add(1),
            None => a.wrapping_neg(),
        }
    }
    """

    assert {:ok, items} = Parser.parse(rust_src)

    assert {:ok, {{:pprogCons, {:mkPFn, is_c, name, params, ret, pbody}, :pprogNil}, _}} =
             RustVerified.adapt_items(items)

    ctx = RustCore.params_to_ctx(params)
    assert {:someRExpr, rbody} = RustCore.resolve_pexpr(pbody, ctx, {:someRTy, ret})

    rfn = {:mkRFn, is_c, name, params, ret, rbody}
    assert RustCore.check_rfn(rfn) == true
    tfn = RustCore.translate_fn(rfn)

    i64_min = Muro.Word.of(:i64, -9_223_372_036_854_775_808)
    i64_neg1 = Muro.Word.of(:i64, -1)

    vectors = [
      {20, 4, {:okVal, {:valI64, 6}}},
      {10, 0, {:okVal, {:valI64, Muro.Word.of(:i64, -10)}}},
      {i64_min, i64_neg1, {:okVal, {:valI64, i64_min}}},
      {i64_min, 1, {:okVal, {:valI64, Muro.Word.of(:i64, -9_223_372_036_854_775_807)}}}
    ]

    for {a, b, expected} <- vectors do
      args = {:vlistCons, {:valI64, a}, {:vlistCons, {:valI64, b}, :vlistNil}}
      assert RustCore.eval_rfn(rfn, args) == expected
      assert RustCore.eval_tfn(tfn, args) == expected
    end
  end

  test "rejects ill-typed, out-of-range, non-exhaustive, and out-of-slice Rust programs" do
    bad_cases = [
      "pub fn over_u8() -> u8 { 256u8 }",
      "pub fn under_i64() -> i64 { -9_223_372_036_854_775_809i64 }",
      "pub fn width_mismatch(a: u32, b: u64) -> u64 { a.wrapping_add(b) }",
      "pub fn bool_ord(a: bool, b: bool) -> bool { a < b }",
      "pub fn unannotated_none() -> u64 { let x = None; 0 }",
      "pub fn non_exhaustive_int(x: u8) -> u8 { match x { 0 => 1, 1 => 2 } }",
      "pub fn non_exhaustive_opt(x: Option<u8>) -> u8 { match x { Some(v) => v } }",
      "pub struct Point { pub x: i64 }",
      "pub enum Color { Red, Blue }",
      "pub fn a() -> u64 { 1 } pub fn b() -> u64 { a() }"
    ]

    for src <- bad_cases do
      assert {:error, _msg} = RustVerified.lower(src)
    end
  end

  test "rejects or-patterns that bind variables, with the #544 error" do
    sources = [
      "pub fn f(x: u64) -> u64 { match x { 0 | k => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(v) | None => 1 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
      assert msg =~ "or-patterns ('|') with variable bindings are not supported"
    end
  end

  test "rejects or-alternatives the integer slice does not accept, in either order" do
    sources = [
      "pub fn f(x: u64) -> u64 { match x { _ | (a, b) => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { _ | Foo { y } => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { _ | Color::Red(v) => 1, 2 => 3 } }",
      "pub fn f(x: u64) -> u64 { match x { _ | true => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { (a, b) | _ => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { Foo { y } | _ => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { Color::Red(v) | _ => 1, 2 => 3 } }",
      "pub fn f(x: u64) -> u64 { match x { true | _ => 1, 2 => 3, _ => 4 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "wildcard or-pattern drops unreachable arms, matching rustc's reachable behavior" do
    src = """
    pub fn f(x: u64) -> u64 {
        match x {
            0 | _ => 1,
            2 => 3,
            _ => 4,
        }
    }
    """

    assert {:ok, items} = Parser.parse(src)
    assert {:ok, reference} = Rust544Reference.lower(items)
    assert {:ok, verified} = RustVerified.lower_items(items)

    # `0 | _` matches every u64. rustc warns that `2 => 3` and `_ => 4` are
    # unreachable and the function returns 1. The verified term is that test
    # of 0. The #544 lowerer still emits a test of the unreachable literal 2.
    assert verified =~ "match (eqi x (toU64 0))"
    assert verified =~ "wtrue => toU64 1"
    assert verified =~ "wfalse => toU64 1"
    refute verified =~ "toU64 2"
    refute verified =~ "toU64 3"
    refute verified =~ "toU64 4"
    assert reference =~ "match (eqi x (toU64 2))"
    assert verified != reference
    check_muro_source!(verified)
  end

  test "rejects ill-typed integer alternatives in either order, including a bare arm" do
    sources = [
      "pub fn f(x: u64) -> u64 { match x { _ | -1 => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { -1 | _ => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { _ | -1i64 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { -1i64 | _ => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { _ | 1i64 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 1i64 | _ => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { _ | 0u8 => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { 0u8 | _ => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: u8) -> u8 { match x { _ | 1u32 => 1, _ => 2 } }",
      "pub fn f(x: u8) -> u8 { match x { 1u32 | _ => 1, _ => 2 } }",
      "pub fn f(x: u8) -> u8 { match x { _ | 256 => 1, _ => 2 } }",
      "pub fn f(x: u8) -> u8 { match x { 256 | _ => 1, _ => 2 } }",
      "pub fn f(x: u8) -> u8 { match x { 256 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { -1i64 => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects an ill-typed Option alternative in either order" do
    sources = [
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | true => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { true | Some(_) | None => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { 0 | Some(_) | None => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(true) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(true) | None => 1 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "reports a binding or-pattern before a later ill-typed alternative" do
    sources = [
      "pub fn f(x: u64) -> u64 { match x { k | true => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | k | true => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { true | k => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "recovers a u64 scrutinee from a bare let and from wrapping_add" do
    sources = [
      "pub fn f(x: u64) -> u64 { let y = x; match y { _ | true => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.wrapping_add(1) { _ | true => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "flattens parenthesized integer or-patterns to the flat or" do
    flat = "pub fn f(x: u64) -> u64 { match x { 0 | 1 | 2 => 1, 3 => 4, _ => 5 } }"

    nested = [
      "pub fn f(x: u64) -> u64 { match x { 0 | (1 | 2) => 1, 3 => 4, _ => 5 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | 1) | 2 => 1, 3 => 4, _ => 5 } }"
    ]

    assert {:ok, flat_items} = Parser.parse(flat)
    assert {:ok, flat_ref} = Rust544Reference.lower(flat_items)
    assert {:ok, flat_ver} = RustVerified.lower_items(flat_items)
    assert flat_ver == flat_ref

    for src <- nested do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, _ref} = Rust544Reference.lower(items)
      assert {:ok, ver} = RustVerified.lower_items(items)
      # The #544 lowerer expands one level and drops the inner literal.
      # Flattening keeps every literal, so the term matches the flat or.
      assert ver == flat_ver
      check_muro_source!(ver)
    end
  end

  test "keeps legal integer and Option or-patterns byte-identical to the #544 lowerer" do
    sources = [
      "pub fn f(x: u64) -> u64 { match x { 0 | 1 => 1, 2 => 3, _ => 4 } }",
      "pub fn f(x: i64) -> i64 { match x { -1 | 0 => 1, _ => 2 } }",
      "pub fn f(x: i64) -> i64 { match x { 0 | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0u64 | 1 => 1, _ => 2 } }",
      "pub fn f(x: u8) -> u8 { match x { 1 | 2 => 1, _ => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(1) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { None | Some(_) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | _ => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { None | _ => 1 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, reference} = Rust544Reference.lower(items)
      assert {:ok, ^reference} = RustVerified.lower_items(items)
    end
  end

  test "rejects a later boolean, tuple, or struct arm after an exhaustive or" do
    sources = [
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, true => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, (a, b) => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, Foo { y } => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, () => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, Color::Red(v) => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None => 1, true => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None => 1, (a, b) => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "keeps a later integer arm aligned with the #544 lowerer" do
    sources = [
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None => 1, 0 => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, -1 => 2 } }",
      "pub fn f(x: u64) -> u64 { let y: u64 = x; match y { _ | -1 => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects an ill-typed integer alternative when the scrutinee type is recovered" do
    sources = [
      "pub fn f(x: u64, y: u64) -> u64 { match x.wrapping_add(y) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64, y: u64) -> u64 { match x.wrapping_add(y) { _ | 0u8 => 1, _ => 2 } }",
      "pub fn f(x: u64, y: u64) -> u64 { match x.wrapping_sub(y) { _ | 0u8 => 1, _ => 2 } }",
      "pub fn f(x: u64, y: u64) -> u64 { match x.wrapping_mul(y) { _ | -1 => 1, _ => 2 } }",
      "pub fn f() -> u64 { let y = 1u64; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { match (if b { x } else { x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.checked_add(1) { Some(_) | None | 0 => 1 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "keeps well-typed recovered scrutinees byte-identical to the #544 lowerer" do
    sources = [
      "pub fn f(x: u64, y: u64) -> u64 { match x.wrapping_add(y) { 0 | 1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.checked_add(1) { Some(_) | None => 1 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, reference} = Rust544Reference.lower(items)
      assert {:ok, ^reference} = RustVerified.lower_items(items)
    end
  end

  test "reports the #544 error when both sides reject a classified pattern" do
    sources = [
      "pub fn f(x: u64, y: u64) -> u64 { match x.wrapping_add(y) { _ | true => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.checked_add(1) { Some(_) | None | true => 1 } }",
      "pub fn f(x: u64) -> u64 { match x.wrapping_add(1u8) { _ | true => 1, _ => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(v) => match v { _ | true => 1, _ => 2 }, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match x { true => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { (a, b) => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { None | _ => 1 } }",
      "pub fn f(x: u64) -> u64 { match x { _ | None => 1 } }",
      "pub fn f(x: bool) -> u64 { match x { _ | 1 => 1, _ => 2 } }",
      "pub fn f(x: bool) -> u64 { match x { 1 | _ => 1, _ => 2 } }",
      "pub fn f(x: bool) -> u64 { match x { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: ()) -> u64 { match x { _ | 1 => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects an ill-typed alternative on a Some or nested match scrutinee" do
    sources = [
      "pub fn f(x: u64) -> u64 { match Some(x) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match Some(x) { Some(_) | None => 1, true => 2 } }",
      "pub fn f(x: u64) -> u64 { match Option::Some(x) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { let y = Some(x); match y { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (Some(x)) { Some(_) | None => 1, (a, b) => 2 } }",
      "pub fn f(x: u64) -> u64 { match Option::Some(x) { Some(_) | None => 1, Foo { y } => 2 } }",
      "pub fn f(x: u64) -> u64 { match { Some(x) } { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => x, _ => x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => x, _ => x }) { 0 | _ => 1, true => 2 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => x, _ => x }) { _ | 0u8 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => x, _ => x }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match { match x { 0 => x, _ => x } } { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match Some(x) { Some(_) | None | true => 1 } }",
      "pub fn f(x: u64) -> u64 { match Some(x) { 0 | Some(_) | None => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => x, _ => x }) { -1 | _ => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects Some and nested match variants at the #544 span" do
    sources = [
      "pub fn f(x: u64) -> u64 { match Some(x) { true | Some(_) | None => 1 } }",
      "pub fn f(x: u64) -> u64 { match Some(x) { None | Some(_) | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match Option::Some(x) { Some(_) | Option::None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match Some(x) { Some(_) | None => 1, () => 2 } }",
      "pub fn f(x: u64) -> u64 { match Some(x) { Some(_) | None => 1, Color::Red(v) => 2 } }",
      "pub fn f(x: u8) -> u8 { match Some(x) { Some(_) | None | 256 => 1 } }",
      "pub fn f(x: u32) -> u32 { match Some(x) { Some(_) | None => 1, true => 2 } }",
      "pub fn f(x: i64) -> i64 { match (match x { 0 => x, _ => x }) { _ | 1u64 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match Some(match x { 0 => x, _ => x }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match (match x { 0 => x, _ => x }) { 0 => x, _ => x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (match x { Some(v) => v, None => 0 }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match (match x { Some(v) => v, None => 0 }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { _ | -1 => 1, _ => 2 }; y }",
      "pub fn f(x: u64) -> u64 { match x { _ | -1 => 1, _ => 2 }; x }",
      "pub fn f(x: u64, y: u64) -> u64 { match Some(x.wrapping_add(y)) { Some(_) | None | 0 => 1 } }",
      "pub fn f(b: bool, x: u64) -> u64 { match Some(if b { x } else { x }) { Some(_) | None | true => 1 } }",
      "pub fn f(x: u64) -> u64 { let y = 1u8; let y = Some(x); match y { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u8) -> u8 { match (match x { 0 => x, _ => x }) { _ | 256 => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "keeps legal Some and nested match scrutinees byte-identical to the #544 lowerer" do
    sources = [
      "pub fn f(x: u64) -> u64 { match Some(x) { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match Option::Some(x) { Some(v) => v, None => 1 } }",
      "pub fn f(x: u64) -> u64 { let y = Some(x); match y { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match { Some(x) } { Some(_) => 1, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match (Some(x)) { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => x, _ => x }) { 0 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => x, _ => x }; match y { 0 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match { match x { 0 => x, _ => x } } { 0 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => 1, _ => x }) { 0 => 1, _ => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match (match x { Some(v) => v, None => 0 }) { 0 => 1, _ => 2 } }",
      "pub fn f() -> u64 { match Some(1u64) { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match Some(x) { Some(_) => 1, Option::None => 0 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, reference} = Rust544Reference.lower(items)
      assert {:ok, ^reference} = RustVerified.lower_items(items)
    end
  end

  test "reports the #544 operand or scrutinee error before a pattern error" do
    sources = [
      "pub fn f(b: bool, x: u64) -> u64 { match x.wrapping_add(if b { 1u8 } else { 1u8 }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.wrapping_add(x.wrapping_add(1u8)) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match { x.wrapping_add(1u8) } { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { x } }",
      "pub fn f(x: u64) -> u64 { if x { x } else { x } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { x } else { 1u8 } }",
      "pub fn f(x: u64) -> u64 { match 1 { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match 256u8 { 0 => 1, _ => 2 } }",
      "pub fn f() -> u64 { match Option::None { Some(_) => 1, None => 0 } }",
      "pub fn f(x: u64) -> u64 { x.wrapping_add(-1) }",
      "pub fn f(a: u32, b: u64) -> u64 { a.wrapping_add(b) }",
      "pub fn f(b: bool) -> u64 { match Some(b) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { let y: Option<u8> = Some(x); match y { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => 1u8, _ => x }) { _ | -1 => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects an ill-typed alternative on a bitwise scrutinee" do
    sources = [
      "pub fn f(x: u64) -> u64 { match (x & 1) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x | 1) { _ | 0u8 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x ^ 1) { 0 | _ => 1, true => 2 } }",
      "pub fn f(x: u8) -> u8 { match (x & 1) { _ | 256 => 1, _ => 2 } }",
      "pub fn f(x: u8) -> u8 { match (x & 1) { _ | 1u32 => 1, _ => 2 } }",
      "pub fn f(x: u32) -> u32 { match (x & 1) { _ | 1u64 => 1, _ => 2 } }",
      "pub fn f(x: i64) -> i64 { match (x & 1) { _ | 1u64 => 1, _ => 2 } }",
      "pub fn f(x: i64) -> i64 { match (x & -1) { _ | 1u8 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match Some(x & 1) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { let y = x & 1; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = x | 1; match y { _ | 0u8 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match { x & 1 } { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: i64) -> i64 { match { x & -1 } { _ | 1u64 => 1, _ => 2 } }",
      "pub fn f(x: u64, y: u64) -> u64 { match (x & y) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { match (if b { x & 1 } else { x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (if x == 0 { x } else { x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => x, _ => x & 1 }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => x & 1, _ => x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.wrapping_add(x & 1) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.checked_add(x & 1) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (x & 1) { _ | -1 => x, _ => x } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects an ill-typed bitwise alternative in every position" do
    sources = [
      "pub const C: u64 = match (1u64 & 1) { _ | -1 => 1, _ => 2 };",
      "pub const C: u64 = match (1u64 & 1) { _ | -1 => 1u64, _ => 2u64 };",
      "pub fn f(x: u64) -> u64 { { match (x & 1) { _ | -1 => 1, _ => 2 } } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { match (x & 1) { _ | -1 => 1, _ => 2 } } else { x } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => match (x & 1) { _ | -1 => 1, _ => 2 }, _ => x } }",
      "pub fn f(x: u64) -> u64 { x.wrapping_add(match (x & 1) { _ | -1 => 1, _ => 2 }) }",
      "pub fn f(x: u64) -> u64 { let y: u64 = match (x & 1) { _ | -1 => 1u64, _ => 2u64 }; y }",
      "pub fn f(x: u64) -> u64 { let y = match (x & 1) { _ | -1 => 1u64, _ => x }; y }",
      "pub fn f(x: u64) -> u64 { let y = match (x & 1) { _ | -1 => 1, _ => 2 }; y }",
      "pub fn f(x: u64) -> u64 { match (x & 1) { _ | -1 => 1u64, _ => 2u64 }; x }",
      "pub fn f(x: u64) -> u64 { match (x & 1) { _ | -1 => 1, _ => 2 }; x }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects an ill-typed alternative when None keeps the Option type" do
    sources = [
      "pub fn f(x: Option<u64>) -> u64 { match (match x { Some(v) => Some(v), None => None }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match (match x { Some(v) => Some(v), None => Option::None }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { let y = match x { Some(v) => Some(v), None => None }; match y { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => None, _ => Some(x) }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => Option::None, _ => Some(x) }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (if true { Some(x) } else { None }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (if true { Some(x) } else { Option::None }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match (match (match x { Some(v) => Some(v), None => None }) { Some(v) => Some(v), None => None }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match (match x { None => None, Some(v) => Some(v) }) { 0 | Some(_) | None => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { _ => Some(x), 0 => None }) { Some(_) | None | true => 1 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects bitwise and None variants at the #544 span" do
    sources = [
      "pub fn f(x: u64) -> u64 { match (!x) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = Some(x & 1); match y { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (x & 1 | 2) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match ((x & 1)) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { match { if b { x & 1 } else { x | 1 } } { _ | 0u8 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { match Some(if b { x & 1 } else { x }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (if x < 1 { x } else { x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (if x <= 1 { x } else { x }) { _ | 0u8 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (if x > 0 { x } else { x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (if x >= 1 { x } else { x }) { _ | true => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (if x != 0 { x } else { x }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u32) -> u32 { match (x | 1) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u8, y: u8) -> u8 { match (x ^ y) { _ | 256 => 1, _ => 2 } }",
      "pub fn f(x: i64) -> i64 { match (!x) { _ | 1u64 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x & 1) { -1 | _ => 1, _ => 2 } }",
      "pub fn f(x: u8) -> u8 { match (x & 1) { 256 | _ => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x & 1) { 0u8 | _ => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x & 1) { true | _ => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x & 1).wrapping_add(1) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.wrapping_sub(x | 1) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.wrapping_mul(x ^ 1) { _ | 0u32 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x.checked_sub(x & 1) { Some(_) | None | true => 1 } }",
      "pub fn f(x: u64) -> u64 { match { let y = x & 1; y } { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match Some({ x & 1 }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(b: bool, x: u64) -> u64 { match (if b { if x == 0 { x & 1 } else { x } } else { x | 1 }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match (if true { match x { Some(v) => Some(v), None => None } } else { None }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (x & 1) { _ | 0 | -1 => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "reports the #544 arm, condition, and leading-catch-all error" do
    sources = [
      "pub fn f(x: u64) -> u64 { let y = match x { _ => 1u8, 0 => x }; y }",
      "pub fn f(x: u64) -> u64 { let y = match x { k => 1u8, 0 => x }; y }",
      "pub fn f(x: u64) -> u64 { let y = match x { _ | 0 => 1u8, _ => x }; y }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => x, _ => 1u8 }; y }",
      "pub fn f(x: u64) -> u64 { match x { 0 => x, _ => 1u8 } }",
      "pub fn f(x: u64) -> u64 { match x { _ => 1u8, 0 => x } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => true, _ => x } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => 1u8, _ => x } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { match x { 0 => 1u8, _ => x } } else { x } }",
      "pub fn f(x: u64) -> u64 { { match x { 0 => true, _ => false } } }",
      "pub fn f(x: u64) -> u64 { let y: u64 = match x { _ => 1u8, 0 => x }; y }",
      "pub fn f(x: u64) -> u64 { let y: u64 = match x { 0 => x, _ => 1u8 }; y }",
      "pub fn f(x: u64) -> u64 { match x { 0 => match x { 0 => 1u8, _ => x }, _ => x } }",
      "pub const C: u64 = match 1u64 { 0 => 1u8, _ => 2u64 };",
      "pub fn f(x: u64) -> u64 { x.wrapping_add(match x { 0 => 1u8, _ => x }) }",
      "pub fn f(x: u64) -> u64 { if x & 1 { x } else { x } }",
      "pub fn f(x: u64) -> u64 { if x == 0 { 1u8 } else { x } }",
      "pub fn f(x: u64) -> u64 { if x == 0 { true } else { x } }",
      "pub fn f(x: u64, y: u8) -> u64 { x & y }",
      "pub fn f(x: u8) -> u8 { x & 256 }",
      "pub fn f(x: u64) -> u64 { let y: u64 = x & 1u8; y }",
      "pub fn f(x: u64) -> u64 { x & -1 }",
      "pub fn f(b: bool, x: u64) -> bool { b && x }",
      "pub fn f(x: u64) -> () { if x & 1 { () } }",
      "pub fn f(b: bool) -> bool { b < true }",
      "pub fn f(b: bool) -> u64 { b < true }",
      "pub fn f(b: bool) -> bool { true == 1 }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(v) => Some(v), None => None } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { None => 1u8, Some(v) => true } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { x } else { None } }",
      "pub fn f(x: u64) -> u64 { Some(x) }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "keeps legal bitwise, comparison, and None programs byte-identical" do
    sources = [
      "pub fn f(x: u64) -> u64 { x & 1 }",
      "pub fn f(x: u64) -> u64 { x | 1 }",
      "pub fn f(x: u64) -> u64 { x ^ 1 }",
      "pub fn f(x: u64) -> u64 { !x }",
      "pub fn f(x: u64) -> u64 { match (!x) { 0 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { if x == 0 { x } else { x } }",
      "pub fn f(x: u64) -> u64 { if !(x == 0) { x } else { 1 } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b && true { x } else { x } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b || false { x & 1 } else { x | 1 } }",
      "pub fn f(x: u64) -> u64 { if x != 0 { x } else { x & 1 } }",
      "pub fn f(x: u64) -> u64 { 1 & 1 }",
      "pub fn f(x: i64) -> i64 { (x & -1) | x }",
      "pub fn f(x: u64, y: u64) -> u64 { (x & y) | (x ^ y) }",
      "pub fn f(x: Option<u64>) -> Option<u64> { match x { Some(v) => Some(v), None => None } }",
      "pub fn f(x: Option<u64>) -> Option<u64> { match x { None => None, Some(v) => Some(v) } }",
      "pub fn f(b: bool, x: u64) -> Option<u64> { if b { None } else { Some(x) } }",
      "pub fn f(b: bool, x: u64) -> Option<u64> { if b { Some(x) } else { None } }",
      "pub fn f(x: u64) -> Option<u64> { match x { _ => None, 0 => Some(x) } }",
      "pub fn f(x: u64) -> Option<u64> { match x { 0 => Some(x), _ => None } }",
      "pub fn f(x: u64) -> u64 { let y = match x { _ => x, 0 => 1u8 }; y }",
      "pub fn f(x: u64) -> u8 { let y = match x { _ => 1u8, 0 => x }; y }",
      "pub fn f(x: u64) -> u64 { let y: Option<u64> = Some(x & 1); match y { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> bool { x == 0 }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, reference} = Rust544Reference.lower(items)
      assert {:ok, ^reference} = RustVerified.lower_items(items)
    end
  end

  test "accepts a leading or or named catch-all the #544 lowerer accepts" do
    sources = [
      "pub fn f(x: u64) -> u8 { let y = match x { _ | 0 => 1u8, _ => x }; y }",
      "pub fn f(x: u64) -> u8 { let y = match x { k => 1u8, 0 => x }; y }",
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 2 => 3u8, _ => 4u8 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, _reference} = Rust544Reference.lower(items)
      assert {:ok, _verified} = RustVerified.lower_items(items)
    end
  end

  @tag timeout: 180_000
  test "a wildcard-or catch-all does not type-check later unreachable arms" do
    # The #544 lowerer expands `_ | 0` and `0 | _`, sees the wildcard row,
    # and does not type-check a later unreachable body. Bytes still differ:
    # the verified term stops at the wildcard, and the reference still tests
    # the unreachable literal.
    sources = [
      "pub fn f(x: u64) -> u8 { match x { _ | 0 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, 2 => true } }",
      "pub fn f(x: u32) -> u8 { match x { _ | 0 => 1u8, 2 => x } }",
      "pub fn f(x: i64) -> i64 { match x { 0 | _ => 1, 2 => true } }",
      "pub fn f(x: i64) -> u8 { match x { _ | -1 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { let y = match x { _ | 0 => 1u8, 2 => x }; y }",
      "pub fn f(x: u64) -> u8 { let y: u8 = match x { _ | 0 => 1u8, 2 => x }; y }",
      "pub fn f(x: u64) -> u8 { { match x { _ | 0 => 1u8, 2 => x } } }",
      "pub fn f(x: u64) -> u8 { let y = { match x { 0 | _ => 1u8, 2 => x } }; y }",
      "pub fn f(x: u64) -> u8 { match x { 0 => match x { _ | 0 => 1u8, 2 => x }, _ => 1u8 } }",
      "pub fn f(x: u64) -> u8 { match x { _ | 0 => 1u8, 2u64 => x } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, 2 | 3 => true } }",
      "pub fn f(x: u64) -> u64 { match x { _ | 0 => 1, 2u64 => true } }",
      "pub fn f(x: u32) -> u32 { match x { 0 | _ => 1, 2 => true } }",
      "pub fn f(x: u64) -> u8 { match x { 1 => 1, _ | 0 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { match x { _ | 0 | 1 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | 1 | _ => 1, 2 | 4 => true } }",
      "pub fn f(x: u64) -> u8 { match x { (_ | 0) => 1u8, 2 => x } }",
      "pub const C: u8 = match 1u64 { _ | 0 => 1u8, 2 => 3u64 };",
      "pub fn f(b: bool, x: u64) -> u8 { if b { match x { _ | 0 => 1u8, 2 => x } } else { 1u8 } }",
      "pub fn f(x: u64) -> u8 { match (match x { _ | 0 => 1u8, 2 => x }) { 0 => 1u8, _ => 2u8 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => 1, _ => 2, 3 => true } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, _reference} = Rust544Reference.lower(items)
      assert {:ok, verified} = RustVerified.lower_items(items)
      check_muro_source!(verified)
    end
  end

  test "a nested or that only contains a wildcard is not a catch-all" do
    # The #544 lowerer expands an or one level. A leftover nested or is not
    # a default row, so `(0 | _) | 1` is non-exhaustive. A later real `_`
    # makes the match exhaustive and the literal arm before it is still
    # type-checked. Parentheses unwrap, so `(_ | 0)` stays a flat catch-all.
    sources = [
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | (_ | 1) => 1, 2 => true } }",
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 2 => x, _ => 1u8 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | (_ | 1) => 1, 2 => true, _ => 4 } }",
      "pub fn f(x: u64) -> u64 { match x { (_ | _) | 1 => 1, 2 => true, _ => 4 } }",
      "pub fn f(x: u64) -> u8 { match x { (_ | 0) | 1 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { match x { 1 | (0 | _) => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { match x { ((0 | _) | 1) | 4 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { match x { 0 | (1 | (_ | 3)) => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { match x { 0 | (_ | _) => 1u8, 2 => x } }",
      "pub fn f(x: i64) -> i64 { match x { (0 | _) | -1 => 1, 2 => true } }",
      "pub fn f(x: i64) -> u8 { match x { (0 | _) | -1 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 2 => 3u8 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | (_ | 1) => 1, 2 => 3 } }",
      "pub fn f(x: u64) -> u8 { match x { 2 => x, (0 | _) | 1 => 1u8 } }",
      "pub fn f(x: u64) -> u8 { let y = match x { (0 | _) | 1 => 1u8, 2 => x }; y }",
      "pub fn f(x: u64) -> u8 { let y: u8 = match x { (0 | _) | 1 => 1u8, 2 => x }; y }",
      "pub fn f(x: u64) -> u8 { { match x { (0 | _) | 1 => 1u8, 2 => x } } }",
      "pub fn f(x: u64) -> u8 { let y = { match x { 0 | (_ | 1) => 1u8, 2 => x } }; y }",
      "pub fn f(b: bool, x: u64) -> u8 { if b { match x { (0 | _) | 1 => 1u8, 2 => x } } else { 1u8 } }",
      "pub const C: u8 = match 1u64 { (0 | _) | 1 => 1u8, 2 => 3u64 };",
      "pub fn f(x: u64) -> u8 { match x { 0 => match x { (0 | _) | 1 => 1u8, 2 => x }, _ => 1u8 } }",
      "pub fn f(x: u64) -> u8 { match (x & 1) { (0 | _) | 1 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { match (x | 1) { 0 | (_ | 1) => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u8 { match (x ^ 1) { (_ | 0) | 1 => 1u8, 2 => x } }",
      "pub fn f(x: u64) -> u64 { match (!x) { 0 | (_ | _) => 1, 2 => true } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  @tag timeout: 180_000
  test "a one-level direct literal covers a later copy of that literal" do
    # The #544 lowerer expands an or one level and types only the first row
    # that covers each literal. The `1` in `(0 | _) | 1` is that row, so a
    # later `1 => x` is not typed. A buried `_` is still not a catch-all.
    sources = [
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 1 => x, _ => 2u8 } }",
      "pub fn f(x: u64) -> u8 { match x { 1 | (0 | _) => 1u8, 1 => x, _ => 2u8 } }",
      "pub fn f(x: u64) -> u64 { match x { (_ | 0) | 1 => 1, 1 => true, _ => 2 } }",
      "pub fn f(x: u64) -> u8 { match x { 0 | (_ | 1) => 1u8, 0 => x, _ => 2u8 } }",
      "pub fn f(x: u64) -> u8 { match x { (_ | 1) | 0 => 1u8, 0 => x, _ => 2u8 } }",
      "pub fn f(x: u64) -> u8 { match x { ((0 | _) | 1) | 4 => 1u8, 4 => x, _ => 2u8 } }",
      "pub fn f(x: u64) -> u8 { match x { (0 | 1 | _) | 2 => 1u8, 2 => x, _ => 1u8 } }",
      "pub fn f(x: u64) -> u8 { match x { 2 | (0 | (_ | 1)) => 1u8, 2 => x, _ => 1u8 } }",
      "pub fn f(x: u64) -> u8 { match x { 0 | (1 | (2 | _)) => 1u8, 0 => x, _ => 2u8 } }",
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 1 => x, k => 2u8 } }",
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 1 => x, 0 | _ => 2u8 } }",
      "pub fn f(x: u64) -> u8 { let y = match x { (0 | _) | 1 => 1u8, 1 => x, _ => 2u8 }; y }",
      "pub fn f(x: u64) -> u8 { let y: u8 = match x { (0 | _) | 1 => 1u8, 1 => x, _ => 2u8 }; y }",
      "pub fn f(x: u64) -> u8 { { match x { (0 | _) | 1 => 1u8, 1 => x, _ => 2u8 } } }",
      "pub fn f(b: bool, x: u64) -> u8 { if b { match x { (0 | _) | 1 => 1u8, 1 => x, _ => 2u8 } } else { 1u8 } }",
      "pub const C: u8 = match 1u64 { (0 | _) | 1 => 1u8, 1 => 3u64, _ => 2u8 };",
      "pub fn f(x: u64) -> u8 { match (x & 1) { (0 | _) | 1 => 1u8, 1 => x, _ => 2u8 } }",
      "pub fn f(x: i64) -> i64 { match x { (0 | _) | -1 => 1, -1 => true, _ => 4 } }",
      "pub fn f(x: u64) -> u8 { match x { (0 | 1) | 2 => 1u8, 2 => x, _ => 4u8 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | 1) | 2 => 1, 2 => true, _ => 4 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, _reference} = Rust544Reference.lower(items)
      assert {:ok, verified} = RustVerified.lower_items(items)
      check_muro_source!(verified)
    end

    # The unreachable copy is not part of the term. A well-typed copy of the
    # same literal lowers to the same bytes.
    ill = "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 1 => x, _ => 2u8 } }"
    well = "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 1 => 9u8, _ => 2u8 } }"
    assert {:ok, ill_items} = Parser.parse(ill)
    assert {:ok, well_items} = Parser.parse(well)
    assert {:ok, ill_verified} = RustVerified.lower_items(ill_items)
    assert {:ok, well_verified} = RustVerified.lower_items(well_items)
    assert ill_verified == well_verified
  end

  test "a later literal one-level expansion does not cover is still type-checked" do
    sources = [
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 2 => x, _ => 1u8 } }",
      "pub fn f(x: u64) -> u8 { match x { ((0 | _) | 1) | 4 => 1u8, 1 => x, _ => 2u8 } }",
      "pub fn f(x: u64) -> u8 { match x { 0 | (_ | 1) => 1u8, 1 => x, _ => 2u8 } }",
      "pub fn f(x: u64) -> u8 { match x { 0 | (1 | 2) => 1u8, 2 => x, _ => 4u8 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "later patterns after a wildcard-or still match the #544 error" do
    sources = [
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, true => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { _ | 0 => 1, 2 | true => 3 } }",
      "pub fn f(x: u64) -> u8 { match x { _ | 0 => 1u8, 2u8 => x } }",
      "pub fn f(x: u64) -> u8 { match x { 1 => x, 0 | _ => 1u8, 2 => true } }",
      "pub fn f(x: u64) -> u64 { match x { 1 => 1u8, _ | 0 => x, 2 => true } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => 1, _ => 2, true => 3 } }",
      "pub fn f(x: u64) -> u64 { match x { 1 => 2, 0 | _ => 3, true => 4 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 | _ => 1, 2 => true }; y }",
      "pub fn f(x: u64) -> u64 { match (x & 1) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x ^ 1) { 0 | _ => 1, true => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => Some(x), _ => None }) { None | Some(_) | true => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { _ => None, 0 => Some(x) }) { None | Some(_) | true => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match (match x { k => None }) { Some(_) | None | true => 1 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "accepts trailing return statements in non-unit functions, if branches, and match arms" do
    sources = [
      "pub fn f(x: u64) -> u64 { return x; }",
      "pub fn f() -> u64 { return 42; }",
      "pub fn f(x: u64) -> u64 { let y = x.wrapping_add(1); return y; }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { return x; } else { return 0; } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => { return 1; }, _ => { return x; } } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => return 1, _ => return x } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(v) => { return v; }, None => { return 0; } } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { { let y = x; return y; } } else { return 0; } }",
      "pub fn f(x: u64) -> Option<u64> { return Some(x); }",
      "pub fn f() -> Option<u64> { return None; }",
      "pub fn f(b: bool) -> () { if b { return; } }",
      "pub fn f() -> () { return (); }",
      "pub fn f(x: u64) -> u64 { (return x) }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, reference} = Rust544Reference.lower(items)
      assert {:ok, ^reference} = Lowerer.lower(items)
      assert {:ok, ^reference} = RustVerified.lower_items(items)
      check_muro_source!(reference)
    end
  end

  test "rejects ill-typed and non-tail return expressions with the #544 error" do
    sources = [
      "pub fn f(x: u64) -> u64 { return true; }",
      "pub fn f(x: u64) -> u64 { return true }",
      "pub fn f(x: u64) -> u64 { return; }",
      "pub fn f(x: u64) -> u64 { return }",
      "pub fn f(x: u64) -> () { return x; }",
      "pub fn f(b: bool, x: u64) -> () { if b { return x; } }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { return x; } else { return true; } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => { return true; }, _ => { return x; } } }",
      "pub fn f(x: u64) -> u64 { return x; x }",
      "pub fn f(x: u64) -> u64 { return x; true }",
      "pub fn f(x: u64) -> u64 { return return x; }",
      "pub fn f(x: u64) -> u64 { let y = return x; y }",
      "pub fn f(x: u64) -> u64 { let y: u64 = return x; y }",
      "pub fn f(x: u64) -> u64 { let y = { return x; }; y }",
      "pub fn f(b: bool, x: u64) -> u64 { let y = if b { return x; } else { x }; y }",
      "pub fn f(b: bool, x: u64) -> u64 { if b { return x; } x }",
      "pub fn f(x: u64) -> u64 { { return x; }; x }",
      "pub const C: u64 = return 1;",
      "pub const C: u64 = { return 1; };",
      "pub fn f(x: u64) -> u64 { (return x).wrapping_add(1) }",
      "pub fn f(x: u64) -> u64 { match return x { 0 => 1, _ => 2 } }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = Lowerer.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "accepts valid unit let bindings and stays definitionally equal to #544" do
    sources = [
      "pub fn f() -> u64 { let () = (); 1 }",
      "pub fn f() -> () { let (): () = (); }",
      "pub fn f(u: (), x: u64) -> u64 { let () = u; x }",
      "pub fn f(b: bool, x: u64) -> u64 { let () = if b { () }; x }",
      "pub fn f(x: u64) -> u64 { let () = { let y = x; }; let y = { let () = (); x }; y }",
      "pub fn f(x: u64) -> u64 { let () = match x { 0 => (), _ => () }; return x; }",
      "pub const C: u64 = { let () = (); 2 };"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, _reference} = Rust544Reference.lower(items)
      assert {:ok, _live} = Lowerer.lower(items)
      assert {:ok, verified} = RustVerified.lower_items(items)
      check_muro_source!(verified)
    end

    unit_src = "pub fn f(u: (), x: u64) -> u64 { let () = u; x }"
    assert {:ok, items} = Parser.parse(unit_src)
    assert {:ok, pr544_muro} = Lowerer.lower(items)
    assert {:ok, verified_muro} = RustVerified.lower_items(items)

    renamed_544 = String.replace(pr544_muro, "def f :", "def f-544 :")

    equivalence_book = """
    #{verified_muro}

    #{renamed_544}

    def f-unit-let-agrees : evidence
      Π (+ u : Unit) → Π (+ x : U64) → {f u x ≡ f-544 u x : U64} :=
      λ (+ u : Unit) → λ (+ x : U64) → refl
    """

    check_muro_source!(equivalence_book)
  end

  test "rejects non-unit let () bindings and preserves block scrutinee type recovery" do
    sources = [
      "pub fn f(x: u64) -> u64 { let () = x; x }",
      "pub fn f(x: u64) -> u64 { let (): u64 = x; x }",
      "pub fn f(x: u64) -> u64 { let () = true; x }",
      "pub const C: u64 = { let () = 1u64; 2 };",
      "pub fn f(b: bool, x: u64) -> () { if b { let () = x; () } }",
      "pub fn f(x: u64) -> u64 { let y = { let () = (); x }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match Some({ let () = (); x }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match { let () = (); x } { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { let y = if b { x } else { let () = (); 0 }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let (): () = x; x }",
      "pub fn f(x: u64) -> u64 { let (): u64 = true; x }",
      "pub fn f(x: u64) -> u64 { let () = 1; x }",
      "pub fn f(x: u64) -> u64 { let () = None; x }",
      "pub fn f(x: u64) -> u64 { let (): Option<u64> = None; x }",
      "pub fn f(x: u64) -> u64 { let () = Some(x); x }",
      "pub fn f(x: u64) -> u64 { let () = x == 0; x }",
      "pub fn f(b: bool, x: u64) -> u64 { let () = !b; x }",
      "pub fn f(b: bool, x: u64) -> u64 { let () = b && true; x }",
      "pub fn f(x: u64) -> u64 { let () = (1).wrapping_add(x); x }",
      "pub fn f(x: u64) -> u64 { let () = (1).checked_add(x); x }",
      "pub fn f(x: u64) -> u64 { { let () = x; () }; x }",
      "pub fn f(x: u64) -> u64 { let y = { let () = x; x }; y }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = Lowerer.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end

    # Even when the adapter cannot recover a comparison-bound local or sees an
    # out-of-slice annotation, both cases are still cleanly rejected.
    extra_rejected = [
      "pub fn f(x: u64) -> u64 { let () = { let y = x == 0; y }; x }",
      "pub fn f(x: u64) -> u64 { let (): Box<u64> = x; x }",
      "pub fn f(x: u64) -> u64 { let (): Option<bool> = None; x }"
    ]

    for src <- extra_rejected do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, _} = Lowerer.lower(items)
      assert {:error, _} = RustVerified.lower_items(items)
    end
  end

  test "accepts unsuffixed integer literal receivers on wrapping and checked methods" do
    sources = [
      "pub fn f(x: u64) -> u64 { let y = (1).wrapping_add(x); y }",
      "pub fn f(x: u64) -> Option<u64> { let y = (1).checked_add(x); y }",
      "pub fn f(x: u64) -> u64 { match (1).wrapping_add(x) { 0 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (1).checked_add(x) { Some(v) => v, None => 0 } }",
      "pub fn f(x: i64) -> i64 { let y = (-1).wrapping_add(x); y }",
      "pub fn f(x: u64) -> u64 { (1).wrapping_add(x); x }",
      "pub fn f(x: u8) -> u8 { let y = (1).wrapping_sub(x); y }",
      "pub fn f(x: u32) -> u32 { let y = (2).wrapping_mul(x); y }",
      "pub fn f(x: i64) -> Option<i64> { let y = (-1).checked_sub(x); y }",
      "pub fn f(x: i64) -> Option<i64> { let y = (-2).checked_mul(x); y }",
      "pub fn f(x: i64) -> Option<i64> { let y = (-10).checked_div(x); y }",
      "pub fn f(x: u32) -> Option<u32> { let y = (10).checked_rem(x); y }",
      "pub fn f(x: u64) -> u64 { let y = (1).wrapping_add((2).wrapping_mul(x)); y }",
      "pub fn f(x: u64) -> u64 { let y = ((1)).wrapping_add(x).wrapping_sub(2); y }",
      "pub fn f(x: u64) -> u64 { (1).checked_add(x); x }",
      "pub fn f(x: u64) -> u64 { let y = (1).wrapping_add(x); return y; }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, reference} = Rust544Reference.lower(items)
      assert {:ok, ^reference} = Lowerer.lower(items)
      assert {:ok, ^reference} = RustVerified.lower_items(items)
      check_muro_source!(reference)
    end
  end

  test "rejects ill-typed unsuffixed literal receivers and recovers width for patterns" do
    sources = [
      "pub fn f(x: u8) -> u8 { let y = (256).wrapping_add(x); y }",
      "pub fn f(x: u64) -> u64 { let y = (-1).wrapping_add(x); y }",
      "pub fn f(x: u64) -> Option<u64> { let y = (-1).checked_add(x); y }",
      "pub fn f() -> u64 { let y = (1).wrapping_add(2); y }",
      "pub fn f() -> Option<u64> { let y = (1).checked_add(2); y }",
      "pub fn f(b: bool) -> u64 { let y = (1).wrapping_add(b); 1 }",
      "pub fn f(b: bool) -> u64 { let y = (1).checked_add(b); 1 }",
      "pub fn f(x: u64) -> u64 { let y = (1).wrapping_add(x == 0); 1 }",
      "pub fn f(x: u64) -> u64 { (1).checked_add(x) }",
      "pub fn f(x: u64) -> u64 { match (1).wrapping_add(x) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = (1).wrapping_add(x); match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (1).checked_add(x) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (1).checked_add(x) { Some(v) => match v { _ | -1 => 1, _ => 2 }, None => 0 } }",
      "pub fn f(b: bool) -> u64 { let y = b.wrapping_neg(); 1 }",
      "pub fn f(x: u64) -> u64 { let y = (1).wrapping_add(x.checked_add(1)); 1 }",
      "pub fn f(x: u64) -> u64 { let y = (1).wrapping_add(x.wrapping_add(1u8)); y }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = Lowerer.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "recovers scrutinee and let binding types via RustCore to reject ill-typed or-patterns" do
    sources = [
      # Context-typed sibling branches and arms (if / match / Some / bitwise / ! / wrapping / checked)
      "pub fn f(x: u64) -> u64 { match (if true { Some(x) } else { Some(1) }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { let y = match x { Some(v) => Some(v), None => Some(1) }; match y { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (if true { x } else { 1 & 2 }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => !0, _ => x }; match y { _ | -1 => 1, _ => 2 } }",
      # Bool-typed locals and match-typed conditions feeding if / Some / wrapping / checked
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { x }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { x }; match y { _ | 0u8 => 1, _ => 2 } }",
      "pub fn f(x: u8) -> u8 { let c = x == 0; let y = if c { x } else { x }; match y { _ | 256 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { let c = !b; let y = if c { x } else { x }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { let c = b && true; let y = if c { x } else { x }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { let c = b || false; let y = if c { x } else { x }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; match Some(if c { x } else { x }) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { x }; match y.wrapping_add(1) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = if match x { 0 => x == 0, _ => false } { x } else { x }; match y { _ | -1 => 1, _ => 2 } }",
      # Unsuffixed literal receivers on wrapping_* / checked_* inside sibling branches and arms
      "pub fn f(b: bool, x: u64) -> u64 { let y = if b { x } else { (1).wrapping_add(2) }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => (1).checked_add(2), _ => Some(x) }; match y { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { x }; match (1).wrapping_add(y) { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { let y = if b { x } else { (1).wrapping_neg() }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { let y = if b { (1).wrapping_neg() } else { x }; match y { _ | -1 => 1, _ => 2 } }",
      # Shadowing, wildcard parameters, nested match binders, statements, and const items
      "pub fn f(x: u64) -> u64 { let c = x == 0; let x = if c { 1u8 } else { 1 & 2 }; match x { _ | 256 => 1, _ => 2 } }",
      "pub fn f(_: u8, x: u64, _: bool) -> u64 { let c = x == 0; let y = if c { x } else { 1 & 2 }; match y { _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (if true { Some(x) } else { Some(1) }) { Some(v) => match v { _ | -1 => 1, _ => 2 }, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match (if true { x } else { (1).wrapping_add(2) }) { 0 => 1, k => match k { _ | -1 => 1, _ => 2 } } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { x }; match y { _ | -1 => 1u64, _ => 2u64 }; x }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { x }; let _ = match y { _ | -1 => 1u64, _ => 2u64 }; x }",
      "pub const C: u64 = { let c = 1u64 == 0; let y = if c { 1u64 } else { 1 & 2 }; match y { _ | -1 => 1, _ => 2 } };",
      "pub const C: u64 = match (if true { Some(1u64) } else { Some(1) }) { Some(_) | None | 0 => 1 };"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = Lowerer.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end
  end

  test "rejects nested and later ill-typed or-pattern alternatives, Option sub-patterns, and dropped live arms" do
    matching_544 = [
      # Nested and later integer alternatives
      "pub fn f(x: u64) -> u64 { match x { | _ | -1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | (1 | (2 | -1)) => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { ((0 | _) | (1 | -1)) => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { ((_ | 0) | 1) | 2u8 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, (0 | -1) => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 => 1, -0 => 2, _ => 3 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | 0u8 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { _ => 1, 0 | -1 => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { _ => 1, 0 | k => 2 } }",
      "pub fn f(x: u8) -> u8 { match x { 0 | _ => 1, 256 => 2 } }",
      "pub fn f(x: i64) -> i64 { match x { 0 | _ => 1, 9223372036854775808 => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | _ => 1, 1i32 => 2 } }",
      # Nested and later Option alternatives and sub-patterns
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(None) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Option::Some(None) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(Option::None) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(-1) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(0u8) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(Some(1)) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(0 | -1) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Some(0 | k) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | (None | 0) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { (Some(_) | None) | 0 => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | (None | Some(-1)) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | _ | 0 => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { None | _ | Some(-1) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1, None => 2, Some(-1) => 3 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1, None => 2, Some(0 | -1) => 3 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1, None => 2, Some(v) | None => 3 } }",
      # Dropped live arms behind RustCore-recovered scrutinees and nested ors
      "pub fn f(x: u64) -> u8 { let c = x == 0; let y = if c { x } else { x }; match y { (0 | _) | 1 => 1u8, 2 => x, _ => 1u8 } }",
      "pub fn f(x: u64) -> u8 { let c = x == 0; let y = if c { x } else { x }; match y { 0 | (1 | 2) => 1u8, 2 => x, _ => 4u8 } }",
      "pub fn f(x: u64) -> u8 { let c = x == 0; let y = if c { x } else { x }; match y { (0 | _) | 1 => 1u8, 2 => 3u8 } }",
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 2 => { let c = x == 0; if c { x } else { x } }, _ => 1u8 } }",
      "pub fn f(x: u64) -> u8 { match x { (0 | _) | 1 => 1u8, 2 => if true { x } else { 1 & 2 }, _ => 1u8 } }",
      # Ambiguous or unknown scrutinees fail safely instead of skipping patterns
      "pub fn f() -> u64 { match (if true { 1 } else { 2 }) { _ | -1 => 1, _ => 2 } }",
      "pub fn f() -> u64 { match (1 & 2) { _ | -1 => 1, _ => 2 } }",
      "pub fn f() -> u64 { match (!0) { _ | -1 => 1, _ => 2 } }",
      "pub fn f() -> u64 { match ((1).wrapping_add(2)) { _ | -1 => 1, _ => 2 } }",
      "pub fn f() -> u64 { match ((1).checked_add(2)) { Some(_) | None | 0 => 1 } }",
      "pub fn f() -> u64 { match ((1).wrapping_neg()) { _ | -1 => 1, _ => 2 } }",
      "pub fn f() -> u64 { match (Some(1)) { Some(_) | None | 0 => 1 } }",
      "pub fn f(x: u64) -> u64 { match (match x { 0 => 1, _ => 2 }) { _ | -1 => 1, _ => 2 } }",
      # Default-arm block errors in unannotated matches report the default-arm error
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => 1u64, _ => { return 2u64; } }; y }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => 1u64, _ => { let () = x; } }; y }",
      "pub fn f(x: Option<u64>) -> u64 { let y = match x { Some(_) => { return 2u64; }, None => 1u64 }; y }"
    ]

    for src <- matching_544 do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = Lowerer.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end

    # Top-level Some(None) in later arms is rejected by rustc and rejected here.
    rustc_rejected = [
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1, None => 2, Some(None) => 3 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None => 1, Some(None) => 2 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1, None => 2, Option::Some(None) => 3 } }"
    ]

    for src <- rustc_rejected do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = RustVerified.lower_items(items)
      assert msg =~ "Some(None)"
    end
  end

  test "keeps boolean and unit scrutinee match rejection while matching #544 on ill-typed patterns" do
    matching_544_errors = [
      "pub fn f(x: u64) -> u64 { match (x == 0) { _ | 1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; match c { _ | 1 => 1, _ => 2 } }",
      "pub fn f(b: bool) -> u64 { match (!b) { _ | 1 => 1, _ => 2 } }",
      "pub fn f(b: bool) -> u64 { match (b && true) { _ | 1 => 1, _ => 2 } }",
      "pub fn f(b: bool) -> u64 { match b { _ | () => 1, _ => 2 } }",
      "pub fn f(b: bool) -> u64 { match b { _ | Some(_) => 1, _ => 2 } }",
      "pub fn f(b: bool) -> u64 { match b { _ | None => 1, _ => 2 } }",
      "pub fn f(b: bool) -> u64 { let u = if b { () }; match u { _ | 1 => 1 } }",
      "pub fn f() -> u64 { match () { _ | true => 1 } }"
    ]

    for src <- matching_544_errors do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = Lowerer.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end

    slice_rejected = [
      "pub fn f(b: bool) -> u64 { match b { true => 1, false => 2 } }",
      "pub fn f(b: bool) -> u64 { match b { _ | true => 1, _ => 2 } }",
      "pub fn f(b: bool) -> u64 { match b { _ => 1 } }",
      "pub fn f(x: u64) -> u64 { match (x == 0) { true => 1, false => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x == 0) { _ | true => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match (x == 0) { _ => 1 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; match c { true => 1, false => 2 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; match c { _ | true => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; match c { _ => 1 } }",
      "pub fn f(b: bool) -> u64 { match (!b) { true => 1, false => 2 } }",
      "pub fn f(b: bool) -> u64 { match (b && true) { true => 1, false => 2 } }",
      "pub fn f() -> u64 { match () { () => 1 } }",
      "pub fn f() -> u64 { match () { _ | () => 1 } }",
      "pub fn f() -> u64 { match () { _ => 1 } }",
      "pub fn f(b: bool) -> u64 { let u = if b { () }; match u { () => 1 } }"
    ]

    for src <- slice_rejected do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = RustVerified.lower_items(items)
      assert msg =~ "outside the first verified slice"
    end
  end

  test "keeps valid programs with RustCore-recovered scrutinees and bool locals byte-identical to #544" do
    sources = [
      "pub fn f(x: u64) -> u64 { match (if true { Some(x) } else { Some(1) }) { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match (if true { Some(x) } else { Some(1) }) { Some(_) | None | Some(1) => 1 } }",
      "pub fn f(x: Option<u64>) -> u64 { let y = match x { Some(v) => Some(v), None => Some(1) }; match y { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> u64 { match (if true { x } else { 1 & 2 }) { 0 | 1 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => !0, _ => x }; match y { 0 => 1, _ => y } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { x }; match y { 0 | 1 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { let c = !b; let y = if c { x } else { x }; match y.wrapping_add(1) { 0 => 1, _ => 2 } }",
      "pub fn f(b: bool, x: u64) -> u64 { let c = b && true; match Some(if c { x } else { x }) { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> u64 { let y = if match x { 0 => x == 0, _ => false } { x } else { (1).wrapping_neg() }; match y { 0 => 1, _ => y } }",
      "pub fn f(b: bool, x: u64) -> u64 { let y = if b { x } else { (1).wrapping_add(2) }; match y { 0 => 1, _ => y } }",
      "pub fn f(x: u64) -> u64 { let y = match x { 0 => (1).checked_add(2), _ => Some(x) }; match y { Some(v) => v, None => 0 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { x }; match (1).wrapping_add(y) { 0 => 1, _ => 2 } }",
      "pub fn f(_: u8, x: u64, _: bool) -> u64 { let c = x == 0; let y = if c { x } else { 1 & 2 }; match y { 0 => 1, _ => y } }",
      "pub const C: u64 = { let c = 1u64 == 0; let y = if c { 1u64 } else { 1 & 2 }; match y { 0 | 1 => 1, _ => 2 } };",
      "pub fn f(x: i64) -> i64 { match x { 0 => 1, -0 => 2, _ => 3 } }",
      "pub fn f(x: u64) -> u64 { let y = if true { 1u64 } else { match x { 0 => 1, _ => 2 } }; y }",
      "pub fn f(x: u64) -> u64 { let y = if true { match x { 0 => 1, _ => 2 } } else { 1u64 }; y }"
    ]

    for src <- sources do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, reference} = Rust544Reference.lower(items)
      assert {:ok, ^reference} = Lowerer.lower(items)
      assert {:ok, ^reference} = RustVerified.lower_items(items)
      check_muro_source!(reference)
    end
  end

  test "rejects all 21 review reproducers for dropped live match arms via RustCore preservation" do
    exact_match_544 = [
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { match (if true { x } else { 1 & 2 }) { _ | -1 => 1u64, _ => 2u64 }; 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { match (if true { Some(x) } else { Some(1) }) { Some(_) | None | 0 => 1u64 }; 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { match (x == 0) { _ | 1 => 1u64, _ => 2u64 }; 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { match x { 0 | (1 | 2) => 1u64, 2 => { match (if true { x } else { 1 & 2 }) { _ | -1 => 1u64, _ => 2u64 }; 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, _ => { match (if true { x } else { 1 & 2 }) { _ | -1 => 1u64, _ => 2u64 }; 1u64 } } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => match x { 0 => match (if true { x } else { 1 & 2 }) { _ | -1 => 1u64, _ => 2u64 }, _ => 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { (0 | _) | 1 => 1u64, _ => match (if true { x } else { 1 & 2 }) { _ | -1 => 1u64, _ => 2u64 } }; y }",
      "pub fn f(x: u64) -> u64 { let y = match x { (0 | _) | 1 => 1u64, _ => match (if true { Some(x) } else { Some(1) }) { Some(_) | None | 0 => 1u64 } }; y }",
      "pub fn f(x: u64) -> u64 { let y = match x { (0 | _) | 1 => 1u64, _ => match (x == 0) { _ | 1 => 1u64, _ => 2u64 } }; y }",
      "pub fn f(x: u64) -> u64 { match (match x { (0 | _) | 1 => 1u64, _ => match (if true { x } else { 1 & 2 }) { _ | -1 => 1u64, _ => 2u64 } }) { 0 => 1, _ => 2 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { let () = if true { x } else { 1 & 2 }; 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { let _ = no_such_var; 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { match x { 0 => 1u64 }; 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => match x { 0 => no_such_var, _ => 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => match x { 0 => match x { 0 => 1u64 }, _ => 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { (0 | _) | 1 => 1u64, _ => no_such_var }; y }",
      "pub fn f(x: u64) -> u64 { let y = match x { (0 | _) | 1 => 1u64, _ => match x { 0 => 1u64 } }; y }"
    ]

    for src <- exact_match_544 do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Rust544Reference.lower(items)
      assert {:error, ^msg} = Lowerer.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end

    # Rejected directly by RustCore via pCheckArm preservation
    rust_core_rejected = [
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { let w = (if true { x } else { 1 & 2 }).wrapping_add(1u8); 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64, o: Option<u64>) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => match x { 0 => match o { None => 0, _ => true }, _ => 1u64 }, _ => 1u64 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { (0 | _) | 1 => 1u64, _ => (if true { x } else { 1 & 2 }).wrapping_add(1u8) }; y }"
    ]

    for src <- rust_core_rejected do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, _} = Rust544Reference.lower(items)
      assert {:error, _} = Lowerer.lower(items)
      assert {:ok, {pprog, _}} = RustVerified.adapt_items(items)
      assert contains_pcheck_arm?(pprog)
      assert RustCore.lower_pprog(pprog) == :noTProg
      assert {:error, _} = RustVerified.lower_items(items)
    end

    # Unknown function call inside a dropped live arm is refused at the first-slice boundary
    unknown_fn_src =
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { unknown_fn(x); 1u64 }, _ => 1u64 } }"

    assert {:ok, items} = Parser.parse(unknown_fn_src)
    assert {:error, _} = Rust544Reference.lower(items)
    assert {:error, _} = Lowerer.lower(items)
    assert {:error, msg} = RustVerified.lower_items(items)
    assert msg =~ "unknown_fn"
  end

  test "rejects dropped Option arms, dropped binder mismatches, shadowed None locals, and Option::Some arity" do
    # Rejected by both #544 and rustc
    both_rejected = [
      "pub fn f(x: Option<u64>) -> u64 { match x { (Some(_) | None) | None => 1u64, Some(v) => true } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { (Some(_) | None) | Some(_) => 1u64, None => { no_such_var; 1u64 } } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { (Some(_) | None) | None => 1u64, Some(v) => v.wrapping_add(1u8) } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, k => k.wrapping_add(1u8) } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, k => match k { _ | -1 => 1u64, _ => 2u64 } } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 | _ => { let () = if true { x } else { 1 & 2 }; 1u64 } } }",
      "pub fn f(x: i64) -> i64 { match x { 1 | (2 | -0) => 1i64, 0 => { no_such_var; 1i64 }, _ => 2i64 } }",
      "pub fn f(x: i64) -> i64 { match x { 1 | (2 | -0) => 1i64, 0 => true, _ => 2i64 } }",
      "pub fn f(x: u64) -> Option<u64> { match x { None => None } }",
      "pub fn f(None: u64) -> Option<u64> { None }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Option::Some(1, 2) => 1u64 } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1u64, None => 2u64, Option::Some(1, 2) => 3u64 } }"
    ]

    for src <- both_rejected do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, _} = Rust544Reference.lower(items)
      assert {:error, _} = Lowerer.lower(items)
      assert {:error, _} = RustVerified.lower_items(items)
    end

    # Exact #544 diagnostic parity on shadowed None and Option::Some arity
    exact_nits = [
      "pub fn f(x: u64) -> Option<u64> { match x { None => None } }",
      "pub fn f(None: u64) -> Option<u64> { None }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None | Option::Some(1, 2) => 1u64 } }"
    ]

    for src <- exact_nits do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, msg} = Lowerer.lower(items)
      assert {:error, ^msg} = RustVerified.lower_items(items)
    end

    # Extra Option arms after exhaustive pairs are also checked through RustCore (matching rustc)
    extra_option_arms_rejected = [
      "pub fn f(x: Option<u64>) -> u64 { match x { None => 1u64, _ => 2u64, Some(_) => true } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | None => 1u64, Some(v) => true } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1u64, None => 2u64, _ => { no_such_var; 3u64 } } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1u64, None => 2u64, k => k } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) => 1u64, None => 2u64, Some(0) => true } }",
      "pub fn f(x: Option<u64>) -> u64 { match x { Some(_) | _ => 1u64, None => { let () = x; 2u64 } } }"
    ]

    for src <- extra_option_arms_rejected do
      assert {:ok, items} = Parser.parse(src)
      assert {:error, _} = RustVerified.lower_items(items)
    end
  end

  test "accepts valid nested blocks, lets, matches, and dropped live arms with zero dead code emitted" do
    valid_with_dropped_arms = [
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => { let y = x; y }, _ => 3u64 } }",
      "pub fn f(x: u64) -> u64 { let y = match x { (0 | _) | 1 => 1, 2 => 2, _ => 3u64 }; y }",
      "pub fn f(x: u64) -> u64 { let y = match x { (0 | _) | 1 => 1, 2 => { let c = x == 0; if c { 2 } else { x } }, _ => 3u64 }; y }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, k => k.wrapping_add(1) } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => { return 1u64; }, 2 => { return 2u64; }, _ => { return x; } } }",
      "pub fn f(x: u64) -> u64 { match x { (0 | _) | 1 => 1u64, 2 => match x { (0 | _) | 1 => 2u64, 2 => 3u64, _ => 4u64 }, _ => 5u64 } }",
      "pub fn f(x: u64) -> u64 { let c = x == 0; let y = if c { x } else { 1 & 2 }; match y { (0 | _) | 1 => 1, 2 => y.wrapping_add(1), _ => { let () = (); y } } }",
      "pub fn f(x: i64) -> i64 { match x { 1 | (2 | -0) => 1i64, 0 => x.wrapping_neg(), _ => -1i64 } }",
      "pub fn f(x: u8) -> u8 { match x { (0 | _) | 1 => 1u8, 2 => { let y = if true { x } else { 1 & 2 }; y }, _ => 1u8 } }",
      "pub fn f(x: u32) -> u32 { match x { (0 | _) | 1 => 1u32, k => k.wrapping_add(1) } }",
      "pub fn f(o: Option<u64>) -> u64 { match o { (Some(_) | None) | None => 1u64, Some(v) => v.wrapping_add(1) } }",
      "pub fn f(o: Option<u64>) -> u64 { match o { Some(_) => 1u64, None => 2u64, k => match k { Some(v) => v, None => 0 } } }",
      "pub fn f(o: Option<u64>) -> u64 { let y = match o { None => 1u64, _ => 2u64, Some(v) => 1 }; y }",
      "pub fn f(x: u64) -> u64 { let y = if true { match x { (0 | _) | 1 => 1, 2 => 2, _ => 3 } } else { 4u64 }; y }",
      "pub fn f(x: u64, o: Option<u64>) -> u64 { let y = match o { None => match x { (0 | _) | 1 => 1, 2 => 2, _ => 3 }, Some(_) => 4u64 }; y }",
      "pub const C: u64 = match 1u64 { (0 | _) | 1 => 1u64, 2 => 2u64, _ => 3u64 };"
    ]

    for src <- valid_with_dropped_arms do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, {pprog, _}} = RustVerified.adapt_items(items)
      assert contains_pcheck_arm?(pprog)
      assert {:someTProg, _} = RustCore.lower_pprog(pprog)
      assert {:ok, verified} = RustVerified.lower_items(items)
      check_muro_source!(verified)
    end

    # Previously rejected valid nested matches now stay accepted and byte-identical to #544
    valid_nested_byte_exact = [
      "pub fn f(x: u64) -> u64 { let a = match x { 0 => match x { 0 => 1, _ => 2 }, _ => 3u64 }; a }",
      "pub fn f(x: Option<u64>) -> u64 { let y = match x { None => match 0u64 { 0 => 1, _ => 2 }, Some(v) => v }; y }",
      "pub fn f(x: u64) -> u64 { let a = { let b = { let c = x.wrapping_add(1); c }; b }; match a { 0 => 1, _ => a } }"
    ]

    for src <- valid_nested_byte_exact do
      assert {:ok, items} = Parser.parse(src)
      assert {:ok, reference} = Rust544Reference.lower(items)
      assert {:ok, ^reference} = Lowerer.lower(items)
      assert {:ok, ^reference} = RustVerified.lower_items(items)
      check_muro_source!(reference)
    end
  end

  @tag timeout: 180_000
  test "differential check against #544 and rustc over enumerated nested blocks, lets, and matches" do
    shells = [
      fn body -> "match x { (0 | _) | 1 => 1u64, 2 => #{body}, _ => 1u64 }" end,
      fn body -> "match x { 0 | (1 | 2) => 1u64, 2 => #{body}, _ => 1u64 }" end,
      fn body -> "match x { (0 | _) | 1 => 1u64, _ => #{body} }" end,
      fn body -> "match x { (0 | _) | 1 => 1u64, k => #{body} }" end,
      fn body -> "match x { (0 | _) | 1 => 1, 2 => #{body}, _ => 3u64 }" end,
      fn body -> "match o { (Some(_) | None) | None => 1u64, Some(v) => #{body} }" end,
      fn body -> "match o { (Some(_) | None) | Some(_) => 1u64, None => #{body} }" end,
      fn body -> "match o { None => 1u64, _ => 2u64, Some(v) => #{body} }" end
    ]

    bodies = [
      "1u64",
      "1",
      "x",
      "{ let a = x; a }",
      "{ let () = (); 1u64 }",
      "{ let c = x == 0; if c { x } else { 1 & 2 } }",
      "match x { 0 => 1, _ => 2 }",
      "true",
      "no_such_var",
      "(if true { x } else { 1 & 2 }).wrapping_add(1u8)",
      "match x { 0 => 1u64 }",
      "match (if true { x } else { 1 & 2 }) { _ | -1 => 1u64, _ => 2u64 }",
      "match (if true { Some(x) } else { Some(1) }) { Some(_) | None | 0 => 1u64 }",
      "match (x == 0) { _ | 1 => 1u64, _ => 2u64 }",
      "{ let () = if true { x } else { 1 & 2 }; 1u64 }",
      "{ let w = (if true { x } else { 1 & 2 }).wrapping_add(1u8); 1u64 }",
      "{ let _ = no_such_var; 1u64 }",
      "{ unknown_fn(x); 1u64 }",
      "{ match x { 0 => 1u64 }; 1u64 }",
      "{ match (if true { x } else { 1 & 2 }) { _ | -1 => 1u64, _ => 2u64 }; 1u64 }",
      "{ return 1u64; }",
      "{ return 1u64; 2u64 }",
      "match x { 0 => match o { None => 0, _ => true }, _ => 1u64 }"
    ]

    contexts = [
      fn expr -> "pub fn f(x: u64, o: Option<u64>) -> u64 { #{expr} }" end,
      fn expr -> "pub fn f(x: u64, o: Option<u64>) -> u64 { let y = #{expr}; y }" end,
      fn expr -> "pub fn f(x: u64, o: Option<u64>) -> u64 { #{expr}; x }" end,
      fn expr ->
        "pub fn f(x: u64, o: Option<u64>) -> u64 { match (#{expr}) { 0 => 1, _ => 2 } }"
      end
    ]

    cases =
      for ctx <- contexts, shell <- shells, body <- bodies do
        ctx.(shell.(body))
      end
      |> Enum.uniq()

    assert length(cases) == 736

    results =
      Enum.map(cases, fn src ->
        assert {:ok, items} = Parser.parse(src)
        r544 = Rust544Reference.lower(items)
        rver = RustVerified.lower_items(items)
        {src, elem(r544, 0), elem(rver, 0), rver}
      end)

    ok_both = Enum.filter(results, fn {_, a, b, _} -> a == :ok and b == :ok end)
    err_both = Enum.filter(results, fn {_, a, b, _} -> a == :error and b == :error end)
    ver_ok_544_err = Enum.filter(results, fn {_, a, b, _} -> a == :error and b == :ok end)

    assert length(ok_both) > 150
    assert length(err_both) > 450

    # Every program accepted by RustVerified and rejected by #544 must compile cleanly with rustc.
    if ver_ok_544_err != [] do
      rustc_compiles!(Enum.map(ver_ok_544_err, &elem(&1, 0)))
    end

    # Spot-check lowered Muro terms across accepted cases with Muro.check_file.
    for {_, _, :ok, {:ok, muro_src}} <- Enum.take_every(ok_both ++ ver_ok_544_err, 12) do
      check_muro_source!(muro_src)
    end
  end
end
