defmodule Muro.RealsTest do
  use ExUnit.Case, async: false

  test "std:real-comp.muro checks with zero axiom dependencies" do
    assert Muro.check_file("lib/muro/std/real-comp.muro") == :ok
    assert Muro.Check.axiom_lines() == []
  end

  test "std:real-class.muro checks and reports classical axiom dependencies" do
    assert Muro.check_file("lib/muro/std/real-class.muro") == :ok
    lines = Muro.Check.axiom_lines()
    assert Enum.any?(lines, &String.starts_with?(&1, "irrational_power: depends on "))

    assert Enum.any?(
             lines,
             &(String.starts_with?(&1, "irrational_power:") and &1 =~ "classical.LEM")
           )

    assert Enum.any?(
             lines,
             &(String.starts_with?(&1, "irrational_power:") and &1 =~ "real-class.lub")
           )

    assert Enum.any?(
             lines,
             &(String.starts_with?(&1, "csqrt2_sq:") and &1 =~ "real-class.lub")
           )

    refute Enum.any?(lines, &(&1 =~ "real-class.csqrt2_sq"))

    assert Enum.any?(lines, &(String.starts_with?(&1, "sub-agree:") and &1 =~ "real-class.embed"))

    assert Enum.any?(
             lines,
             &(String.starts_with?(&1, "embedQReal:") and &1 =~ "real-class.embed")
           )
  end

  test "importing std:real-class.muro without mentioning classical entries stays silent" do
    dir = tmp()
    path = Path.join(dir, "silent_reals.muro")

    File.write!(path, """
    import "std:real-class.muro"

    def three : run Real := add (ofDyadic (dyadPos 2 0)) oneR
    """)

    assert Muro.check_file(path) == :ok
    assert Muro.Check.axiom_lines() == []
  end

  test "a run that reaches CReal, lub, embed, or IrrationalPower is refused by the wall" do
    dir = tmp()

    bad_body = Path.join(dir, "bad_body.muro")

    File.write!(bad_body, """
    import "std:real-class.muro"

    def leak : run CReal := czero
    """)

    assert {:error, msg_body} = Muro.check_file(bad_body)
    assert msg_body =~ "leak: a run depends on"
    assert msg_body =~ "real-class.CReal"

    bad_erased = Path.join(dir, "bad_erased.muro")

    File.write!(bad_erased, """
    import "std:real-class.muro"

    def leakErased : run Π (- h : IrrationalPower) → Real :=
      λ (- _ : IrrationalPower) → zeroR
    """)

    assert {:error, msg_erased} = Muro.check_file(bad_erased)
    assert msg_erased =~ "leakErased: a run depends on"
    assert msg_erased =~ "real-class.CReal"

    bad_embed = Path.join(dir, "bad_embed.muro")

    File.write!(bad_embed, """
    import "std:real-class.muro"

    def leakAgree : run Π (+ x : Real) →
        Π (- ag : EqCReal (embed (add x x)) (cadd (embed x) (embed x))) → Real :=
      λ (+ x : Real) →
      λ (- _ : EqCReal (embed (add x x)) (cadd (embed x) (embed x))) →
        add x x
    """)

    assert {:error, msg_embed} = Muro.check_file(bad_embed)
    assert msg_embed =~ "leakAgree: a run depends on"
    assert msg_embed =~ "real-class.embed"
  end

  test "computable Real arithmetic, compare, sqrt, and QReal/QDyad quotients check and run" do
    dir = tmp()
    path = Path.join(dir, "comp_eval.muro")

    File.write!(path, """
    import "std:real-comp.muro"

    def halfR : run Real := ofDyadic (dHalf 1)
    def negThreeQuartersR : run Real := ofDyadic (dyadNeg 3 2)

    def sumSelf : run Real := doubleReal halfR
    def prodSample : run Real := mul (ofDyadic (dyadPos 3 1)) (ofDyadic (dyadNeg 5 2))
    def nineQuartersR : run Real := ofDyadic (dyadPos 9 2)
    def rootNineQuarters : run Real :=
      sqrt nineQuartersR (ofDyadic-nonneg (dyadPos 9 2) tt)

    def cmpNegLt : run Near := compare (dHalf 2) negThreeQuartersR halfR
    def cmpPosGt : run Near := compare (dHalf 2) halfR negThreeQuartersR
    def cmpSelfClose : run Near := compare (dHalf 3) sumSelf oneR

    -- Constructive walled quotient equations on QDyad and QReal (zero axioms).
    def qdyad-ring-check : evidence
        Π (a : QDyad) → Π (b : QDyad) →
        {qdAdd (qdAdd a (qdNeg a)) b ≡ b : (_ : I) → QDyad} :=
      λ (a : QDyad) → λ (b : QDyad) →
        transP QDyad
          (qdAdd (qdAdd a (qdNeg a)) b)
          (qdAdd qdZero b)
          b
          (congP QDyad QDyad (λ (z : QDyad) → qdAdd z b)
            (qdAdd a (qdNeg a)) qdZero
            (transP QDyad (qdAdd a (qdNeg a)) (qdAdd (qdNeg a) a) qdZero
              (qdAdd-comm a (qdNeg a))
              (qdAdd-neg-l a)))
          (qdAdd-zero-l b)
    """)

    assert Muro.check_file(path) == :ok
    assert Muro.Check.axiom_lines() == []

    {:ok, src} = Muro.emit_file(path, Muro.RealsTest.CompEvalMod)
    [{mod, _}] = Code.compile_string(src)

    # doubleReal (1/2) == 1
    sum_self = apply(mod, :sumSelf, [])
    {:dyadic, {:mkInt, sp, sn}, se} = apply(mod, :approxAt, [sum_self, 3])
    assert sp - sn == Bitwise.bsl(1, se)

    # (3/2) * (-5/4) == -15/8
    prod = apply(mod, :prodSample, [])
    {:dyadic, {:mkInt, pp, pn}, pe} = apply(mod, :approxAt, [prod, 3])
    assert pe == 3
    assert pp - pn == -15

    # sqrt(9/4) == 3/2 exactly from index 1 onward
    root_nq = apply(mod, :rootNineQuarters, [])
    {:dyadic, {:mkInt, rp, rn}, re} = apply(mod, :approxAt, [root_nq, 2])
    assert (rp - rn) * 2 == 3 * Bitwise.bsl(1, re)

    assert apply(mod, :cmpNegLt, []) == :lt
    assert apply(mod, :cmpPosGt, []) == :gt
    assert apply(mod, :cmpSelfClose, []) == :close
  end

  test "examples/real_hybrid.muro checks, reports classical evidence, and emits clean runs" do
    assert Muro.check_file("examples/real_hybrid.muro") == :ok
    lines = Muro.Check.axiom_lines()
    assert Enum.any?(lines, &String.starts_with?(&1, "twoPlusOne-agree: depends on "))
    assert Enum.any?(lines, &String.starts_with?(&1, "double-oneR-agree: depends on "))
    assert Enum.any?(lines, &String.starts_with?(&1, "qreal-neg-rootTwo-agree: depends on "))
    assert Enum.any?(lines, &String.starts_with?(&1, "classical-irrational-power: depends on "))

    {:ok, src} = Muro.emit_file("examples/real_hybrid.muro", Muro.RealsTest.HybridEvalMod)
    refute src =~ "CReal"
    refute src =~ "LEM"
    refute src =~ "embed"
    refute src =~ "irrational_power"

    [{mod, _}] = Code.compile_string(src)
    assert apply(mod, :twoPlusOneAt2, []) == {:dyadic, {:mkInt, 3, 0}, 0}
    assert apply(mod, :bracketRootTwo, []) == {:lt, :gt}

    dir = tmp()
    tmp_path = Path.join(dir, "real_hybrid.muro")
    File.cp!("examples/real_hybrid.muro", tmp_path)

    for {backend, res} <- [
          {:python, Muro.emit_python(tmp_path)},
          {:js, Muro.emit_js(tmp_path)},
          {:lean, Muro.emit_lean(tmp_path)},
          {:haskell, Muro.emit_haskell(tmp_path)}
        ] do
      assert {:ok, [_ | _]} = res, "#{backend} failed on real_hybrid.muro: #{inspect(res)}"
    end

    assert {:error, go_err} = Muro.emit_go(tmp_path)
    assert go_err =~ "go: lambda"
  end

  test "existing interval and projection reals examples continue to check unchanged" do
    assert Muro.check_file("examples/real_proj.muro") == :ok
    assert Muro.Check.axiom_lines() == []
    assert Muro.check_file("examples/real_proj_nx.muro") == :ok
    assert Muro.check_file("examples/exact_reals.muro") == :ok
    assert Muro.Check.axiom_lines() == []
    assert Muro.check_file("examples/ramanujan.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    checker = "agda/_build/agree/Main"

    if File.exists?(checker) do
      assert {:ok, text} =
               Muro.Agree.run(
                 checker: checker,
                 paths: [
                   "lib/muro/std/real-comp.muro",
                   "lib/muro/std/real-class.muro",
                   "examples/real_hybrid.muro"
                 ],
                 allow: "scripts/agda-agree/allow.txt"
               )

      assert text =~ "accept lib/muro/std/real-comp.muro\n"
      assert text =~ "not-covered lib/muro/std/real-class.muro axiom\n"
      assert text =~ "not-covered examples/real_hybrid.muro axiom\n"
      assert text =~ "3 books: 1 accept, 0 refuse, 2 not-covered, 0 mismatch, 0 bad\n"
    end
  end

  defp tmp do
    dir =
      Path.join(
        System.tmp_dir!(),
        "muro_reals_test_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf(dir) end)
    dir
  end
end
