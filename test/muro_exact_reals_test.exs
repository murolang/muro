defmodule Muro.ExactRealsTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 180_000

  @book "examples/exact_reals.muro"

  test "exact_reals.muro checks, and nothing depends on an axiom" do
    assert Muro.check_file(@book) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, book} = Muro.Load.file(@book)
    refute Enum.any?(book, &(&1[:kind] == :axiom))

    for name <-
          ~w(cell-eq strict-cell pred-low tie-eq cmpR-sound enclose-sing round-even round-odd exp-ge-two exp-le-three exp-decided exp-sign half-vs-two-thirds show-seventh sub-tie sub-tie-pick one-tie near-49 sqrt-plus-one sqrt-sand sqrt-width sqrt-shrink ceil-mul exp-cover exp-loose-ready loose-drop exp-above exp-one-at-0 exp-two-at-0 exp-neg-at-0 exp-one-open exp-two-open exp-neg-open refine-below pure-below sqrt-below) do
      defn = Enum.find(book, &(&1[:name] == name))
      assert defn.mode == :evidence, name
      assert is_map_key(defn, :body), name
      refute defn[:kind] == :axiom, name
    end
  end

  test "the rounding runs evaluate to the checked results" do
    assert {:ok, src} = Muro.emit_file(@book, Muro.ExactRealsRun)
    Code.eval_string(src)
    mod = Module.concat(Muro, "ExactRealsRun")

    assert apply(mod, :divRound, [20, 2]) == 7
    assert apply(mod, :divRound, [3, 1]) == 2
    assert apply(mod, :divRound, [1, 1]) == 0
    assert apply(mod, :formatRounded, [4, 0, 2]) == {:wrote, "2"}
    assert apply(mod, :formatRounded, [4, 0, 0]) == {:wrote, "0"}
    assert apply(mod, :formatRounded, [4, 1, 7]) == {:wrote, "0.7"}
    assert apply(mod, :writeNat, [0, 7]) == :short
    assert apply(mod, :tiePick, [1]) == 2
    assert apply(mod, :refine49, [10]) == {0, 80}
    assert apply(mod, :refine49, [154]) == {49, 49}

    root = {:sqrtE, 2, 0}
    one = {:litE, {:rq, :posS, 1, 0}}
    summed = {:addE, root, one}
    assert apply(mod, :enclose, [root, 0]) == {:iv, {:rq, :posS, 7, 4}, {:rq, :posS, 3, 1}}
    assert apply(mod, :denote, [summed]) == {:rq, :posS, 1, 0}
    assert apply(mod, :enclose, [summed, 0]) == {:iv, {:rq, :posS, 12, 4}, {:rq, :posS, 5, 1}}

    half = {:rq, :posS, 1, 1}
    two_thirds = {:rq, :posS, 2, 2}
    assert apply(mod, :cmpR, [half, two_thirds]) == :lt

    refute src =~ "cell-eq"
    refute src =~ "enclose-sing"
    refute src =~ "exp-ge-two"
    refute src =~ "EvReal"
  end

  # The brackets are the corrected series intervals. The decimal bounds are
  # external: 2718/1000 < e < 2719/1000, 7389/1000 < exp(2) < 7390/1000,
  # and 367/1000 < exp(-1) < 368/1000. The book does not derive those
  # readings. A stored rq posS n d denotes n / (d + 1).
  test "exponential brackets surround the decimal bounds" do
    mod = Module.concat(Muro, "ExactRealsExp#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file(@book, mod)
    Code.eval_string(src)

    assert mod.expCount(0, 1, 1) == 1
    assert mod.expCount(1, 1, 1) == 1
    assert mod.expCount(0, 2, 1) == 2
    assert mod.expCount(1, 2, 1) == 2
    assert mod.expCount(4, 1, 1) == 4
    assert mod.expCount(160, 41, 1) == 160

    one = {:iv, {:rq, :posS, 2, 0}, {:rq, :posS, 3, 0}}
    # 10/2 and 18/2, the rationals 5 and 9.
    two = {:iv, {:rq, :posS, 10, 1}, {:rq, :posS, 18, 1}}
    neg = {:iv, {:rq, :posS, 1, 2}, {:rq, :posS, 1, 1}}

    assert mod.expAt(0, 1, 1) == one
    assert mod.expAt(1, 1, 1) == one
    assert mod.expAt(0, 2, 1) == two
    assert mod.expAt(1, 2, 1) == two

    neg_one = {:rq, :negS, 1, 0}
    assert mod.expRq(0, neg_one) == neg
    assert mod.expRq(1, neg_one) == neg

    exp_one = {:expE, {:litE, {:rq, :posS, 1, 0}}}
    exp_two = {:expE, {:litE, {:rq, :posS, 2, 0}}}
    exp_neg = {:expE, {:litE, neg_one}}
    assert mod.enclose(exp_one, 0) == one
    assert mod.enclose(exp_one, 1) == one
    assert mod.enclose(exp_two, 0) == two
    assert mod.enclose(exp_two, 1) == two
    assert mod.enclose(exp_neg, 0) == neg
    assert mod.enclose(exp_neg, 1) == neg

    assert rq_lt?(2, 0, 2718, 999)
    assert rq_lt?(2719, 999, 3, 0)
    assert rq_lt?(10, 1, 7389, 999)
    assert rq_lt?(7390, 999, 18, 1)
    assert rq_lt?(1, 2, 367, 999)
    assert rq_lt?(368, 999, 1, 1)

    e_lo = {:pt, {:rq, :posS, 2718, 999}}
    exp2_lo = {:pt, {:rq, :posS, 7389, 999}}
    # 2/5 sits between exp(-1) and the old low end 1/2.
    neg_mid = {:pt, {:rq, :posS, 2, 4}}
    assert mod.finishCmp(one, e_lo) == :unknownS
    assert mod.finishCmp(two, exp2_lo) == :unknownS
    assert mod.finishCmp(neg, neg_mid) == :unknownS
    assert mod.finishCmp(two, {:pt, {:rq, :posS, 10, 0}}) == :belowS
    assert mod.finishCmp(neg, {:pt, {:rq, :posS, 1, 4}}) == :aboveS

    refute src =~ "exp-cover"
    refute src =~ "exp-loose-ready"
  end

  # n1 / (d1 + 1) < n2 / (d2 + 1).
  defp rq_lt?(n1, d1, n2, d2) do
    n1 * (d2 + 1) < n2 * (d1 + 1)
  end

  test "a run that uses an EvReal argument is refused" do
    assert {:error, msg} =
             check("""
             def badArg : run Π (r : EvReal) → Nat :=
               λ (r : EvReal) → r
             """)

    assert msg =~ "no promotion: variable has a spec type"
  end

  test "a run whose result is an identity is refused" do
    assert {:error, msg} =
             check("""
             def badRes : run {0 ≡ 0 : Nat} := refl
             """)

    assert msg =~ "badRes type: no promotion: a run definition has a spec type"
  end

  defp check(src) do
    dir = Path.join(System.tmp_dir!(), "muro-exact-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf(dir) end)
    path = Path.join(dir, "case.muro")
    book = Path.expand(@book)
    File.write!(path, "import \"#{book}\"\n\n" <> src)
    Muro.check_file(path)
  end
end
