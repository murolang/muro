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
          ~w(cell-eq strict-cell pred-low tie-eq cmpR-sound enclose-sing round-even round-odd exp-ge-two exp-le-three exp-decided exp-sign half-vs-two-thirds show-seventh sub-tie sub-tie-pick one-tie near-49 sqrt-plus-one sqrt-sand sqrt-width sqrt-shrink loose-drop exp-above refine-below pure-below sqrt-below) do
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
