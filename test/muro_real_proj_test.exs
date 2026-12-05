defmodule Muro.RealProjTest do
  use ExUnit.Case, async: false

  @book "examples/real_proj.muro"
  @nx "examples/real_proj_nx.muro"

  test "real_proj.muro checks, and nothing depends on an axiom" do
    assert Muro.check_file(@book) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, book} = Muro.Load.file(@book)
    tri = Enum.find(book, &(&1[:name] == "triBound"))
    assert tri.mode == :evidence
    assert is_map_key(tri, :body)
    refute tri[:kind] == :axiom
    refute Enum.any?(book, &(&1[:kind] == :axiom))
  end

  test "the residual is the float, and the evidence is erased" do
    assert {:ok, src} = Muro.emit_file(@book, Muro.RealProjHold)
    assert src =~ ~r/def hold\(x(\d+)\) do\n\s+x\1\n/
    refute src =~ ~r/def hold\([^)]*,/
    refute_evidence(src)
    refute src =~ "Nx."

    Code.eval_string(src)
    assert apply(Module.concat(Muro, "RealProjHold"), :hold, [:sample]) == :sample
  end

  test "real_proj_nx.muro checks and emits Nx.add" do
    assert Muro.check_file(@nx) == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, src} = Muro.emit_file(@nx, Muro.RealProjAdd)
    assert src =~ "def addF("
    assert src =~ "Nx.add"
    refute_evidence(src)
  end

  test "a run that uses an EvReal argument is refused" do
    assert {:error, msg} =
             check("""
             def badArg : run Π (r : EvReal) → Nat :=
               λ (r : EvReal) → r
             """)

    assert msg =~ "no promotion: variable has a spec type"
  end

  test "a run whose result is EvReal is refused" do
    assert {:error, msg} =
             check("""
             def badRes : run EvReal := asReal
             """)

    assert msg =~ "badRes type: no promotion: a run definition has a spec type"
  end

  test "a field of EvReal is refused when a run uses it" do
    assert {:error, msg} =
             check("""
             data Box : Type where
               mk : EvReal → Box

             def badField : run Π (b : Box) → Nat :=
               λ (b : Box) →
                 match b motive (λ _ → Nat)
                   | mk r => r
             """)

    assert msg =~ "no promotion: variable has a spec type"
  end

  test "a session payload of EvReal is refused" do
    assert {:error, msg} =
             check("""
             session carrier := send EvReal end
             """)

    assert msg =~ "ill-formed payload"
  end

  test "EvReal is accepted as evidence and as an erased run argument" do
    assert :ok =
             check("""
             def again : evidence EvReal := asReal

             def kept : run Π (- r : EvReal) → Nat :=
               λ (- r : EvReal) → 0
             """)
  end

  test "an unused live EvReal parameter is accepted" do
    assert :ok =
             check("""
             def idle : run Π (r : EvReal) → Nat :=
               λ (r : EvReal) → 0
             """)
  end

  defp check(src) do
    dir = Path.join(System.tmp_dir!(), "muro-real-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf(dir) end)
    path = Path.join(dir, "case.muro")
    book = Path.expand(@book)
    File.write!(path, "import \"#{book}\"\n\n" <> src)
    Muro.check_file(path)
  end

  defp refute_evidence(src) do
    for name <- ~w(EvReal dyad proj_ok approx Near triBound AbsLe Cauchy powHalf) do
      refute src =~ name, name
    end
  end
end
