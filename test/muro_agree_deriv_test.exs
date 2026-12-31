defmodule Muro.AgreeDerivTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureIO

  alias Muro.Agree.Deriv, as: AgreeDeriv
  alias Muro.{Check, Deriv, Parser}

  test "exhaustive core finite enumeration up to size 4 has exact counts and covers all 12 constructors" do
    core4 = AgreeDeriv.enum_core_finite(4, [:nat, :bit])
    assert length(core4) == 111
    assert Enum.uniq(core4) == core4
    assert Enum.all?(core4, &(Deriv.size(&1) <= 4))

    cases = AgreeDeriv.finite_cases()
    assert length(cases) > 2000

    tags =
      cases
      |> Enum.flat_map(fn {p, _ms} -> proto_tags(p) end)
      |> MapSet.new()

    for tag <- [
          :end,
          :send,
          :recv,
          :dsend,
          :drecv,
          :esend,
          :erecv,
          :isend,
          :irecv,
          :choose,
          :branch,
          :case
        ] do
      assert MapSet.member?(tags, tag), "missing finite constructor #{tag} in enumeration"
    end

    decls = AgreeDeriv.standard_decls()
    answers = Enum.map(cases, fn {p, ms} -> AgreeDeriv.elixir_finite_answer(p, ms, decls) end)
    assert Enum.any?(answers, &String.starts_with?(&1, "ok "))
    assert Enum.any?(answers, &(&1 == "none"))
  end

  test "recursive enumeration covers guarded loops, shadowing, inert slots, and ill-formed terms" do
    cases = AgreeDeriv.recursive_cases()
    assert length(cases) > 1000

    decls = AgreeDeriv.standard_decls()
    answers = Enum.map(cases, fn {s, ms} -> AgreeDeriv.elixir_rec_answer(s, ms, decls) end)

    assert Enum.any?(answers, &String.starts_with?(&1, "ok "))
    assert Enum.any?(answers, &String.starts_with?(&1, "none "))
    assert Enum.any?(answers, &(&1 == "ill-formed"))
    assert Enum.any?(answers, &String.contains?(&1, "s-inert"))
  end

  test "canonical S-expression encodings match the Agda refl examples verbatim" do
    decls = AgreeDeriv.standard_decls()

    win = {:drecv, "w", :nat, {:esend, "d", {:var, "w"}, :end}}

    assert AgreeDeriv.enc_finite_query(
             win,
             [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, :nat, {:nat, 1}}],
             decls
           ) ==
             ~s|(deriv (drecv "w" nat (esend "d" (nvar "w") end)) ((say inn nat 2) (say out nat 1)))|

    assert AgreeDeriv.elixir_finite_answer(win, [{:say, :recv, :nat, {:nat, 2}}], decls) ==
             ~s|ok (esend "d" (nlit 2) end)|

    assert AgreeDeriv.elixir_finite_answer(
             win,
             [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, :nat, {:nat, 1}}],
             decls
           ) == "ok end"

    assert AgreeDeriv.elixir_finite_answer(
             win,
             [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :nat, {:nat, 2}}],
             decls
           ) == "none"

    sized = {:drecv, "n", :nat, {:send, {:vec, :nat, {:var, "n"}}, :end}}

    assert AgreeDeriv.enc_finite_query(
             sized,
             [
               {:say, :recv, :nat, {:nat, 2}},
               {:say, :send, {:vec, :nat, {:lit, 2}}, {:rep, {:nat, 0}}}
             ],
             decls
           ) ==
             ~s|(deriv (drecv "n" nat (send (vec nat (nvar "n")) end)) ((say inn nat 2) (say out (vec nat (nlit 2)) (rep 0))))|

    assert AgreeDeriv.elixir_finite_answer(
             sized,
             [
               {:say, :recv, :nat, {:nat, 2}},
               {:say, :send, {:vec, :nat, {:lit, 2}}, {:rep, {:nat, 0}}}
             ],
             decls
           ) == "ok end"

    evcase =
      {:erecv, "d", {:lit, 1}, {:case, {:name, "d"}, [{"0", :end}, {"1", {:send, :unit, :end}}]}}

    assert AgreeDeriv.enc_finite_query(
             evcase,
             [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :unit, :tt}],
             decls
           ) ==
             ~s|(deriv (erecv "d" (nlit 1) (pcase (byVal "d") (("0" end) ("1" (send unit end))))) ((say inn nat 1) (say out unit tt)))|

    assert AgreeDeriv.elixir_finite_answer(
             evcase,
             [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :unit, :tt}],
             decls
           ) == "ok end"

    idx = {:isend, "b", {:recv, :unit, :end}, {:send, :nat, :end}}

    assert AgreeDeriv.enc_finite_query(idx, [{:say, :send, :bit, :b0}], decls) ==
             ~s|(deriv (isend "b" (recv unit end) (send nat end)) ((say out bit b0)))|

    assert AgreeDeriv.elixir_finite_answer(idx, [{:say, :send, :bit, :b0}], decls) ==
             "ok (recv unit end)"

    pair_rec =
      {:send, {:pair, :nat, :bit}, {:recv, {:rec, [{"x", :nat}, {"y", :bit}]}, :end}}

    pair_rec_moves = [
      {:say, :send, {:pair, :nat, :bit}, {:tup, {:nat, 1}, :b0}},
      {:say, :recv, {:rec, [{"x", :nat}, {"y", :bit}]}, {:rec, [{"x", {:nat, 2}}, {"y", :b1}]}}
    ]

    assert AgreeDeriv.enc_finite_query(pair_rec, pair_rec_moves, decls) ==
             ~s|(deriv (send (pair nat bit) (recv (rec ((field "x" nat) (field "y" bit))) end)) ((say out (pair nat bit) (tup 1 b0)) (say inn (rec ((field "x" nat) (field "y" bit))) (row (2 b1)))))|

    assert AgreeDeriv.elixir_finite_answer(pair_rec, pair_rec_moves, decls) == "ok end"

    req_proto =
      {:drecv, "r", {:dat, "Req", []}, {:case, {:name, "r"}, [{"req", {:send, :unit, :end}}]}}

    req_ok_moves = [
      {:say, :recv, {:dat, "Req", []}, {:con, "req", [{:typed, :nat, {:nat, 1}}]}},
      {:say, :send, :unit, :tt}
    ]

    assert AgreeDeriv.enc_finite_query(req_proto, req_ok_moves, decls) ==
             ~s|(deriv (drecv "r" (dat (decl "Req" 0 ((ctor "req" ((fbound 1))))) ()) (pcase (byVal "r") (("req" (send unit end))))) ((say inn (dat (decl "Req" 0 ((ctor "req" ((fbound 1))))) ()) (con "req" ((arg nat 1)))) (say out unit tt)))|

    assert AgreeDeriv.elixir_finite_answer(req_proto, req_ok_moves, decls) == "ok end"

    req_over_moves = [
      {:say, :recv, {:dat, "Req", []}, {:con, "req", [{:typed, :nat, {:nat, 2}}]}}
    ]

    assert AgreeDeriv.enc_finite_query(req_proto, req_over_moves, decls) ==
             ~s|(deriv (drecv "r" (dat (decl "Req" 0 ((ctor "req" ((fbound 1))))) ()) (pcase (byVal "r") (("req" (send unit end))))) ((say inn (dat (decl "Req" 0 ((ctor "req" ((fbound 1))))) ()) (con "req" ((arg nat 2))))))|

    assert AgreeDeriv.elixir_finite_answer(req_proto, req_over_moves, decls) == "none"

    byrun_proto =
      {:drecv, "b", :bit,
       {:case, {:run, "late", "b", :bit}, [{"b0", :end}, {"b1", {:send, :nat, :end}}]}}

    assert AgreeDeriv.enc_finite_query(byrun_proto, [{:say, :recv, :bit, :b0}], decls) ==
             ~s|(deriv (drecv "b" bit (pcase (byRun "late" "b" bit) (("b0" end) ("b1" (send nat end))))) ((say inn bit b0)))|

    assert AgreeDeriv.elixir_finite_answer(byrun_proto, [{:say, :recv, :bit, :b0}], decls) ==
             ~s|ok (pcase (byRun "late" "b" bit) (("b0" end) ("b1" (send nat end))))|

    bysplit_proto =
      {:erecv, "d", {:lit, 1},
       {:case, {:split, "mix", [{:tag_nat, "d", 1}, {:tag_bit, "b"}], :bit},
        [{"b0", :end}, {"b1", {:send, :nat, :end}}]}}

    assert AgreeDeriv.enc_finite_query(bysplit_proto, [{:say, :recv, :nat, {:nat, 1}}], decls) ==
             ~s|(deriv (erecv "d" (nlit 1) (pcase (bySplit "mix" ((tagNat "d" 1) (tagBit "b")) bit) (("b0" end) ("b1" (send nat end))))) ((say inn nat 1)))|

    assert AgreeDeriv.elixir_finite_answer(bysplit_proto, [{:say, :recv, :nat, {:nat, 1}}], decls) ==
             ~s|ok (pcase (bySplit "mix" ((tagNat "d" 1) (tagBit "b")) bit) (("b0" end) ("b1" (send nat end))))|

    loop_s = {:rec, "X", {:send, :nat, {:svar, "X"}}}

    assert AgreeDeriv.enc_rec_query(
             loop_s,
             [{:say, :send, :nat, {:nat, 0}}, {:say, :send, :nat, {:nat, 1}}],
             decls
           ) ==
             ~s|(deriv-rec (mu "X" (send nat (svar "X"))) ((say out nat 0) (say out nat 1)))|

    assert AgreeDeriv.elixir_rec_answer(
             loop_s,
             [{:say, :send, :nat, {:nat, 0}}, {:say, :send, :nat, {:nat, 1}}],
             decls
           ) == "ok 0 ((s-send nat 0))"

    shadow_s =
      {:rec, "Z",
       {:rec, "Y",
        {:choose, {:recv, :bit, {:svar, "Y"}}, {:rec, "Y", {:send, :nat, {:svar, "Z"}}}}}}

    assert AgreeDeriv.elixir_rec_answer(
             shadow_s,
             [
               {:sel, :send, :b1},
               {:say, :send, :nat, {:nat, 0}},
               {:sel, :send, :b0},
               {:say, :recv, :bit, :b0}
             ],
             decls
           ) == "ok 0 ((s-choose 1 2) (s-recv bit 0) (s-send nat 0))"

    assert AgreeDeriv.elixir_rec_answer({:rec, "X", {:svar, "X"}}, [], decls) == "ill-formed"
    assert AgreeDeriv.elixir_rec_answer({:svar, "X"}, [], decls) == "ill-formed"

    assert AgreeDeriv.elixir_rec_answer(
             {:dsend, "n", :nat, :end},
             [{:say, :send, :nat, {:nat, 0}}],
             decls
           ) ==
             "none (s-inert)"
  end

  test "runner passes against a matching checker binary and detects mismatches and bad lines" do
    dir =
      Path.join(System.tmp_dir!(), "muro-deriv-agree-test-#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)

    try do
      missing = Path.join(dir, "missing")

      assert {:error, "compile the checker with make agda-agree\n"} =
               AgreeDeriv.run(checker: missing)

      decls = AgreeDeriv.standard_decls()

      fin_expected =
        Enum.map(AgreeDeriv.finite_cases(), fn {p, ms} ->
          AgreeDeriv.elixir_finite_answer(p, ms, decls)
        end)

      rec_expected =
        Enum.map(AgreeDeriv.recursive_cases(), fn {s, ms} ->
          AgreeDeriv.elixir_rec_answer(s, ms, decls)
        end)

      fin_file = Path.join(dir, "fin.out")
      rec_file = Path.join(dir, "rec.out")
      File.write!(fin_file, Enum.join(fin_expected, "\n") <> "\n")
      File.write!(rec_file, Enum.join(rec_expected, "\n") <> "\n")

      # Build a stub checker that serves the exact expected responses for
      # --deriv and --deriv-rec based on input line count (matching batch or surface).
      good_bin = write_matching_stub(dir, "good", fin_file, rec_file)
      assert {:ok, report} = AgreeDeriv.run(checker: good_bin)
      assert report =~ "deriv finite:"
      assert report =~ "0 mismatch, 0 bad"
      assert report =~ "deriv recursive:"
      assert report =~ "deriv surface:"
      assert report =~ "protocol derivative checks agree with Agda"

      # Mix task CLI works with --deriv
      parent = self()

      out =
        capture_io(fn ->
          send(parent, {:task, Mix.Tasks.Muro.Agree.run(["--deriv", "--checker", good_bin])})
        end)

      assert_received {:task, :ok}
      assert out =~ "protocol derivative checks agree with Agda"

      # Mismatching stub is caught cleanly
      bad_fin = Path.join(dir, "bad_fin.out")
      File.write!(bad_fin, Enum.join(["none" | tl(fin_expected)], "\n") <> "\n")
      bad_bin = write_matching_stub(dir, "mismatch", bad_fin, rec_file)

      assert {:error, err} = AgreeDeriv.run(checker: bad_bin)
      assert err =~ "finite mismatch #1"
      assert err =~ "elixir: ok end"
      assert err =~ "agda:   none"

      # `bad` response from Agda is caught cleanly
      parse_bad = Path.join(dir, "parse_bad.out")
      File.write!(parse_bad, Enum.join(["bad" | tl(fin_expected)], "\n") <> "\n")
      parse_bad_bin = write_matching_stub(dir, "bad", parse_bad, rec_file)

      assert {:error, err2} = AgreeDeriv.run(checker: parse_bad_bin)
      assert err2 =~ "finite bad #1: bad"
    after
      File.rm_rf!(dir)
    end
  end

  test "mix muro.agree --deriv rejects incompatible flags or positional paths" do
    for args <- [
          ["--deriv", "examples/half_ok.muro"],
          ["--deriv", "--jobs", "2"],
          ["--deriv", "--fuel", "2000"]
        ] do
      assert_raise Mix.Error, ~r/usage: mix muro\.agree \[--checker PATH\]/, fn ->
        Mix.Tasks.Muro.Agree.run(args)
      end
    end
  end

  test "surface books in Muro.Agree.Deriv all parse and match Muro.Deriv verdicts" do
    decls = AgreeDeriv.standard_decls()

    for {proto, moves} <- Enum.take(AgreeDeriv.finite_cases(), 50) do
      assert Deriv.accept?(moves, proto, decls) ==
               String.starts_with?(AgreeDeriv.elixir_finite_answer(proto, moves, decls), "ok ")
    end

    # Check a quick roundtrip through Parser + Check.check_sig
    {:ok, book} =
      Parser.parse("""
      session s := recv (w : Nat) (send (d : Nat) {d ≤ w} end)
      prefix p : s :=
        recv 2
        send 1
      """)

    assert Check.check_sig(book) == :ok
  end

  defp proto_tags(:end), do: [:end]
  defp proto_tags({tag, _, s}) when tag in [:send, :recv], do: [tag | proto_tags(s)]

  defp proto_tags({tag, _, _, s}) when tag in [:dsend, :drecv, :esend, :erecv],
    do: [tag | proto_tags(s)]

  defp proto_tags({tag, _, s, t}) when tag in [:isend, :irecv],
    do: [tag | proto_tags(s) ++ proto_tags(t)]

  defp proto_tags({tag, s, t}) when tag in [:choose, :branch],
    do: [tag | proto_tags(s) ++ proto_tags(t)]

  defp proto_tags({:case, _, arms}),
    do: [:case | Enum.flat_map(arms, fn {_, p} -> proto_tags(p) end)]

  defp write_matching_stub(dir, name, fin_file, rec_file) do
    path = Path.join(dir, name)
    fin_n = fin_file |> File.read!() |> String.split("\n", trim: true) |> length()
    rec_n = rec_file |> File.read!() |> String.split("\n", trim: true) |> length()

    # For the small surface batch (8 finite, 3 recursive), answer the known verdicts.
    surf_fin = Path.join(dir, "surf_fin_#{name}.out")
    surf_rec = Path.join(dir, "surf_rec_#{name}.out")

    File.write!(
      surf_fin,
      Enum.join(
        ["ok end", "none", "ok end", "none", "ok end", "ok end", "ok end", "ok end"],
        "\n"
      ) <>
        "\n"
    )

    File.write!(
      surf_rec,
      Enum.join(["ok 0 ()", "ok 1 ()", "none ()"], "\n") <> "\n"
    )

    File.write!(path, """
    #!/bin/sh
    flag="$1"
    file="$2"
    n=$(wc -l < "$file" | tr -d ' ')
    if [ "$flag" = "--deriv" ]; then
      if [ "$n" = "#{fin_n}" ]; then
        cat #{shell_quote(fin_file)}
      else
        cat #{shell_quote(surf_fin)}
      fi
    elif [ "$flag" = "--deriv-rec" ]; then
      if [ "$n" = "#{rec_n}" ]; then
        cat #{shell_quote(rec_file)}
      else
        cat #{shell_quote(surf_rec)}
      fi
    else
      exit 2
    fi
    """)

    File.chmod!(path, 0o755)
    path
  end

  defp shell_quote(path), do: "'" <> String.replace(path, "'", "'\\''") <> "'"
end
