defmodule MuroDerivTest do
  use ExUnit.Case, async: true

  alias Muro.{Deriv, Parser}

  @piece_decls %{
    "Piece" => %{np: 0, order: ["chunk", "req"], ctors: %{"chunk" => [], "req" => []}},
    "Empty" => %{np: 0, order: [], ctors: %{}},
    "Maybe" => %{
      np: 1,
      order: ["nothing", "just"],
      ctors: %{"nothing" => [], "just" => [{:par, 0}]}
    },
    "Req" => %{np: 0, order: ["req"], ctors: %{"req" => [{:bnat, 1}]}}
  }

  test "finite derivative matches Muro.Prefix and Muro.Deriv worked protocols" do
    # wire = send nat (recv bit end)
    wire = {:send, :nat, {:recv, :bit, :end}}

    assert {:ok, {:recv, :bit, :end}} = Deriv.delta({:say, :send, :nat, {:nat, 0}}, wire)

    assert {:ok, :end} =
             Deriv.delta_star(
               [{:say, :send, :nat, {:nat, 0}}, {:say, :recv, :bit, :b0}],
               wire
             )

    assert :none =
             Deriv.delta_star(
               [
                 {:say, :send, :nat, {:nat, 0}},
                 {:say, :recv, :bit, :b0},
                 {:say, :send, :unit, :tt}
               ],
               wire
             )

    # sizedProto = drecv "n" nat (send (vec nat (nvar "n")) end)
    sized = {:drecv, "n", :nat, {:send, {:vec, :nat, {:var, "n"}}, :end}}

    assert {:ok, {:send, {:vec, :nat, {:lit, 2}}, :end}} =
             Deriv.delta({:say, :recv, :nat, {:nat, 2}}, sized)

    assert {:ok, :end} =
             Deriv.delta_star(
               [
                 {:say, :recv, :nat, {:nat, 2}},
                 {:say, :send, {:vec, :nat, {:lit, 2}}, {:rep, {:nat, 0}}}
               ],
               sized
             )

    assert :none =
             Deriv.delta_star(
               [
                 {:say, :recv, :nat, {:nat, 1}},
                 {:say, :send, {:vec, :nat, {:lit, 2}}, {:rep, {:nat, 0}}}
               ],
               sized
             )

    # windowProto = drecv "w" nat (esend "d" (nvar "w") end)
    window = {:drecv, "w", :nat, {:esend, "d", {:var, "w"}, :end}}

    assert {:ok, {:esend, "d", {:lit, 2}, :end}} =
             Deriv.delta({:say, :recv, :nat, {:nat, 2}}, window)

    assert {:ok, :end} =
             Deriv.delta_star(
               [{:say, :recv, :nat, {:nat, 2}}, {:say, :send, :nat, {:nat, 1}}],
               window
             )

    assert :none =
             Deriv.delta_star(
               [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :nat, {:nat, 2}}],
               window
             )

    # Free variable evidence bound allows no move
    assert :none = Deriv.delta({:say, :send, :nat, {:nat, 0}}, {:esend, "d", {:var, "w"}, :end})

    assert {:ok, {:esend, "d", {:var, "w"}, :end}} =
             Deriv.delta_star([], {:esend, "d", {:var, "w"}, :end})
  end

  test "finite derivative resolves immediate byVal pcase and rests on byRun, bySplit, or misses" do
    piece_ty = {:dat, "Piece", []}

    case_proto =
      {:drecv, "p", piece_ty,
       {:case, {:name, "p"}, [{"chunk", :end}, {"req", {:send, :bit, :end}}]}}

    assert {:ok, {:send, :bit, :end}} =
             Deriv.delta({:say, :recv, piece_ty, {:con, "req", []}}, case_proto, @piece_decls)

    assert {:ok, :end} =
             Deriv.delta_star(
               [{:say, :recv, piece_ty, {:con, "req", []}}, {:say, :send, :bit, :b1}],
               case_proto,
               @piece_decls
             )

    # Missing arm rests as pcase
    partial = {:drecv, "p", piece_ty, {:case, {:name, "p"}, [{"chunk", :end}]}}

    assert {:ok, {:case, {:name, "p"}, [{"chunk", :end}]}} =
             Deriv.delta({:say, :recv, piece_ty, {:con, "req", []}}, partial, @piece_decls)

    assert :none =
             Deriv.delta_star(
               [{:say, :recv, piece_ty, {:con, "req", []}}, {:say, :send, :bit, :b0}],
               partial,
               @piece_decls
             )

    # Bounded nat pcase (evCaseProto)
    ev_case =
      {:erecv, "d", {:lit, 1}, {:case, {:name, "d"}, [{"0", :end}, {"1", {:send, :unit, :end}}]}}

    assert {:ok, {:send, :unit, :end}} = Deriv.delta({:say, :recv, :nat, {:nat, 1}}, ev_case)

    assert {:ok, :end} =
             Deriv.delta_star(
               [{:say, :recv, :nat, {:nat, 1}}, {:say, :send, :unit, :tt}],
               ev_case
             )

    # Unbounded drecv nat does NOT resolve pcase (valCtor on nat is nothing)
    unbounded_nat_case =
      {:drecv, "n", :nat, {:case, {:name, "n"}, [{"0", {:send, :unit, :end}}]}}

    assert {:ok, {:case, {:name, "n"}, [{"0", {:send, :unit, :end}}]}} =
             Deriv.delta({:say, :recv, :nat, {:nat, 0}}, unbounded_nat_case)

    assert :none =
             Deriv.delta_star(
               [{:say, :recv, :nat, {:nat, 0}}, {:say, :send, :unit, :tt}],
               unbounded_nat_case
             )

    # byRun rests and allows no further move
    run_case =
      {:drecv, "p", piece_ty,
       {:case, {:run, "classify", "p"}, [{"chunk", {:send, :bit, :end}}, {"req", :end}]}}

    assert {:ok, {:case, {:run, "classify", "p"}, _}} =
             Deriv.delta({:say, :recv, piece_ty, {:con, "chunk", []}}, run_case, @piece_decls)

    assert :none =
             Deriv.delta_star(
               [{:say, :recv, piece_ty, {:con, "chunk", []}}, {:say, :send, :bit, :b0}],
               run_case,
               @piece_decls
             )

    # Unknown constructor fails fits
    empty_ty = {:dat, "Empty", []}

    assert :none =
             Deriv.delta(
               {:say, :recv, empty_ty, {:con, "nope", []}},
               {:recv, empty_ty, :end},
               @piece_decls
             )

    # Bounded field on declared data
    req_ty = {:dat, "Req", []}

    assert {:ok, :end} =
             Deriv.delta(
               {:say, :send, req_ty, {:con, "req", [{:nat, 1}]}},
               {:send, req_ty, :end},
               @piece_decls
             )

    assert :none =
             Deriv.delta(
               {:say, :send, req_ty, {:con, "req", [{:nat, 2}]}},
               {:send, req_ty, :end},
               @piece_decls
             )
  end

  test "finite derivative commutes with dual and respects word homomorphism" do
    piece_ty = {:dat, "Piece", []}

    protos = [
      {:send, :nat, {:recv, :bit, :end}},
      {:drecv, "w", :nat, {:esend, "d", {:var, "w"}, :end}},
      {:drecv, "n", :nat, {:send, {:vec, :nat, {:var, "n"}}, :end}},
      {:isend, "b", {:recv, :unit, :end}, {:send, :nat, :end}},
      {:choose, {:send, :unit, :end}, {:branch, :end, {:recv, :nat, :end}}},
      {:drecv, "p", piece_ty,
       {:case, {:name, "p"}, [{"chunk", :end}, {"req", {:send, :bit, :end}}]}}
    ]

    moves = [
      {:say, :send, :nat, {:nat, 0}},
      {:say, :recv, :nat, {:nat, 2}},
      {:say, :send, :nat, {:nat, 1}},
      {:say, :recv, :bit, :b0},
      {:say, :send, :bit, :b1},
      {:say, :send, :unit, :tt},
      {:say, :recv, :unit, :tt},
      {:sel, :send, :b0},
      {:sel, :send, :b1},
      {:sel, :recv, :b0},
      {:sel, :recv, :b1},
      {:say, :send, {:vec, :nat, {:lit, 2}}, {:rep, {:nat, 0}}},
      {:say, :recv, piece_ty, {:con, "req", []}}
    ]

    for s <- protos, m <- moves do
      lhs = Deriv.delta(Deriv.flip(m), Deriv.dual(s), @piece_decls)

      rhs =
        case Deriv.delta(m, s, @piece_decls) do
          {:ok, r} -> {:ok, Deriv.dual(r)}
          :none -> :none
        end

      assert lhs == rhs
    end

    # Word homomorphism δ* (ms1 ++ ms2) S == (δ* ms1 S >>= δ* ms2)
    s = {:drecv, "w", :nat, {:esend, "d", {:var, "w"}, :end}}
    ms1 = [{:say, :recv, :nat, {:nat, 2}}]
    ms2 = [{:say, :send, :nat, {:nat, 1}}]
    assert {:ok, r1} = Deriv.delta_star(ms1, s)
    assert Deriv.delta_star(ms1 ++ ms2, s) == Deriv.delta_star(ms2, r1)

    # positions bound: length(positions S) <= size S
    for s <- protos do
      assert length(Deriv.positions(s)) <= Deriv.size(s)
    end
  end

  test "guarded recursive elaboration and table derivative match Muro.DerivRec worked protocols" do
    # loopS = mu "X" (send nat (svar "X"))
    loop_s = {:rec, "X", {:send, :nat, {:svar, "X"}}}
    assert {:ok, {[{:s_send, :nat, 0}], 0}} = Deriv.load_s(loop_s)
    assert {:ok, {t, i}} = Deriv.load_s(loop_s)
    assert {:ok, 0} = Deriv.delta_rec(t, {:say, :send, :nat, {:nat, 0}}, i)

    assert {:ok, 0} =
             Deriv.delta_rec_star(
               t,
               [{:say, :send, :nat, {:nat, 0}}, {:say, :send, :nat, {:nat, 3}}],
               i
             )

    assert 0 in Deriv.closure_rec(t)
    assert length(Deriv.closure_rec(t)) == length(t)

    # endS = mu "X" (send nat (recv bit end))
    end_s = {:rec, "X", {:send, :nat, {:recv, :bit, :end}}}
    assert {:ok, {[{:s_send, :nat, 1}, {:s_recv, :bit, 2}, :s_end], 0}} = Deriv.load_s(end_s)
    {:ok, {end_t, 0}} = Deriv.load_s(end_s)

    assert {:ok, 2} =
             Deriv.delta_rec_star(
               end_t,
               [{:say, :send, :nat, {:nat, 0}}, {:say, :recv, :bit, :b0}],
               0
             )

    assert :none =
             Deriv.delta_rec_star(
               end_t,
               [
                 {:say, :send, :nat, {:nat, 0}},
                 {:say, :recv, :bit, :b0},
                 {:say, :send, :nat, {:nat, 0}}
               ],
               0
             )

    # chS = mu "X" (choose (send nat (svar "X")) end)
    ch_s = {:rec, "X", {:choose, {:send, :nat, {:svar, "X"}}, :end}}
    assert {:ok, {[{:s_choose, 1, 2}, {:s_send, :nat, 0}, :s_end], 0}} = Deriv.load_s(ch_s)

    # shadowS = mu "Z" (mu "Y" (choose (recv bit (svar "Y")) (mu "Y" (send nat (svar "Z")))))
    shadow_s =
      {:rec, "Z",
       {:rec, "Y",
        {:choose, {:recv, :bit, {:svar, "Y"}}, {:rec, "Y", {:send, :nat, {:svar, "Z"}}}}}}

    assert {:ok, {[{:s_choose, 1, 2}, {:s_recv, :bit, 0}, {:s_send, :nat, 0}], 0}} =
             Deriv.load_s(shadow_s)

    # Unguarded and free variables fail elaboration / load_s
    assert :bad_unguarded = Deriv.elab_c([], {:rec, "X", {:svar, "X"}})
    assert :bad_unguarded = Deriv.elab_c([], {:rec, "X", {:rec, "Y", {:svar, "X"}}})
    assert {:bad_free, "X"} = Deriv.elab_c([], {:svar, "X"})
    assert :none = Deriv.load_s({:rec, "X", {:svar, "X"}})
    assert :none = Deriv.load_s({:svar, "X"})

    # Inert slot for dependent/evidence/indexed/case under DerivRec
    assert {:ok, {[:s_inert], 0}} = Deriv.load_s({:dsend, "n", :nat, :end})
    assert :none = Deriv.delta_rec([:s_inert], {:say, :send, :nat, {:nat, 0}}, 0)

    # Dual table commutes with delta_rec
    {:ok, {st, 0}} = Deriv.load_s(shadow_s)
    dt = Deriv.dual_table(st)

    for m <- [
          {:sel, :send, :b0},
          {:sel, :send, :b1},
          {:say, :recv, :bit, :b0},
          {:say, :send, :nat, {:nat, 0}}
        ],
        idx <- 0..(length(st) - 1) do
      assert Deriv.delta_rec(dt, Deriv.flip(m), idx) == Deriv.delta_rec(st, m, idx)
    end
  end

  test "decls/1 converts parsed book data declarations cleanly" do
    {:ok, book} =
      Parser.parse("""
      data Flag : Type where
        on : Flag
        off : Flag
      """)

    decls = Deriv.decls(book)
    assert Deriv.fits?({:con, "on", []}, {:dat, "Flag", []}, decls)
    assert Deriv.fits?({:var, :off}, {:dat, "Flag", []}, decls)
    refute Deriv.fits?({:con, "nope", []}, {:dat, "Flag", []}, decls)
  end
end
