defmodule Muro.CoreErlangTest do
  use ExUnit.Case, async: true

  # The book is one large mutual check. Under a full parallel suite it
  # exceeds the default 60s case timeout.
  @moduletag timeout: 600_000

  test "core-erlang/book.muro checks with no axioms" do
    assert Muro.check_file("core-erlang/book.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, book} = Muro.Load.file("core-erlang/book.muro")
    names = Enum.map(book, & &1.name)

    for required <- ~w(
          Env env_get
          UOp BOp TOp SExpr LTerm seval slower sinterp bind_cong lower_agrees
          CTerm Mod PAns Msg Mail GStep
          guard_of catch_guard ceval pmatch try_clauses gs_init gs_step gs_cont
          ex_try_fuel_ok ex_rec_is2_ok ex_rec_is3_ok ex_rec_read_ok ex_rec_bad_ok
          frag_pid_ok frag_ref_ok frag_pid_not_tuple_ok ex_pid_case_ok ex_ref_case_ok
          frag_lists_rev_ok frag_lists_mem_ok frag_enum_sum_ok
          frag_enum_sum_bigint_ok frag_bigint_div_ok ex_bigint_guard_ok
          frag_enum_in_ok frag_enum_at3_neg_ok frag_enum_at3_default_ok
          frag_lists_rev_imp2_ok frag_enum_concat_map_imp_ok
          frag_enum_count_struct_ok frag_enum_count_non_atom_struct_ok
          ex_lists_rev_improper_ok ex_enum_sum_ok ex_badstruct_ok
        ) do
      assert required in names, "missing expected declaration #{required}"
    end
  end
end
