defmodule Muro.TowerMigrateTest do
  use ExUnit.Case, async: true

  alias Muro.IR.Session.Migrate

  # Executable Elixir mirror of `agda/Muro/Tower/Migrate/VM.agda`
  # (`BTm`, `CBVSys`, `CEKSys`, and two-phase `SubstZipSys`).
  defmodule CBVRefVM do
    @moduledoc false

    def nat_tm(0), do: :bze
    def nat_tm(k) when is_integer(k) and k > 0, do: {:bsu, nat_tm(k - 1)}

    def tm_to_nat(:bze), do: {:ok, 0}

    def tm_to_nat({:bsu, inner}) do
      with {:ok, k} <- tm_to_nat(inner), do: {:ok, k + 1}
    end

    def tm_to_nat(_), do: :error

    def val?({:blam, _}), do: true
    def val?(t), do: match?({:ok, _}, tm_to_nat(t))

    def bren(rho, {:bvar, x}), do: {:bvar, rho.(x)}
    def bren(rho, {:blam, b}), do: {:blam, bren(lift_ren(rho), b)}
    def bren(rho, {:bapp, f, a}), do: {:bapp, bren(rho, f), bren(rho, a)}
    def bren(_rho, :bze), do: :bze
    def bren(rho, {:bsu, t}), do: {:bsu, bren(rho, t)}
    def bren(rho, {:bwrite, t}), do: {:bwrite, bren(rho, t)}

    defp lift_ren(rho) do
      fn
        0 -> 0
        x when x > 0 -> rho.(x - 1) + 1
      end
    end

    def bwk(t), do: bren(&(&1 + 1), t)

    def bsub(sigma, {:bvar, x}), do: sigma.(x)
    def bsub(sigma, {:blam, b}), do: {:blam, bsub(lift_sub(sigma), b)}
    def bsub(sigma, {:bapp, f, a}), do: {:bapp, bsub(sigma, f), bsub(sigma, a)}
    def bsub(_sigma, :bze), do: :bze
    def bsub(sigma, {:bsu, t}), do: {:bsu, bsub(sigma, t)}
    def bsub(sigma, {:bwrite, t}), do: {:bwrite, bsub(sigma, t)}

    defp lift_sub(sigma) do
      fn
        0 -> {:bvar, 0}
        x when x > 0 -> bwk(sigma.(x - 1))
      end
    end

    def binst(body, u) do
      bsub(
        fn
          0 -> u
          x when x > 0 -> {:bvar, x - 1}
        end,
        body
      )
    end

    # Small-step CBV semantics (`CBVSys`).
    def cbv_step({{:bapp, {:blam, body}, v}, cap}) do
      if val?(v) do
        {:ok, {binst(body, v), cap}}
      else
        case cbv_step({v, cap}) do
          {:ok, {v2, cap2}} -> {:ok, {{:bapp, {:blam, body}, v2}, cap2}}
          :stuck -> :stuck
        end
      end
    end

    def cbv_step({{:bapp, f, a}, cap}) do
      if val?(f) do
        case cbv_step({a, cap}) do
          {:ok, {a2, cap2}} -> {:ok, {{:bapp, f, a2}, cap2}}
          :stuck -> :stuck
        end
      else
        case cbv_step({f, cap}) do
          {:ok, {f2, cap2}} -> {:ok, {{:bapp, f2, a}, cap2}}
          :stuck -> :stuck
        end
      end
    end

    def cbv_step({{:bsu, t}, cap}) do
      case cbv_step({t, cap}) do
        {:ok, {t2, cap2}} -> {:ok, {{:bsu, t2}, cap2}}
        :stuck -> :stuck
      end
    end

    def cbv_step({{:bwrite, t}, cap}) do
      case tm_to_nat(t) do
        {:ok, k} when cap == :avail ->
          {:ok, {{:bsu, t}, {:spent, k}}}

        {:ok, _k} ->
          :stuck

        :error ->
          case cbv_step({t, cap}) do
            {:ok, {t2, cap2}} -> {:ok, {{:bwrite, t2}, cap2}}
            :stuck -> :stuck
          end
      end
    end

    def cbv_step(_), do: :stuck

    # `CEKSys` (closures, lexical environments, and frames).
    def cek_init(t, cap \\ :avail), do: {:cek_eval, t, [], [], cap}

    def reify_cval({:cv_nat, k}), do: nat_tm(k)

    def reify_cval({:cv_clos, body, env}) do
      {:blam, bsub(lift_sub(reify_env(env)), body)}
    end

    def reify_env(env) do
      fn x -> reify_cval(Enum.fetch!(env, x)) end
    end

    def reify_term(t, env), do: bsub(reify_env(env), t)

    def plug_kont([], t), do: t
    def plug_kont([{:f_app_l, a, env} | k], t), do: plug_kont(k, {:bapp, t, reify_term(a, env)})
    def plug_kont([{:f_app_r, vf} | k], t), do: plug_kont(k, {:bapp, reify_cval(vf), t})
    def plug_kont([:f_su | k], t), do: plug_kont(k, {:bsu, t})
    def plug_kont([:f_write | k], t), do: plug_kont(k, {:bwrite, t})

    def reify_cek({:cek_eval, t, env, k, cap}), do: {plug_kont(k, reify_term(t, env)), cap}
    def reify_cek({:cek_ret, v, k, cap}), do: {plug_kont(k, reify_cval(v)), cap}

    def cek_step({:cek_eval, {:bvar, x}, env, k, cap}),
      do: {:admin, {:cek_ret, Enum.fetch!(env, x), k, cap}}

    def cek_step({:cek_eval, :bze, _env, k, cap}),
      do: {:admin, {:cek_ret, {:cv_nat, 0}, k, cap}}

    def cek_step({:cek_eval, {:blam, body}, env, k, cap}),
      do: {:admin, {:cek_ret, {:cv_clos, body, env}, k, cap}}

    def cek_step({:cek_eval, {:bsu, t}, env, k, cap}),
      do: {:admin, {:cek_eval, t, env, [:f_su | k], cap}}

    def cek_step({:cek_eval, {:bwrite, t}, env, k, cap}),
      do: {:admin, {:cek_eval, t, env, [:f_write | k], cap}}

    def cek_step({:cek_eval, {:bapp, f, a}, env, k, cap}),
      do: {:admin, {:cek_eval, f, env, [{:f_app_l, a, env} | k], cap}}

    def cek_step({:cek_ret, vf, [{:f_app_l, a, env} | k], cap}),
      do: {:admin, {:cek_eval, a, env, [{:f_app_r, vf} | k], cap}}

    def cek_step({:cek_ret, {:cv_nat, n}, [:f_su | k], cap}),
      do: {:admin, {:cek_ret, {:cv_nat, n + 1}, k, cap}}

    def cek_step({:cek_ret, v_arg, [{:f_app_r, {:cv_clos, body, cenv}} | k], cap}),
      do: {:prog, {:cek_eval, body, [v_arg | cenv], k, cap}}

    def cek_step({:cek_ret, {:cv_nat, n}, [:f_write | k], :avail}),
      do: {:prog, {:cek_ret, {:cv_nat, n + 1}, k, {:spent, n}}}

    def cek_step(_), do: :focused_halt

    def cek_focus(s, steps \\ 0) do
      case cek_step(s) do
        {:admin, s2} -> cek_focus(s2, steps + 1)
        _ -> {s, steps}
      end
    end

    def cek_run_all(s, max \\ 500)
    def cek_run_all(s, 0), do: {:out_of_fuel, s}

    def cek_run_all(s, fuel) do
      case cek_step(s) do
        {:admin, s2} -> cek_run_all(s2, fuel - 1)
        {:prog, s2} -> cek_run_all(s2, fuel - 1)
        :focused_halt -> s
      end
    end

    # `SubstZipSys` (closed-term zipper, `binst`, and two-phase latches).
    def zv_to_tm({:zv_nat, k}), do: nat_tm(k)
    def zv_to_tm({:zv_lam, body}), do: {:blam, body}

    def plug_zip([], t), do: t
    def plug_zip([{:zf_app_l, a} | z], t), do: plug_zip(z, {:bapp, t, a})
    def plug_zip([{:zf_app_r, vf} | z], t), do: plug_zip(z, {:bapp, zv_to_tm(vf), t})
    def plug_zip([:zf_su | z], t), do: plug_zip(z, {:bsu, t})
    def plug_zip([:zf_write | z], t), do: plug_zip(z, {:bwrite, t})

    def reify_sz({:sz_eval, t, z, cap}), do: {plug_zip(z, t), cap}
    def reify_sz({:sz_ret, v, z, cap}), do: {plug_zip(z, zv_to_tm(v)), cap}

    def reify_sz({:sz_beta_latch, body, v_arg, z, cap}),
      do: {plug_zip(z, binst(body, zv_to_tm(v_arg))), cap}

    def reify_sz({:sz_write_latch, k, z}),
      do: {plug_zip(z, nat_tm(k + 1)), {:spent, k}}

    def sz_step({:sz_eval, :bze, z, cap}), do: {:admin, {:sz_ret, {:zv_nat, 0}, z, cap}}

    def sz_step({:sz_eval, {:blam, body}, z, cap}),
      do: {:admin, {:sz_ret, {:zv_lam, body}, z, cap}}

    def sz_step({:sz_eval, {:bsu, t}, z, cap}),
      do: {:admin, {:sz_eval, t, [:zf_su | z], cap}}

    def sz_step({:sz_eval, {:bwrite, t}, z, cap}),
      do: {:admin, {:sz_eval, t, [:zf_write | z], cap}}

    def sz_step({:sz_eval, {:bapp, f, a}, z, cap}),
      do: {:admin, {:sz_eval, f, [{:zf_app_l, a} | z], cap}}

    def sz_step({:sz_ret, vf, [{:zf_app_l, a} | z], cap}),
      do: {:admin, {:sz_eval, a, [{:zf_app_r, vf} | z], cap}}

    def sz_step({:sz_ret, {:zv_nat, n}, [:zf_su | z], cap}),
      do: {:admin, {:sz_ret, {:zv_nat, n + 1}, z, cap}}

    def sz_step({:sz_beta_latch, body, v_arg, z, cap}),
      do: {:admin, {:sz_eval, binst(body, zv_to_tm(v_arg)), z, cap}}

    def sz_step({:sz_write_latch, k, z}),
      do: {:admin, {:sz_ret, {:zv_nat, k + 1}, z, {:spent, k}}}

    def sz_step({:sz_ret, v_arg, [{:zf_app_r, {:zv_lam, body}} | z], cap}),
      do: {:prog, {:sz_beta_latch, body, v_arg, z, cap}}

    def sz_step({:sz_ret, {:zv_nat, k}, [:zf_write | z], :avail}),
      do: {:prog, {:sz_write_latch, k, z}}

    def sz_step(_), do: :focused_halt

    def sz_focus(s, steps \\ 0) do
      case sz_step(s) do
        {:admin, s2} -> sz_focus(s2, steps + 1)
        _ -> {s, steps}
      end
    end

    def sz_enter({t, cap}) do
      {focused, _} = sz_focus({:sz_eval, t, [], cap})
      focused
    end

    def cek_enter({t, cap}) do
      {focused, _} = cek_focus(cek_init(t, cap))
      focused
    end

    def sz_run_all(s, max \\ 500)
    def sz_run_all(s, 0), do: {:out_of_fuel, s}

    def sz_run_all(s, fuel) do
      case sz_step(s) do
        {:admin, s2} -> sz_run_all(s2, fuel - 1)
        {:prog, s2} -> sz_run_all(s2, fuel - 1)
        :focused_halt -> s
      end
    end

    def migrate_cek_to_sz(cek_state) do
      {cek_safe, rec_len} = cek_focus(cek_state)
      abs_state = reify_cek(cek_safe)
      sz_safe = sz_enter(abs_state)
      %{cek_safe: cek_safe, rec_len: rec_len, abs_state: abs_state, sz_safe: sz_safe}
    end

    def migrate_sz_to_cek(sz_state) do
      {sz_safe, rec_len} = sz_focus(sz_state)
      abs_state = reify_sz(sz_safe)
      cek_safe = cek_enter(abs_state)
      %{sz_safe: sz_safe, rec_len: rec_len, abs_state: abs_state, cek_safe: cek_safe}
    end
  end

  test "agrees with Muro.Tower.Migrate.VM ex-vm-mid-app and ex-vm-roundtrip" do
    inner_lam = {:blam, {:bsu, {:bvar, 0}}}
    outer_body = {:bapp, inner_lam, {:bvar, 0}}
    prog1 = {:bapp, {:blam, outer_body}, {:bwrite, {:bsu, :bze}}}

    start1 = CBVRefVM.cek_enter({prog1, :avail})

    assert start1 ==
             {:cek_ret, {:cv_nat, 1}, [:f_write, {:f_app_r, {:cv_clos, outer_body, []}}], :avail}

    # Step `csWrite`, `csBeta`, and `csAppPushL` into an administrative mid-application state.
    {:prog, s1} = CBVRefVM.cek_step(start1)
    {:prog, s2} = CBVRefVM.cek_step(s1)
    {:admin, interrupted_cek} = CBVRefVM.cek_step(s2)

    assert interrupted_cek ==
             {:cek_eval, inner_lam, [{:cv_nat, 2}], [{:f_app_l, {:bvar, 0}, [{:cv_nat, 2}]}],
              {:spent, 1}}

    # `exMig₁`: 3 administrative recovery steps, environment eliminated on `SubstZipSys`.
    mig = CBVRefVM.migrate_cek_to_sz(interrupted_cek)
    assert mig.rec_len == 3

    assert mig.sz_safe ==
             {:sz_ret, {:zv_nat, 2}, [{:zf_app_r, {:zv_lam, {:bsu, {:bvar, 0}}}}], {:spent, 1}}

    assert mig.abs_state == {{:bapp, inner_lam, CBVRefVM.nat_tm(2)}, {:spent, 1}}

    final_sz = CBVRefVM.sz_run_all(mig.sz_safe)
    assert final_sz == {:sz_ret, {:zv_nat, 3}, [], {:spent, 1}}
    assert CBVRefVM.reify_sz(final_sz) == {CBVRefVM.nat_tm(3), {:spent, 1}}

    # 3-hop `ex-vm-roundtrip` (`CEKSys -> SubstZipSys -> CEKSys`) on `exRoundProg`:
    round_prog = {:bapp, inner_lam, prog1}
    r_start = CBVRefVM.cek_enter({round_prog, :avail})

    {:prog, rs1} = CBVRefVM.cek_step(r_start)
    {:prog, rs2} = CBVRefVM.cek_step(rs1)
    {:admin, r_mid_cek} = CBVRefVM.cek_step(rs2)

    r_to_sz = CBVRefVM.migrate_cek_to_sz(r_mid_cek)
    assert r_to_sz.rec_len == 3

    assert r_to_sz.sz_safe ==
             {:sz_ret, {:zv_nat, 2},
              [
                {:zf_app_r, {:zv_lam, {:bsu, {:bvar, 0}}}},
                {:zf_app_r, {:zv_lam, {:bsu, {:bvar, 0}}}}
              ], {:spent, 1}}

    {:prog, r_mid_latch_sz} = CBVRefVM.sz_step(r_to_sz.sz_safe)

    assert r_mid_latch_sz ==
             {:sz_beta_latch, {:bsu, {:bvar, 0}}, {:zv_nat, 2},
              [{:zf_app_r, {:zv_lam, {:bsu, {:bvar, 0}}}}], {:spent, 1}}

    back_to_cek = CBVRefVM.migrate_sz_to_cek(r_mid_latch_sz)

    assert back_to_cek.cek_safe ==
             {:cek_ret, {:cv_nat, 3}, [{:f_app_r, {:cv_clos, {:bsu, {:bvar, 0}}, []}}],
              {:spent, 1}}

    # Concrete post-return steps on `CEKSys`: `csBeta`, `csSuPush`, `csVar`, `csSuPop`.
    {:prog, c1} = CBVRefVM.cek_step(back_to_cek.cek_safe)
    {:admin, c2} = CBVRefVM.cek_step(c1)
    {:admin, c3} = CBVRefVM.cek_step(c2)
    {:admin, final_cek} = CBVRefVM.cek_step(c3)

    assert final_cek == {:cek_ret, {:cv_nat, 4}, [], {:spent, 1}}
    assert CBVRefVM.reify_cek(final_cek) == {CBVRefVM.nat_tm(4), {:spent, 1}}
  end

  test "agrees with Muro.Tower.Migrate.VM ex-vm-cap-stays-spent and second-write refusal" do
    double_write = {:bapp, {:blam, {:bwrite, {:bvar, 0}}}, {:bwrite, {:bsu, :bze}}}
    start2 = CBVRefVM.cek_enter({double_write, :avail})

    {:prog, s1} = CBVRefVM.cek_step(start2)
    {:prog, s2} = CBVRefVM.cek_step(s1)
    {:admin, interrupted_cek2} = CBVRefVM.cek_step(s2)

    assert interrupted_cek2 ==
             {:cek_eval, {:bvar, 0}, [{:cv_nat, 2}], [:f_write], {:spent, 1}}

    mig2 = CBVRefVM.migrate_cek_to_sz(interrupted_cek2)
    assert mig2.rec_len == 1
    assert mig2.sz_safe == {:sz_ret, {:zv_nat, 2}, [:zf_write], {:spent, 1}}

    # Second `bwrite` cannot step after migration (`ex-vm-second-write-stuck`).
    assert CBVRefVM.sz_step(mig2.sz_safe) == :focused_halt

    # `UnfaithfulSeedCounterexample`: resetting `:spent` to `:avail` allows a second write.
    {abs_tm, {:spent, 1}} = mig2.abs_state
    unfaithful_sz = CBVRefVM.sz_enter({abs_tm, :avail})
    assert {:prog, {:sz_write_latch, 2, []}} = CBVRefVM.sz_step(unfaithful_sz)
  end

  test "interrupting CEKSys at every micro-step and migrating to SubstZipSys preserves the outcome" do
    fn_f = {:blam, {:bsu, {:bsu, {:bvar, 0}}}}
    outer = {:blam, {:blam, {:bapp, {:bvar, 1}, {:bsu, {:bvar, 0}}}}}
    prog = {:bapp, {:bapp, outer, fn_f}, {:bwrite, CBVRefVM.nat_tm(2)}}

    expected_final = {CBVRefVM.nat_tm(6), {:spent, 2}}

    assert CBVRefVM.reify_cek(CBVRefVM.cek_run_all(CBVRefVM.cek_init(prog))) ==
             expected_final

    trace = collect_cek_trace(CBVRefVM.cek_init(prog), [])
    assert length(trace) > 15

    for cek_mid <- trace do
      mig = CBVRefVM.migrate_cek_to_sz(cek_mid)
      sz_end = CBVRefVM.sz_run_all(mig.sz_safe)
      assert CBVRefVM.reify_sz(sz_end) == expected_final
    end
  end

  defp collect_cek_trace(s, acc) do
    acc = [s | acc]

    case CBVRefVM.cek_step(s) do
      {:admin, s2} -> collect_cek_trace(s2, acc)
      {:prog, s2} -> collect_cek_trace(s2, acc)
      :focused_halt -> Enum.reverse(acc)
    end
  end

  defp compile_emitted!(path, mod_name) do
    {:ok, src} = Muro.emit_file(path, mod_name)
    compiled = Code.compile_string(src)
    assert Enum.any?(compiled, fn {m, _} -> m == mod_name end)

    on_exit(fn ->
      Enum.each(compiled, fn {m, _} ->
        :code.purge(m)
        :code.delete(m)
      end)
    end)

    mod_name
  end

  test "migrates emitted Elixir session across :elixir, mid-latch :micro, and :machine (examples/prefix.muro)" do
    path = "examples/prefix.muro"
    mod = compile_emitted!(path, Muro.TestMigratePrefixMod)
    conn_mod = Module.concat(mod, Conn)

    assert {:ok, world} = Migrate.prepare_file(path)

    fsm0 = conn_mod.init()
    assert {:ok, fsm1} = conn_mod.send(fsm0, {:pick, :b0})
    assert {:ok, fsm2} = conn_mod.recv(fsm1, :"piece-req")
    assert conn_mod.expected(fsm2) == {:send, {:data, "Reply", []}}

    # Migrate `:elixir` state to two-phase `:micro` and pause at `:latch` on `send reply-ok`.
    assert {:ok, micro2, cp1} = Migrate.migrate(world, "conn", fsm2, :micro)
    assert cp1.recovery_steps == 0
    assert cp1.done == false
    assert {:ok, micro_latched} = Migrate.fetch_micro(world, micro2, :send, :"reply-ok")
    assert {:latch, _, _, {:send, :"reply-ok"}} = micro_latched.phase

    # Migrate mid-latch `:micro` to `:machine`; `observe_micro` commits the latch in 1 step.
    assert {:ok, mach3, cp2} = Migrate.migrate(world, "conn", micro_latched, :machine)
    assert cp2.recovery_steps == 1
    assert Migrate.expected_machine(world, mach3) == {:send_pick, [:b0, :b1]}

    # Take the cross-session jump arm (`choose` right into `session ack := send Bit end`).
    assert {:ok, mach4} = Migrate.step_machine(world, mach3, :send, {:pick, :b1})
    assert Migrate.expected_machine(world, mach4) == {:send, :bit}

    # Migrate `:machine` state back into the emitted Elixir `:elixir` module and finish.
    assert {:ok, fsm4, cp3} = Migrate.migrate(world, "conn", mach4, :elixir)
    assert cp3.recovery_steps == 0
    assert conn_mod.expected(fsm4) == {:send, :bit}
    refute conn_mod.done?(fsm4)

    assert {:ok, fsm5} = conn_mod.send(fsm4, :b0)
    assert conn_mod.done?(fsm5)

    assert {:ok, cp_done} = Migrate.checkpoint(world, "conn", fsm5)
    assert cp_done.done == true
    assert {:ok, mach_done} = Migrate.resume(world, cp_done, :machine)
    assert Migrate.done_machine?(mach_done)
  end

  test "preserves dependent Vec lengths, evidence bounds, and one-shot step progression across migration" do
    src = """
    data Ticket : Type where
      ticket : Ticket

    session %1 one-shot-report (limit : Nat) :=
      send Ticket
        (recv (n : Nat) {n <= limit}
          (send (Vec Bit limit) end))
    """

    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_dep_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert Muro.check_file(tmp) == :ok
    mod = compile_emitted!(tmp, Muro.TestMigrateDepMod)
    sess_mod = Module.concat(mod, OneShotReport)
    assert {:ok, world} = Migrate.prepare_file(tmp)

    st0 = sess_mod.init(2)
    assert {:ok, st1} = sess_mod.send(st0, :ticket)

    assert {:ok, mach1, cp1} = Migrate.migrate(world, "one-shot-report", st1, :machine)
    assert cp1.env == %{"limit" => 2}

    assert {:error, {:unexpected, _, {:recv, {:nat_at_most, 2}}, :ticket}} =
             Migrate.step_machine(world, mach1, :send, :ticket)

    assert {:error, {:unexpected, _, {:recv, {:nat_at_most, 2}}, 3}} =
             Migrate.step_machine(world, mach1, :recv, 3)

    assert {:ok, mach2} = Migrate.step_machine(world, mach1, :recv, 2)

    assert {:ok, fsm2, cp2} = Migrate.migrate(world, "one-shot-report", mach2, :elixir)
    assert cp2.env == %{"limit" => 2, "n" => 2}

    assert {:error, {:unexpected, _, {:send, {:vec, :bit, 2}}, [:b0]}} =
             sess_mod.send(fsm2, [:b0])

    assert {:ok, fsm3} = sess_mod.send(fsm2, [:b0, :b1])
    assert sess_mod.done?(fsm3)
  end

  test "refuses forged, unreachable, out-of-bound, or injected-key checkpoints on resume" do
    src = """
    session bounded (limit : Nat) :=
      recv (n : Nat) {n <= limit}
        (send Nat end)
    """

    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_sec_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert {:ok, world} = Migrate.prepare_file(tmp)
    assert {:ok, m0} = Migrate.init_machine(world, "bounded", [3])
    assert {:ok, m1} = Migrate.step_machine(world, m0, :recv, 2)
    assert {:ok, valid_cp} = Migrate.checkpoint(world, "bounded", m1)

    json_cp = %{
      "schema" => valid_cp.schema,
      "session" => valid_cp.session,
      "position" => valid_cp.position,
      "step" => valid_cp.step,
      "done" => valid_cp.done,
      "env" => valid_cp.env
    }

    assert {:ok, _} = Migrate.resume(world, json_cp, :elixir)

    assert {:error, {:invalid_schema, "wrong/v0"}} =
             Migrate.resume(world, Map.put(valid_cp, :schema, "wrong/v0"), :machine)

    assert {:error, {:invalid_schema, false}} =
             Migrate.resume(world, Map.put(json_cp, :schema, false), :machine)

    assert {:error, :invalid_env} =
             Migrate.resume(world, Map.put(json_cp, :env, false), :machine)

    assert {:error, {:unknown_state_id, 42}} =
             Migrate.resume(world, Map.put(valid_cp, :position, %{"state" => 42}), :machine)

    {:ok, cp0} = Migrate.checkpoint(world, "bounded", m0)

    assert {:error, {:step_mismatch, _, _}} =
             Migrate.resume(world, Map.put(valid_cp, :step, cp0.step), :machine)

    assert {:error, {:done_mismatch, false, true}} =
             Migrate.resume(world, Map.put(valid_cp, :done, true), :machine)

    assert {:error, {:missing_binding, "limit"}} =
             Migrate.resume(world, Map.put(valid_cp, :env, %{"n" => 2}), :machine)

    assert {:error, {:unknown_binding, "injected_attacker_key_xyz"}} =
             Migrate.resume(
               world,
               Map.put(valid_cp, :env, Map.put(valid_cp.env, "injected_attacker_key_xyz", 0)),
               :elixir
             )

    assert {:error, {:invalid_binding, "limit", :nat, -5}} =
             Migrate.resume(
               world,
               Map.put(valid_cp, :env, %{"limit" => -5, "n" => 2}),
               :machine
             )

    assert {:error, {:bound_violation, "n", 9, 3}} =
             Migrate.resume(
               world,
               Map.put(valid_cp, :env, %{"limit" => 3, "n" => 9}),
               :machine
             )

    assert {:error, {:invalid_state, _}} =
             Migrate.checkpoint(world, "bounded", %{kind: :machine, session: "bounded"})

    assert {:error, {:invalid_state, _}} =
             Migrate.checkpoint(world, "bounded", %{
               kind: :micro,
               session: "bounded",
               phase: :bogus,
               pos: :done,
               env: %{}
             })
  end

  test "joined continuations enforce disjunctive incoming bounds and refuse conflicting incoming types" do
    src = """
    session ack := send Bit end

    session joined-bounds :=
      choose
        (recv (n : Nat) {n <= 1} ack)
        (recv (n : Nat) {n <= 2} ack)

    session partial-bound :=
      choose
        (recv (n : Nat) {n <= 1} ack)
        (recv (n : Nat) ack)

    session arm-local-bounds :=
      choose
        (recv (a : Nat) (recv (n : Nat) {n <= a} ack))
        (recv (b : Nat) (recv (n : Nat) {n <= b} ack))

    session joined-param-bounds (a : Nat) (b : Nat) :=
      choose
        (recv (n : Nat) {n <= a} ack)
        (recv (n : Nat) {n <= b} ack)

    session joined-types :=
      choose
        (recv (n : Nat) ack)
        (recv (n : Bit) ack)
    """

    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_joined_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert Muro.check_file(tmp) == :ok
    assert {:ok, world} = Migrate.prepare_file(tmp)

    # Joined bounds `{n <= 1}` and `{n <= 2}` at `ack`'s `send Bit`:
    # both arm 1 (`n = 1`) and arm 2 (`n = 2`) checkpoint and migrate cleanly,
    # while any `n > 2` violates every incoming path.
    assert {:ok, jb0} = Migrate.init_machine(world, "joined-bounds")
    assert {:ok, jb1_a} = Migrate.step_machine(world, jb0, :send, {:pick, :b0})
    assert {:ok, jb2_a} = Migrate.step_machine(world, jb1_a, :recv, 1)
    assert {:ok, jb_cp} = Migrate.checkpoint(world, "joined-bounds", jb2_a)

    assert {:ok, jb1_b} = Migrate.step_machine(world, jb0, :send, {:pick, :b1})
    assert {:ok, jb2_b} = Migrate.step_machine(world, jb1_b, :recv, 2)
    assert {:ok, jb_fsm_b, jb_cp_b} = Migrate.migrate(world, "joined-bounds", jb2_b, :elixir)
    assert jb_cp_b.env == %{"n" => 2}
    assert {:ok, jb_cp_b2} = Migrate.checkpoint(world, "joined-bounds", jb_fsm_b)
    assert jb_cp_b2.env == %{"n" => 2}

    assert {:ok, _} = Migrate.resume(world, Map.put(jb_cp, :env, %{"n" => 0}), :elixir)
    assert {:ok, _} = Migrate.resume(world, Map.put(jb_cp, :env, %{"n" => 1}), :machine)
    assert {:ok, _} = Migrate.resume(world, Map.put(jb_cp, :env, %{"n" => 2}), :machine)

    assert {:error, {:bound_violation, "n", 3, 2}} =
             Migrate.resume(world, Map.put(jb_cp, :env, %{"n" => 3}), :machine)

    assert {:error, {:bound_violation, "n", 9, 2}} =
             Migrate.resume(world, Map.put(jb_cp, :env, %{"n" => 9}), :elixir)

    # Joined continuation where only one incoming arm carries `{n <= 1}`:
    # both bounded arm 1 and unbounded arm 2 checkpoint cleanly; ill-typed `n` is still refused.
    assert {:ok, pb0} = Migrate.init_machine(world, "partial-bound")
    assert {:ok, pb1_a} = Migrate.step_machine(world, pb0, :send, {:pick, :b0})
    assert {:ok, pb2_a} = Migrate.step_machine(world, pb1_a, :recv, 1)
    assert {:ok, pb_cp} = Migrate.checkpoint(world, "partial-bound", pb2_a)

    assert {:ok, pb1_b} = Migrate.step_machine(world, pb0, :send, {:pick, :b1})
    assert {:ok, pb2_b} = Migrate.step_machine(world, pb1_b, :recv, 5)
    assert {:ok, _, pb_cp_b} = Migrate.migrate(world, "partial-bound", pb2_b, :elixir)
    assert pb_cp_b.env == %{"n" => 5}

    assert {:ok, _} = Migrate.resume(world, Map.put(pb_cp, :env, %{"n" => 1}), :machine)
    assert {:ok, _} = Migrate.resume(world, Map.put(pb_cp, :env, %{"n" => 5}), :machine)

    assert {:error, {:invalid_binding, "n", :nat, -1}} =
             Migrate.resume(world, Map.put(pb_cp, :env, %{"n" => -1}), :machine)

    assert {:error, {:invalid_binding, "n", :nat, :b0}} =
             Migrate.resume(world, Map.put(pb_cp, :env, %{"n" => :b0}), :elixir)

    # Arm-local bound variables dropped at the join do not poison checkpointing with unresolved bounds.
    assert {:ok, al0} = Migrate.init_machine(world, "arm-local-bounds")
    assert {:ok, al1_a} = Migrate.step_machine(world, al0, :send, {:pick, :b0})
    assert {:ok, al2_a} = Migrate.step_machine(world, al1_a, :recv, 4)
    assert {:ok, al3_a} = Migrate.step_machine(world, al2_a, :recv, 3)
    assert {:ok, _, al_cp_a} = Migrate.migrate(world, "arm-local-bounds", al3_a, :elixir)
    assert al_cp_a.env == %{"n" => 3}

    assert {:ok, al1_b} = Migrate.step_machine(world, al0, :send, {:pick, :b1})
    assert {:ok, al2_b} = Migrate.step_machine(world, al1_b, :recv, 2)
    assert {:ok, al3_b} = Migrate.step_machine(world, al2_b, :recv, 2)
    assert {:ok, _, al_cp_b} = Migrate.migrate(world, "arm-local-bounds", al3_b, :elixir)
    assert al_cp_b.env == %{"n" => 2}

    # Shared in-scope bound variables across arms preserve the disjunctive upper bound `max(a, b)`.
    assert {:ok, jp0} = Migrate.init_machine(world, "joined-param-bounds", [1, 4])
    assert {:ok, jp1} = Migrate.step_machine(world, jp0, :send, {:pick, :b1})
    assert {:ok, jp2} = Migrate.step_machine(world, jp1, :recv, 4)
    assert {:ok, jp_cp} = Migrate.checkpoint(world, "joined-param-bounds", jp2)
    assert {:ok, _} = Migrate.resume(world, jp_cp, :elixir)

    assert {:error, {:bound_violation, "n", 5, 4}} =
             Migrate.resume(
               world,
               Map.put(jp_cp, :env, %{"a" => 1, "b" => 4, "n" => 5}),
               :machine
             )

    # Joined continuation with conflicting types (`n : Nat` vs `n : Bit`):
    assert {:ok, jt0} = Migrate.init_machine(world, "joined-types")
    assert {:ok, jt1} = Migrate.step_machine(world, jt0, :send, {:pick, :b0})
    assert {:ok, jt2} = Migrate.step_machine(world, jt1, :recv, 1)

    assert {:error, {:conflicting_binding_type, "n"}} =
             Migrate.checkpoint(world, "joined-types", jt2)

    forged_jt_cp = %{
      schema: Migrate.schema(),
      session: "joined-types",
      position: encode_machine_pos(jt2.pos),
      step: jb_cp.step,
      done: false,
      env: %{"n" => 0}
    }

    assert {:error, {:conflicting_binding_type, "n"}} =
             Migrate.resume(world, forged_jt_cp, :machine)

    assert {:error, {:conflicting_binding_type, "n"}} =
             Migrate.resume(world, Map.put(forged_jt_cp, :env, %{"n" => :b0}), :elixir)

    assert {:error, {:conflicting_binding_type, "n"}} =
             Migrate.resume(world, Map.put(forged_jt_cp, :env, %{"n" => "bad"}), :machine)
  end

  test "weakens Vec length bindings when the length binder is later shadowed" do
    src = """
    session shadow-vec :=
      recv (n : Nat)
        (recv (v : Vec Bit n)
          (recv (n : Nat)
            (send Bit end)))

    session loop-shadow-vec :=
      recv (n : Nat)
        (recv (v : Vec Bit n)
          (rec L.
            choose
              (send Bit end)
              (recv (n : Nat) L)))
    """

    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_shadow_vec_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert Muro.check_file(tmp) == :ok
    mod = compile_emitted!(tmp, Muro.TestMigrateShadowVecMod)
    shadow_mod = Module.concat(mod, ShadowVec)
    assert {:ok, world} = Migrate.prepare_file(tmp)

    # Before shadowing `n`, exact length `length(v) == n` is still enforced on checkpoints.
    st0 = shadow_mod.init()
    assert {:ok, st1} = shadow_mod.recv(st0, 2)
    assert {:ok, st2} = shadow_mod.recv(st1, [:b0, :b1])
    assert {:ok, cp_before} = Migrate.checkpoint(world, "shadow-vec", st2)

    assert {:error, {:invalid_binding, "v", {:vec, :bit, {:var, :n}}, [:b0]}} =
             Migrate.resume(
               world,
               Map.put(cp_before, :env, %{"n" => 2, "v" => [:b0]}),
               :machine
             )

    # After shadowing `n` with `5`, the live `v` (length 2) checkpoints and migrates cleanly.
    assert {:ok, st3} = shadow_mod.recv(st2, 5)
    assert {:ok, mach3, cp_after} = Migrate.migrate(world, "shadow-vec", st3, :machine)
    assert cp_after.env == %{"n" => 5, "v" => [:b0, :b1]}

    # Element types remain checked even after the length index is weakened.
    assert {:error, {:invalid_binding, "v", {:vec, :bit, :any}, [:b0, 99]}} =
             Migrate.resume(
               world,
               Map.put(cp_after, :env, %{"n" => 5, "v" => [:b0, 99]}),
               :machine
             )

    assert {:ok, fsm3, _} = Migrate.migrate(world, "shadow-vec", mach3, :elixir)
    assert {:ok, fsm4} = shadow_mod.send(fsm3, :b1)
    assert shadow_mod.done?(fsm4)

    # Shadowing `n` around a recursive back-edge joins `Vec Bit n` with `Vec Bit :any`.
    assert {:ok, l0} = Migrate.init_machine(world, "loop-shadow-vec")
    assert {:ok, l1} = Migrate.step_machine(world, l0, :recv, 2)
    assert {:ok, l2} = Migrate.step_machine(world, l1, :recv, [:b0, :b1])
    assert {:ok, _, _} = Migrate.migrate(world, "loop-shadow-vec", l2, :elixir)
    assert {:ok, l3} = Migrate.step_machine(world, l2, :send, {:pick, :b1})
    assert {:ok, l4} = Migrate.step_machine(world, l3, :recv, 9)
    assert {:ok, _, l_cp} = Migrate.migrate(world, "loop-shadow-vec", l4, :elixir)
    assert l_cp.env == %{"n" => 9, "v" => [:b0, :b1]}
  end

  test "migrates sessions with data case across :elixir, :micro, and :machine" do
    src = """
    data Decision : Type where
      is-allow : Decision
      is-deny : Decision

    session gate :=
      recv (d : Decision)
        (case d
          | is-allow => send Nat end
          | is-deny => send Bit end)
    """

    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_case_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert Muro.check_file(tmp) == :ok
    mod = compile_emitted!(tmp, Muro.TestMigrateCaseMod)
    gate_mod = Module.concat(mod, Gate)
    assert {:ok, world} = Migrate.prepare_file(tmp)

    # Arm 1: `is-allow` -> `send Nat end`
    f0 = gate_mod.init()
    assert {:ok, f1} = gate_mod.recv(f0, :"is-allow")
    assert {:ok, u1, cp1} = Migrate.migrate(world, "gate", f1, :micro)
    assert cp1.env == %{"d" => :"is-allow"}
    assert {:ok, u_latch} = Migrate.fetch_micro(world, u1, :send, 42)
    assert {:ok, m_done, cp_done} = Migrate.migrate(world, "gate", u_latch, :machine)
    assert cp_done.recovery_steps == 1
    assert cp_done.done == true
    assert Migrate.done_machine?(m_done)

    # Arm 2: `is-deny` -> `send Bit end`
    assert {:ok, m0} = Migrate.init_machine(world, "gate")
    assert {:ok, m1} = Migrate.step_machine(world, m0, :recv, :"is-deny")
    assert {:ok, f_deny, cp_deny} = Migrate.migrate(world, "gate", m1, :elixir)
    assert cp_deny.env == %{"d" => :"is-deny"}
    assert gate_mod.expected(f_deny) == {:send, :bit}
    assert {:ok, f_done} = gate_mod.send(f_deny, :b0)
    assert gate_mod.done?(f_done)
  end

  defp encode_machine_pos({:at, id}), do: %{"state" => id}

  test "refuses failed jump evaluation without advancing state or recording moves" do
    src = """
    session self-jump (n : Nat) :=
      recv (x : Nat)
        (rec M.
          choose
            (send Bit (self-jump x))
            (recv (x : Bit) M))
    """

    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_jump_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert Muro.check_file(tmp) == :ok
    assert {:ok, world} = Migrate.prepare_file(tmp)

    # Valid nat self-jump (`{:at, 0, [{["n"], [{:var, :x}]}]}`) succeeds.
    assert {:ok, ok0} = Migrate.init_machine(world, "self-jump", [0])
    assert {:ok, ok1} = Migrate.step_machine(world, ok0, :recv, 3)
    assert {:ok, ok2} = Migrate.step_machine(world, ok1, :send, {:pick, :b0})
    assert {:ok, ok3} = Migrate.step_machine(world, ok2, :send, :b1)
    assert ok3.pos == {:at, 0}
    assert ok3.env == %{"n" => 3}

    # Shadow `x` with `:b0` via the loop arm, then attempt the `{:at, id, jumps}` jump on `:machine`.
    assert {:ok, m0} = Migrate.init_machine(world, "self-jump", [0])
    assert {:ok, m1} = Migrate.step_machine(world, m0, :recv, 3)
    assert {:ok, m2} = Migrate.step_machine(world, m1, :send, {:pick, :b1})
    assert {:ok, m3} = Migrate.step_machine(world, m2, :recv, :b0)
    assert {:ok, m4} = Migrate.step_machine(world, m3, :send, {:pick, :b0})
    moves_before = m4.moves

    assert {:error, {:unexpected, _, {:send, :bit}, :b1}} =
             Migrate.step_machine(world, m4, :send, :b1)

    assert m4.moves == moves_before

    # Same refusal on two-phase `:micro`: `fetch_micro` does not latch.
    assert {:ok, u0} = Migrate.init_micro(world, "self-jump", [0])
    assert {:ok, u1} = Migrate.step_micro(world, u0, :recv, 3)
    assert {:ok, u2} = Migrate.step_micro(world, u1, :send, {:pick, :b1})
    assert {:ok, u3} = Migrate.step_micro(world, u2, :recv, :b0)
    assert {:ok, u4} = Migrate.step_micro(world, u3, :send, {:pick, :b0})

    assert {:error, {:unexpected, _, {:send, :bit}, :b1}} =
             Migrate.fetch_micro(world, u4, :send, :b1)

    assert u4.phase == :ready

    # Mirror check on `{:done, jumps}` when jump evaluation fails vs succeeds.
    {:at, jump_state_id} = m4.pos
    entry = Map.fetch!(world.sessions, "self-jump")
    jump_st = Map.fetch!(entry.state_map, jump_state_id)
    {:at, _target_id, jumps} = jump_st.dest
    done_st = %{jump_st | dest: {:done, jumps}}
    done_entry = %{entry | state_map: Map.put(entry.state_map, jump_state_id, done_st)}
    done_world = %{world | sessions: Map.put(world.sessions, "self-jump", done_entry)}

    assert {:ok, done_ok} = Migrate.step_machine(done_world, ok2, :send, :b1)
    assert Migrate.done_machine?(done_ok)

    assert {:error, {:unexpected, _, {:send, :bit}, :b1}} =
             Migrate.step_machine(done_world, m4, :send, :b1)

    assert {:error, {:unexpected, _, {:send, :bit}, :b1}} =
             Migrate.fetch_micro(done_world, u4, :send, :b1)

    # Refusal on `{:stuck, _}` transition: neither `:machine` nor `:micro` advances or latches.
    stuck_st = %{jump_st | dest: {:stuck, []}}
    stuck_entry = %{entry | state_map: Map.put(entry.state_map, jump_state_id, stuck_st)}
    stuck_world = %{world | sessions: Map.put(world.sessions, "self-jump", stuck_entry)}

    assert {:error, {:unexpected, _, {:send, :bit}, :b1}} =
             Migrate.step_machine(stuck_world, ok2, :send, :b1)

    assert {:error, {:unexpected, _, {:send, :bit}, :b1}} =
             Migrate.fetch_micro(stuck_world, u4, :send, :b1)

    stuck_init_entry = %{entry | machine: %{entry.machine | entry: {:stuck, []}}}
    stuck_init_world = %{world | sessions: Map.put(world.sessions, "self-jump", stuck_init_entry)}

    assert {:error, {:stuck, "self-jump"}} =
             Migrate.init_machine(stuck_init_world, "self-jump", [0])
  end

  test "scopes run-case refusal to the session that cases on a run" do
    mixed_src = """
    data Choice : Type where
      is-on : Choice
      is-off : Choice

    data Pack : Type where
      held : Choice -> Pack

    def mark : run Π (p : Pack) → Choice :=
      λ (p : Pack) →
        match p motive (λ _ → Choice)
          | held c => c

    session fancy :=
      recv (p : Pack)
        (case (mark p)
          | is-on => send Nat end
          | is-off => end)

    session plain :=
      recv Nat (send Nat end)
    """

    only_fancy_src = """
    data Choice : Type where
      is-on : Choice
      is-off : Choice

    data Pack : Type where
      held : Choice -> Pack

    def mark : run Π (p : Pack) → Choice :=
      λ (p : Pack) →
        match p motive (λ _ → Choice)
          | held c => c

    session fancy :=
      recv (p : Pack)
        (case (mark p)
          | is-on => send Nat end
          | is-off => end)
    """

    mixed_tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_runcase_mixed_#{System.unique_integer([:positive])}.muro"
      )

    only_tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_runcase_only_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(mixed_tmp, mixed_src)
    File.write!(only_tmp, only_fancy_src)

    on_exit(fn ->
      File.rm(mixed_tmp)
      File.rm(only_tmp)
    end)

    assert Muro.check_file(mixed_tmp) == :ok
    assert Muro.check_file(only_tmp) == :ok

    # Mixed book: `plain` prepares and migrates; `fancy` is refused naming `fancy`.
    assert {:ok, world} = Migrate.prepare_file(mixed_tmp)
    mod = compile_emitted!(mixed_tmp, Muro.TestMigrateRunCaseMod)
    plain_mod = Module.concat(mod, Plain)
    fancy_mod = Module.concat(mod, Fancy)

    fsm0 = plain_mod.init()
    assert {:ok, fsm1} = plain_mod.recv(fsm0, 7)
    assert {:ok, mach1, _cp} = Migrate.migrate(world, "plain", fsm1, :machine)
    assert {:ok, mach2} = Migrate.step_machine(world, mach1, :send, 7)
    assert Migrate.done_machine?(mach2)

    expected_err = {:error, "migrate: case on a run in session fancy is not supported"}
    assert Migrate.init_machine(world, "fancy") == expected_err
    assert Migrate.init_micro(world, "fancy") == expected_err
    assert Migrate.migrate(world, "fancy", fancy_mod.init(), :machine) == expected_err

    # Single-session run-case book fails `prepare_file` naming `fancy`.
    assert Migrate.prepare_file(only_tmp) == expected_err
  end

  test "migrates string-keyed record payloads across :elixir, :machine, and :micro" do
    src = """
    session point-echo :=
      recv (pt : { x : Nat, y : Nat })
        (send { x : Nat, y : Nat } end)
    """

    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_rec_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert Muro.check_file(tmp) == :ok
    mod = compile_emitted!(tmp, Muro.TestMigrateRecordMod)
    sess_mod = Module.concat(mod, PointEcho)
    assert {:ok, world} = Migrate.prepare_file(tmp)

    pt = %{"x" => 3, "y" => 5}

    # Emitted `:elixir` accepts string-keyed records and migrates to `:machine`.
    elx0 = sess_mod.init()
    assert {:ok, elx1} = sess_mod.recv(elx0, pt)
    assert {:ok, mach1, cp1} = Migrate.migrate(world, "point-echo", elx1, :machine)
    assert cp1.env == %{"pt" => pt}

    # Atom-keyed or extra-keyed record maps are refused both at step time and on resume.
    assert {:error, {:unexpected, _, {:send, {:record, [{"x", :nat}, {"y", :nat}]}}, _}} =
             Migrate.step_machine(world, mach1, :send, %{x: 3, y: 5})

    assert {:error, {:unexpected, _, {:send, {:record, [{"x", :nat}, {"y", :nat}]}}, _}} =
             Migrate.step_machine(world, mach1, :send, %{"x" => 3, "y" => 5, "z" => 0})

    assert {:error, {:invalid_binding, "pt", {:rec, _}, %{x: 3, y: 5}}} =
             Migrate.resume(world, Map.put(cp1, :env, %{"pt" => %{x: 3, y: 5}}), :machine)

    # Step `:micro` via mid-latch recovery and finish on `:elixir`.
    assert {:ok, micro0} = Migrate.init_micro(world, "point-echo")
    assert {:ok, micro_latched} = Migrate.fetch_micro(world, micro0, :recv, pt)
    assert {:ok, elx_resumed, cp2} = Migrate.migrate(world, "point-echo", micro_latched, :elixir)
    assert cp2.recovery_steps == 1
    assert {:ok, elx_done} = sess_mod.send(elx_resumed, pt)
    assert sess_mod.done?(elx_done)
  end

  test "refuses repr-payload sessions per session while migrating non-repr sessions" do
    mixed_src = """
    data Bool : Type where
      true : Bool
      false : Bool

    data Wrap : Type where
      wrap : Bool -> Wrap

    repr Bool := boolean

    session repr-direct := recv Bool end
    session repr-nested := recv Wrap end
    session bit-plain := recv Bit (send Bit end)
    """

    nat_repr_src = """
    repr Nat := integer

    session bounded-nat :=
      recv (n : Nat) {n <= 2} end
    """

    mixed_tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_repr_mixed_#{System.unique_integer([:positive])}.muro"
      )

    nat_tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_repr_nat_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(mixed_tmp, mixed_src)
    File.write!(nat_tmp, nat_repr_src)

    on_exit(fn ->
      File.rm(mixed_tmp)
      File.rm(nat_tmp)
    end)

    assert Muro.check_file(mixed_tmp) == :ok
    assert Muro.check_file(nat_tmp) == :ok

    assert {:ok, world} = Migrate.prepare_file(mixed_tmp)
    mod = compile_emitted!(mixed_tmp, Muro.TestMigrateReprMod)
    plain_mod = Module.concat(mod, BitPlain)
    direct_mod = Module.concat(mod, ReprDirect)

    # Non-repr session in the same book migrates normally.
    elx0 = plain_mod.init()
    assert {:ok, elx1} = plain_mod.recv(elx0, :b1)
    assert {:ok, mach1, _} = Migrate.migrate(world, "bit-plain", elx1, :machine)
    assert {:ok, mach2} = Migrate.step_machine(world, mach1, :send, :b1)
    assert Migrate.done_machine?(mach2)

    # Direct and nested `repr` sessions are refused naming each session.
    direct_err = {:error, "migrate: repr payload in session repr-direct is not supported"}
    nested_err = {:error, "migrate: repr payload in session repr-nested is not supported"}

    assert Migrate.init_machine(world, "repr-direct") == direct_err
    assert Migrate.init_micro(world, "repr-nested") == nested_err
    assert Migrate.migrate(world, "repr-direct", direct_mod.init(), :machine) == direct_err

    # `repr Nat` with `esend`/`erecv` in a single-session book fails `prepare_file`.
    assert Migrate.prepare_file(nat_tmp) ==
             {:error, "migrate: repr payload in session bounded-nat is not supported"}
  end

  test "normalizes escaped host constructor tags once and avoids second-pass safe_to_source collision" do
    src = """
    data Collision : Type where
      is--on : Nat -> Collision
      muro__iszdzdon : Collision

    session store-collide :=
      recv (c : Collision)
        (send Bit end)

    session case-collide :=
      recv (c : Collision)
        (case c
          | is--on => send Nat end
          | muro__iszdzdon => send Bit end)
    """

    tmp =
      Path.join(
        System.tmp_dir!(),
        "muro_migrate_collide_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert Muro.check_file(tmp) == :ok
    mod = compile_emitted!(tmp, Muro.TestMigrateCollideMod)
    store_mod = Module.concat(mod, StoreCollide)
    case_mod = Module.concat(mod, CaseCollide)
    assert {:ok, world} = Migrate.prepare_file(tmp)

    host_is_on = {String.to_atom(Muro.Emit.elixir_atom_name("is--on")), 7}
    assert host_is_on == {:muro__iszdzdon, 7}

    host_literal_muro = String.to_atom(Muro.Emit.elixir_atom_name("muro__iszdzdon"))
    refute host_literal_muro == :muro__iszdzdon

    # 1. Host `{:muro__iszdzdon, 7}` normalizes once at admission to wire `{:"is--on", 7}`.
    assert {:ok, m0} = Migrate.init_machine(world, "store-collide")
    assert {:ok, m1} = Migrate.step_machine(world, m0, :recv, host_is_on)
    assert m1.env == %{"c" => {:"is--on", 7}}
    assert {:ok, elx1, cp_is_on} = Migrate.migrate(world, "store-collide", m1, :elixir)
    assert cp_is_on.env == %{"c" => {:"is--on", 7}}
    assert {:ok, elx_done1} = store_mod.send(elx1, :b0)
    assert store_mod.done?(elx_done1)

    # Un-normalized host tuple `{:muro__iszdzdon, 7}` in a forged checkpoint is rejected
    # because wire tag `:muro__iszdzdon` is nullary, not 1-ary `is--on`.
    assert {:error, {:invalid_binding, "c", {:dat, "Collision", []}, {:muro__iszdzdon, 7}}} =
             Migrate.resume(
               world,
               Map.put(cp_is_on, :env, %{"c" => {:muro__iszdzdon, 7}}),
               :elixir
             )

    # 2. Host `host_literal_muro` normalizes once to wire `:muro__iszdzdon` and stays
    # `:muro__iszdzdon` across checkpoint/resume without colliding with `is--on`.
    assert {:ok, m2} = Migrate.step_machine(world, m0, :recv, host_literal_muro)
    assert m2.env == %{"c" => :muro__iszdzdon}
    assert {:ok, elx2, cp_lit} = Migrate.migrate(world, "store-collide", m2, :elixir)
    assert cp_lit.env == %{"c" => :muro__iszdzdon}
    assert {:ok, elx_done2} = store_mod.send(elx2, :b1)
    assert store_mod.done?(elx_done2)

    # 3. `case` dispatches on the stored wire tag without decoding a second time.
    assert {:ok, cm0} = Migrate.init_machine(world, "case-collide")
    assert {:ok, cm_on} = Migrate.step_machine(world, cm0, :recv, host_is_on)
    assert Migrate.expected_machine(world, cm_on) == {:send, :nat}
    assert {:ok, celx_on, _} = Migrate.migrate(world, "case-collide", cm_on, :elixir)
    assert {:ok, celx_on_done} = case_mod.send(celx_on, 42)
    assert case_mod.done?(celx_on_done)

    assert {:ok, cm_lit} = Migrate.step_machine(world, cm0, :recv, host_literal_muro)
    assert Migrate.expected_machine(world, cm_lit) == {:send, :bit}
    assert {:ok, celx_lit, _} = Migrate.migrate(world, "case-collide", cm_lit, :elixir)
    assert {:ok, celx_lit_done} = case_mod.send(celx_lit, :b0)
    assert case_mod.done?(celx_lit_done)
  end
end
