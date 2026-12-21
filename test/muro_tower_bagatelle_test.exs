defmodule Muro.TowerBagatelleTest do
  use ExUnit.Case, async: true

  alias Muro.IR.Session.Migrate

  # ---------------------------------------------------------------------------
  # Executable Elixir mirror of `agda/Muro/Tower/Bagatelle.agda`
  # (`BTm`, `BagHyperSys`, `CEKSys`, and two-phase `SubstZipSys`)
  # ---------------------------------------------------------------------------

  defmodule BagatelleVM do
    @moduledoc false

    # Terms: {:bvar, i} | {:blam, body} | {:bapp, f, a} | :bze | {:bsu, t} | {:bwrite, t}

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

    # Small-step hyper-computation (`BagHyperSys`)
    def hyper_step({{:bapp, {:blam, body}, v}, cap}) do
      if val?(v) do
        {:ok, {binst(body, v), cap}}
      else
        case hyper_step({v, cap}) do
          {:ok, {v2, cap2}} -> {:ok, {{:bapp, {:blam, body}, v2}, cap2}}
          :stuck -> :stuck
        end
      end
    end

    def hyper_step({{:bapp, f, a}, cap}) do
      if val?(f) do
        case hyper_step({a, cap}) do
          {:ok, {a2, cap2}} -> {:ok, {{:bapp, f, a2}, cap2}}
          :stuck -> :stuck
        end
      else
        case hyper_step({f, cap}) do
          {:ok, {f2, cap2}} -> {:ok, {{:bapp, f2, a}, cap2}}
          :stuck -> :stuck
        end
      end
    end

    def hyper_step({{:bsu, t}, cap}) do
      case hyper_step({t, cap}) do
        {:ok, {t2, cap2}} -> {:ok, {{:bsu, t2}, cap2}}
        :stuck -> :stuck
      end
    end

    def hyper_step({{:bwrite, t}, cap}) do
      case tm_to_nat(t) do
        {:ok, k} when cap == :avail ->
          {:ok, {{:bsu, t}, {:spent, k}}}

        {:ok, _k} ->
          :stuck

        :error ->
          case hyper_step({t, cap}) do
            {:ok, {t2, cap2}} -> {:ok, {{:bwrite, t2}, cap2}}
            :stuck -> :stuck
          end
      end
    end

    def hyper_step(_), do: :stuck

    # Machine 1: `CEKSys` (closures + environments + frames)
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

    # Machine 2: `SubstZipSys` (closed-term zipper + `binst` + 2-phase latches)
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

    # Cross-VM migration matching `migrateWeak cekSpan substZipSpan`
    def migrate_cek_to_sz(cek_state) do
      {cek_safe, rec_len} = cek_focus(cek_state)
      hyper = reify_cek(cek_safe)
      sz_safe = sz_enter(hyper)
      %{cek_safe: cek_safe, rec_len: rec_len, hyper: hyper, sz_safe: sz_safe}
    end

    def migrate_sz_to_cek(sz_state) do
      {sz_safe, rec_len} = sz_focus(sz_state)
      hyper = reify_sz(sz_safe)
      cek_safe = cek_enter(hyper)
      %{sz_safe: sz_safe, rec_len: rec_len, hyper: hyper, cek_safe: cek_safe}
    end
  end

  # ---------------------------------------------------------------------------
  # Part 1: Agreement tests for `agda/Muro/Tower/Bagatelle.agda`
  # ---------------------------------------------------------------------------

  test "agrees with Bagatelle.agda ex-bagatelle-mid-app and ex-bagatelle-roundtrip" do
    inner_lam = {:blam, {:bsu, {:bvar, 0}}}
    outer_body = {:bapp, inner_lam, {:bvar, 0}}
    prog1 = {:bapp, {:blam, outer_body}, {:bwrite, {:bsu, :bze}}}

    # `exCEKStart₁-eq`
    start1 = BagatelleVM.cek_enter({prog1, :avail})

    assert start1 ==
             {:cek_ret, {:cv_nat, 1}, [:f_write, {:f_app_r, {:cv_clos, outer_body, []}}], :avail}

    # Step `csWrite`, `csBeta`, `csAppPushL` into the administrative mid-application state!
    {:prog, s1} = BagatelleVM.cek_step(start1)
    {:prog, s2} = BagatelleVM.cek_step(s1)
    {:admin, interrupted_cek} = BagatelleVM.cek_step(s2)

    assert interrupted_cek ==
             {:cek_eval, inner_lam, [{:cv_nat, 2}], [{:f_app_l, {:bvar, 0}, [{:cv_nat, 2}]}],
              {:spent, 1}}

    # `exMig₁`: 3 administrative recovery steps, environment eliminated on `SubstZipSys`!
    mig = BagatelleVM.migrate_cek_to_sz(interrupted_cek)
    assert mig.rec_len == 3

    assert mig.sz_safe ==
             {:sz_ret, {:zv_nat, 2}, [{:zf_app_r, {:zv_lam, {:bsu, {:bvar, 0}}}}], {:spent, 1}}

    assert mig.hyper == {{:bapp, inner_lam, BagatelleVM.nat_tm(2)}, {:spent, 1}}

    # Round-trip mid-latch: take 1 `szBetaFetch` step into `szBetaLatch`, migrate back to `CEKSys`!
    {:prog, mid_latch_sz} = BagatelleVM.sz_step(mig.sz_safe)

    assert mid_latch_sz ==
             {:sz_beta_latch, {:bsu, {:bvar, 0}}, {:zv_nat, 2}, [], {:spent, 1}}

    back_to_cek = BagatelleVM.migrate_sz_to_cek(mid_latch_sz)
    assert back_to_cek.cek_safe == {:cek_ret, {:cv_nat, 3}, [], {:spent, 1}}

    # Full completion on `SubstZipSys` reaches `(natTm 3, just 1)`.
    final_sz = BagatelleVM.sz_run_all(mig.sz_safe)
    assert final_sz == {:sz_ret, {:zv_nat, 3}, [], {:spent, 1}}
    assert BagatelleVM.reify_sz(final_sz) == {BagatelleVM.nat_tm(3), {:spent, 1}}
  end

  test "agrees with Bagatelle.agda ex-bagatelle-cap-stays-spent and second-write refusal" do
    double_write = {:bapp, {:blam, {:bwrite, {:bvar, 0}}}, {:bwrite, {:bsu, :bze}}}
    start2 = BagatelleVM.cek_enter({double_write, :avail})

    {:prog, s1} = BagatelleVM.cek_step(start2)
    {:prog, s2} = BagatelleVM.cek_step(s1)
    {:admin, interrupted_cek2} = BagatelleVM.cek_step(s2)

    assert interrupted_cek2 ==
             {:cek_eval, {:bvar, 0}, [{:cv_nat, 2}], [:f_write], {:spent, 1}}

    mig2 = BagatelleVM.migrate_cek_to_sz(interrupted_cek2)
    assert mig2.rec_len == 1
    assert mig2.sz_safe == {:sz_ret, {:zv_nat, 2}, [:zf_write], {:spent, 1}}

    # Second `bwrite` is strictly stuck after migration (`ex-bagatelle-second-write-stuck`).
    assert BagatelleVM.sz_step(mig2.sz_safe) == :focused_halt

    # Sharpness (`UnfaithfulSeedCounterexample`): resetting `:spent` -> `:avail` allows a 2nd write!
    {hyper_tm, {:spent, 1}} = mig2.hyper
    unfaithful_sz = BagatelleVM.sz_enter({hyper_tm, :avail})
    assert {:prog, {:sz_write_latch, 2, []}} = BagatelleVM.sz_step(unfaithful_sz)
  end

  test "interrupting CEKSys at every micro-step and migrating to SubstZipSys agrees with hyper-eval" do
    # `((λ f → (λ z → f (su z))) (λ w → su (su w))) (write 2)` => 2 + 1 (write) + 1 + 2 = 6, cap = {:spent, 2}
    fn_f = {:blam, {:bsu, {:bsu, {:bvar, 0}}}}
    outer = {:blam, {:blam, {:bapp, {:bvar, 1}, {:bsu, {:bvar, 0}}}}}
    prog = {:bapp, {:bapp, outer, fn_f}, {:bwrite, BagatelleVM.nat_tm(2)}}

    expected_final = {BagatelleVM.nat_tm(6), {:spent, 2}}

    assert BagatelleVM.reify_cek(BagatelleVM.cek_run_all(BagatelleVM.cek_init(prog))) ==
             expected_final

    # Collect every single intermediate CEK configuration along the full trace
    trace = collect_cek_trace(BagatelleVM.cek_init(prog), [])
    assert length(trace) > 15

    for cek_mid <- trace do
      mig = BagatelleVM.migrate_cek_to_sz(cek_mid)
      sz_end = BagatelleVM.sz_run_all(mig.sz_safe)
      assert BagatelleVM.reify_sz(sz_end) == expected_final
    end
  end

  defp collect_cek_trace(s, acc) do
    acc = [s | acc]

    case BagatelleVM.cek_step(s) do
      {:admin, s2} -> collect_cek_trace(s2, acc)
      {:prog, s2} -> collect_cek_trace(s2, acc)
      :focused_halt -> Enum.reverse(acc)
    end
  end

  # ---------------------------------------------------------------------------
  # Part 2: Live multi-engine session migration (`Muro.IR.Session.Migrate`)
  # ---------------------------------------------------------------------------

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

  test "migrates live emitted Elixir session across :fsm -> mid-latch :micro -> :machine -> :fsm (examples/prefix.muro)" do
    path = "examples/prefix.muro"
    mod = compile_emitted!(path, Muro.TestBagatellePrefixMod)
    conn_mod = Module.concat(mod, Conn)

    assert {:ok, world} = Migrate.prepare_file(path)

    # 1. Start in emitted Elixir `:fsm` module and take 2 steps (`choose` left, `recv piece-req`).
    fsm0 = conn_mod.init()
    assert {:ok, fsm1} = conn_mod.send(fsm0, {:pick, :b0})
    assert {:ok, fsm2} = conn_mod.recv(fsm1, :"piece-req")
    assert conn_mod.expected(fsm2) == {:send, {:data, "Reply", []}}

    # 2. Migrate live `:fsm` state to two-phase `:micro` and stop MID-LATCH on `send reply-ok`!
    assert {:ok, micro2, cp1} = Migrate.migrate(world, "conn", fsm2, :micro)
    assert cp1.recovery_steps == 0
    assert cp1.done == false
    assert {:ok, micro_latched} = Migrate.fetch_micro(world, micro2, :send, :"reply-ok")
    assert {:latch, _, _, {:send, :"reply-ok"}} = micro_latched.phase

    # 3. Interrupt mid-latch `:micro` and migrate to compiled `:machine`!
    #    `observe_micro` commits the latch in 1 step (`zhToMach-recBound`).
    assert {:ok, mach3, cp2} = Migrate.migrate(world, "conn", micro_latched, :machine)
    assert cp2.recovery_steps == 1
    assert Migrate.expected_machine(world, mach3) == {:send_pick, [:b0, :b1]}

    # 4. Take the cross-session jump arm (`choose` right -> jumps into `session ack := send Bit end`) on `:machine`!
    assert {:ok, mach4} = Migrate.step_machine(world, mach3, :send, {:pick, :b1})
    assert Migrate.expected_machine(world, mach4) == {:send, :bit}

    # 5. Migrate `:machine` state back into the unmodified emitted Elixir `:fsm` module and finish!
    assert {:ok, fsm4, cp3} = Migrate.migrate(world, "conn", mach4, :fsm)
    assert cp3.recovery_steps == 0
    assert conn_mod.expected(fsm4) == {:send, :bit}
    refute conn_mod.done?(fsm4)

    assert {:ok, fsm5} = conn_mod.send(fsm4, :b0)
    assert conn_mod.done?(fsm5)

    # Checkpointing the completed `:fsm` state (even though it finished inside jumped `ack`) normalizes to `done: true`.
    assert {:ok, cp_done} = Migrate.checkpoint(world, "conn", fsm5)
    assert cp_done.done == true
    assert {:ok, mach_done} = Migrate.resume(world, cp_done, :machine)
    assert Migrate.done_machine?(mach_done)
  end

  test "preserves dependent Vec lengths, evidence bounds, and one-shot step non-resurrection across migration" do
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
        "muro_bagatelle_dep_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert Muro.check_file(tmp) == :ok
    mod = compile_emitted!(tmp, Muro.TestBagatelleDepMod)
    sess_mod = Module.concat(mod, OneShotReport)
    assert {:ok, world} = Migrate.prepare_file(tmp)

    # 1. Start with parameter `limit = 2` on `:fsm`, spend the one-shot `send Ticket` step!
    st0 = sess_mod.init(2)
    assert {:ok, st1} = sess_mod.send(st0, :ticket)

    # 2. Migrate to `:machine`: the spent one-shot `send Ticket` step CANNOT be re-executed!
    assert {:ok, mach1, cp1} = Migrate.migrate(world, "one-shot-report", st1, :machine)
    assert cp1.env == %{"limit" => 2}

    assert {:error, {:unexpected, _, {:recv, {:nat_at_most, 2}}, :ticket}} =
             Migrate.step_machine(world, mach1, :send, :ticket)

    # 3. Receive evidence-bounded `n = 2` (`2 <= 2` passes; `3 <= 2` is refused) on `:machine`!
    assert {:error, {:unexpected, _, {:recv, {:nat_at_most, 2}}, 3}} =
             Migrate.step_machine(world, mach1, :recv, 3)

    assert {:ok, mach2} = Migrate.step_machine(world, mach1, :recv, 2)

    # 4. Migrate back to `:fsm`: dependent `Vec Bit limit` (`limit = 2`) must still enforce length 2!
    assert {:ok, fsm2, cp2} = Migrate.migrate(world, "one-shot-report", mach2, :fsm)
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
        "muro_bagatelle_sec_#{System.unique_integer([:positive])}.muro"
      )

    File.write!(tmp, src)
    on_exit(fn -> File.rm(tmp) end)

    assert {:ok, world} = Migrate.prepare_file(tmp)
    assert {:ok, m0} = Migrate.init_machine(world, "bounded", [3])
    assert {:ok, m1} = Migrate.step_machine(world, m0, :recv, 2)
    assert {:ok, valid_cp} = Migrate.checkpoint(world, "bounded", m1)

    # 1. Valid JSON-style string-keyed checkpoint round-trips cleanly.
    json_cp = %{
      "schema" => valid_cp.schema,
      "session" => valid_cp.session,
      "position" => valid_cp.position,
      "step" => valid_cp.step,
      "done" => valid_cp.done,
      "env" => valid_cp.env
    }

    assert {:ok, _} = Migrate.resume(world, json_cp, :fsm)

    # 2. Bad schema refused.
    assert {:error, {:invalid_schema, "wrong/v0"}} =
             Migrate.resume(world, Map.put(valid_cp, :schema, "wrong/v0"), :machine)

    # 3. Unknown / forged state id refused.
    assert {:error, {:unknown_state_id, 42}} =
             Migrate.resume(world, Map.put(valid_cp, :position, %{"state" => 42}), :machine)

    # 4. Tampered step label (position 0 step string paired with position 1) refused.
    {:ok, cp0} = Migrate.checkpoint(world, "bounded", m0)

    assert {:error, {:step_mismatch, _, _}} =
             Migrate.resume(world, Map.put(valid_cp, :step, cp0.step), :machine)

    # 5. Tampered `done` flag refused.
    assert {:error, {:done_mismatch, false, true}} =
             Migrate.resume(world, Map.put(valid_cp, :done, true), :machine)

    # 6. Missing required parameter binding (`"limit"`) refused.
    assert {:error, {:missing_binding, "limit"}} =
             Migrate.resume(world, Map.put(valid_cp, :env, %{"n" => 2}), :machine)

    # 7. Injected unknown variable in `env` refused without interning a dynamic atom.
    assert {:error, {:unknown_binding, "injected_attacker_key_xyz"}} =
             Migrate.resume(
               world,
               Map.put(valid_cp, :env, Map.put(valid_cp.env, "injected_attacker_key_xyz", 0)),
               :fsm
             )

    # 8. Ill-typed binding (`"limit" => -5`) refused.
    assert {:error, {:invalid_binding, "limit", :nat, -5}} =
             Migrate.resume(
               world,
               Map.put(valid_cp, :env, %{"limit" => -5, "n" => 2}),
               :machine
             )

    # 9. Tampered evidence bound (`"n" => 9` when `"limit" => 3`, violating `n <= limit`) refused!
    assert {:error, {:bound_violation, "n", 9, 3}} =
             Migrate.resume(
               world,
               Map.put(valid_cp, :env, %{"limit" => 3, "n" => 9}),
               :machine
             )
  end
end
