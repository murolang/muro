defmodule Muro.Synth.Numeric.HopperRunner do
  @moduledoc false

  # Native batched rollout runner for Q40 Hopper synthesis inside `mix muro.synth`.
  #
  # Emits the Muro environment book (`examples/rl_hopper.muro`) directly through
  # `Muro.emit_rust/2`, compiles a small generic Rust batch evaluator linked
  # against that verbatim emitted module (`mod rl_hopper;`), verifies 0-ULP
  # bit-exactness against Muro-emitted Elixir, and evaluates batches of generic
  # factored `PolicyProg` trees across CPU threads via an Erlang Port.
  #
  # Zero hand-written dynamics: every physics transition calls Muro's own
  # emitted `rl_hopper::stepDiscrete` and every linear predicate calls Muro's
  # own emitted `rl_hopper::{addS, subS, mulS, ltS}`.

  @scale 1_099_511_627_776
  @init_z_u 1_374_389_534_720
  @runner_version "v1"

  @type term_spec :: {non_neg_integer(), integer()}
  @type feat_spec :: {[term_spec()], integer()}
  @type axis_prog ::
          {:leaf, -1 | 0 | 1}
          | {:branch, feat_spec(), axis_prog(), axis_prog()}
  @type policy_prog :: {:hopper_policy, axis_prog(), axis_prog(), axis_prog()}

  @doc """
  Compile (or reuse cached) Muro-emitted Rust batch evaluator for `hopper_book_path`,
  verify 0-ULP bit-exactness against Muro-emitted Elixir, and start the worker Port.
  """
  def start(hopper_book_path, opts \\ []) when is_binary(hopper_book_path) do
    threads = Keyword.get(opts, :threads, 2)
    verify_elixir = Keyword.get(opts, :verify_elixir, true)
    t0 = System.monotonic_time(:millisecond)

    with {:ok, bin_path, compile_ms, cached?} <- ensure_binary(hopper_book_path),
         {:ok, port} <- open_port(bin_path, threads) do
      runner = %{
        port: port,
        bin_path: bin_path,
        book_path: Path.expand(hopper_book_path),
        threads: threads,
        compile_ms: compile_ms,
        cached?: cached?,
        boot_ms: System.monotonic_time(:millisecond) - t0
      }

      if verify_elixir do
        case verify_zero_ulp(runner) do
          :ok ->
            {:ok, runner}

          {:error, reason} ->
            stop(runner)
            {:error, reason}
        end
      else
        {:ok, runner}
      end
    end
  end

  @doc """
  Close the native Rust evaluator Port cleanly.
  """
  def stop(%{port: port}) when is_port(port) do
    try do
      Port.command(port, "QUIT\n")
      Port.close(port)
    catch
      _, _ -> :ok
    end

    :ok
  end

  def stop(_), do: :ok

  @doc """
  Evaluate a list of `PolicyProg`s across a list of Q40 start states (`{q6, v6}`)
  for up to `horizon` steps each on the Muro-emitted Rust worker.

  Returns `{:ok, %{results: [...], steps_executed: n, elapsed_ms: ms}}`.
  Each result map contains:
    * `:min_steps` - minimum healthy survival steps across all starts (0..horizon)
    * `:mean_steps` - float mean survival steps
    * `:min_return_q40` - minimum cumulative Q40 reward across starts
    * `:mean_return_q40` - float mean cumulative Q40 reward
    * `:min_dx_q40` - minimum net horizontal displacement (q0_end - q0_start) in Q40
    * `:mean_dx_q40` - float mean net horizontal displacement in Q40
    * `:all_survived` - true iff every start remained healthy for all `horizon` steps
    * `:worst_start_idx` - 0-based index of the start with shortest survival (ties: lowest return)
    * `:fail_step` - step index of first unhealthy transition on worst start (or `horizon`)
    * `:fail_obs_q40` - 11-element list of centered Q40 observations at `fail_step` (for CEGIS)
    * `:final_q_q40` - 6-element final qpos of start 0 (used for 0-ULP cross-checks)
    * `:final_v_q40` - 6-element final qvel of start 0
    * `:final_r_q40` - cumulative reward of start 0
  """
  def eval_batch(%{port: port}, policies, starts, horizon)
      when is_port(port) and is_list(policies) and is_list(starts) and horizon >= 1 do
    t0 = System.monotonic_time(:millisecond)

    header = "BATCH #{length(policies)} #{length(starts)} #{horizon}\n"

    starts_io =
      Enum.map(starts, fn {q6, v6} ->
        [Enum.map_join(q6 ++ v6, " ", &Integer.to_string/1), "\n"]
      end)

    policies_io =
      Enum.map(policies, fn pol ->
        [encode_policy(pol), "\n"]
      end)

    Port.command(port, [header, starts_io, policies_io])

    case recv_lines(port, length(policies) + 1, []) do
      {:ok, [summary_line | rev_res]} ->
        steps_executed = parse_summary!(summary_line)
        results = rev_res |> Enum.reverse() |> Enum.map(&parse_result_line!/1)
        elapsed_ms = max(System.monotonic_time(:millisecond) - t0, 1)

        {:ok,
         %{
           results: results,
           steps_executed: steps_executed,
           elapsed_ms: elapsed_ms
         }}

      {:error, reason} ->
        {:error, reason}
    end
  end

  @doc """
  Convert a float list (for start offsets) to Q40 signed integers.
  """
  def q40(x) when is_float(x), do: round(x * @scale)
  def q40(x) when is_integer(x), do: x * @scale

  @doc """
  Exact rest initial state `initHopperState` as `{q6, v6}` in Q40.
  """
  def init_state_q40 do
    {[0, @init_z_u, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]}
  end

  @doc """
  Count predicate branch nodes in a `PolicyProg`.
  """
  def policy_size({:hopper_policy, pt, pl, pf}) do
    axis_size(pt) + axis_size(pl) + axis_size(pf)
  end

  defp axis_size({:leaf, _}), do: 0

  defp axis_size({:branch, {terms, _thr}, yes, no}),
    do: max(length(terms), 1) + axis_size(yes) + axis_size(no)

  # --- Binary build & caching -------------------------------------------------

  defp ensure_binary(hopper_book_path) do
    abs_book = Path.expand(hopper_book_path)
    src = File.read!(abs_book)
    driver = rust_driver_source()

    hash =
      :crypto.hash(:sha256, [@runner_version, "\0", src, "\0", driver])
      |> Base.encode16(case: :lower)
      |> binary_part(0, 16)

    cache_dir = Path.join([System.tmp_dir!(), "muro_synth_hopper_rust", hash])
    bin_path = Path.join(cache_dir, "hopper_eval")

    if File.regular?(bin_path) do
      {:ok, bin_path, 0, true}
    else
      t0 = System.monotonic_time(:millisecond)
      File.mkdir_p!(cache_dir)

      case emit_rust_into(abs_book, Path.join(cache_dir, "rl_hopper.rs")) do
        :ok ->
          driver_path = Path.join(cache_dir, "driver.rs")
          File.write!(driver_path, driver)
          rustc = System.find_executable("rustc")

          if is_nil(rustc) do
            {:error, "rustc not found on PATH for Muro Rust synthesis runner"}
          else
            tmp_bin = bin_path <> ".tmp.#{System.unique_integer([:positive])}"

            {out, code} =
              System.cmd(
                rustc,
                ["--edition=2021", "-O", driver_path, "-o", tmp_bin],
                stderr_to_stdout: true
              )

            if code == 0 do
              File.rename!(tmp_bin, bin_path)
              {:ok, bin_path, System.monotonic_time(:millisecond) - t0, false}
            else
              File.rm(tmp_bin)
              {:error, "rustc failed on Muro-emitted rl_hopper.rs:\n#{out}"}
            end
          end

        {:error, msg} ->
          {:error, msg}
      end
    end
  end

  defp emit_rust_into(abs_book, dest_rs) do
    with {:ok, book} <- Muro.Load.file(abs_book, []),
         erased = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book(),
         {:ok, rs_src} <- Muro.Emit.Rust.render(erased, "rl_hopper", []) do
      File.write!(dest_rs, rs_src)
      :ok
    end
  end

  defp open_port(bin_path, threads) do
    nice = System.find_executable("nice")

    {exe, args} =
      if is_binary(nice) do
        {nice, ["-n", "5", bin_path, Integer.to_string(threads)]}
      else
        {bin_path, [Integer.to_string(threads)]}
      end

    port =
      Port.open({:spawn_executable, exe}, [
        :binary,
        :exit_status,
        {:line, 65_536},
        {:args, args}
      ])

    {:ok, port}
  end

  # Verify 0-ULP agreement between Muro-emitted Rust and Muro-emitted Elixir on
  # a 15-step state-feedback rollout touching both flight and floor contact.
  defp verify_zero_ulp(runner) do
    mod_name = Module.concat(__MODULE__, "Xchk#{System.unique_integer([:positive])}")
    {:ok, ex_src} = Muro.emit_file(runner.book_path, mod_name)
    [{mod, _}] = Code.compile_string(ex_src)

    pol =
      {:hopper_policy, {:branch, {[{1, @scale}], 0}, {:leaf, 1}, {:leaf, -1}}, {:leaf, -1},
       {:branch, {[{6, @scale}], 0}, {:leaf, 1}, {:leaf, 0}}}

    start = init_state_q40()

    {:ok, %{results: [rust_res]}} = eval_batch(runner, [pol], [start], 15)

    # Run the exact same 15 steps on Muro-emitted Elixir using the exact same Q40 ops.
    to_s = fn k -> if k < 0, do: {:sInt, true, -k}, else: {:sInt, false, k} end

    from_s = fn
      {:sInt, false, m} -> m
      {:sInt, true, m} -> -m
    end

    to_t = fn
      -1 -> :tNeg
      0 -> :tZero
      1 -> :tPos
    end

    init_z_s = {:sInt, false, @init_z_u}

    eval_axis = fn
      {:leaf, t}, _s, _rec ->
        to_t.(t)

      {:branch, {terms, thr}, yes, no}, s, rec ->
        {:hopperState, q, v, _} = s

        obs = fn d ->
          case d do
            0 -> mod.subS(elem(q, 2), init_z_s)
            1 -> elem(q, 3)
            2 -> elem(q, 4)
            3 -> elem(q, 5)
            4 -> elem(q, 6)
            5 -> elem(v, 1)
            6 -> elem(v, 2)
            7 -> elem(v, 3)
            8 -> elem(v, 4)
            9 -> elem(v, 5)
            10 -> elem(v, 6)
          end
        end

        acc =
          Enum.reduce(terms, {:sInt, false, 0}, fn {d, w}, a ->
            mod.addS(a, mod.mulS(to_s.(w), obs.(d)))
          end)

        if mod.ltS(acc, to_s.(thr)), do: rec.(yes, s, rec), else: rec.(no, s, rec)
    end

    {:hopper_policy, pt, pl, pf} = pol

    {ex_st, ex_r, ex_steps} =
      Enum.reduce_while(1..15, {mod.initHopperState(), 0, 0}, fn _, {st, r_acc, cnt} ->
        act =
          {:mkAct, eval_axis.(pt, st, eval_axis), eval_axis.(pl, st, eval_axis),
           eval_axis.(pf, st, eval_axis)}

        {:hopperStepOut, st2, r, h} = mod.stepDiscrete(st, act)
        r_acc2 = r_acc + from_s.(r)
        if h, do: {:cont, {st2, r_acc2, cnt + 1}}, else: {:halt, {st2, r_acc2, cnt}}
      end)

    {:hopperState, ex_q, ex_v, _} = ex_st
    ex_q_ints = ex_q |> Tuple.to_list() |> tl() |> Enum.map(from_s)
    ex_v_ints = ex_v |> Tuple.to_list() |> tl() |> Enum.map(from_s)

    if rust_res.min_steps == ex_steps and
         rust_res.final_q_q40 == ex_q_ints and
         rust_res.final_v_q40 == ex_v_ints and
         rust_res.final_r_q40 == ex_r do
      :ok
    else
      {:error,
       "0-ULP cross-check failed between Muro Rust and Muro Elixir: rust=#{inspect(rust_res)} elixir=#{inspect({ex_steps, ex_q_ints, ex_v_ints, ex_r})}"}
    end
  end

  # --- Wire protocol ----------------------------------------------------------

  defp encode_policy({:hopper_policy, pt, pl, pf}) do
    Enum.join([encode_axis(pt), encode_axis(pl), encode_axis(pf)], " | ")
  end

  defp encode_axis({:leaf, t}), do: "L #{t}"

  defp encode_axis({:branch, {terms, thr}, yes, no}) do
    t_str =
      Enum.map_join(terms, " ", fn {d, w} -> "#{d} #{w}" end)

    "B #{length(terms)} #{t_str} #{thr} #{encode_axis(yes)} #{encode_axis(no)}"
  end

  defp recv_lines(_port, 0, acc), do: {:ok, acc}

  defp recv_lines(port, remaining, acc) do
    receive do
      {^port, {:data, {:eol, line}}} ->
        recv_lines(port, remaining - 1, [line | acc])

      {^port, {:data, {:noeol, chunk}}} ->
        case collect_full_line(port, [chunk]) do
          {:ok, line} -> recv_lines(port, remaining - 1, [line | acc])
          err -> err
        end

      {^port, {:exit_status, status}} ->
        {:error, "Muro Rust Hopper runner exited unexpectedly with status #{status}"}
    after
      600_000 ->
        {:error, "Muro Rust Hopper runner timed out"}
    end
  end

  defp collect_full_line(port, chunks) do
    receive do
      {^port, {:data, {:eol, last}}} ->
        {:ok, IO.iodata_to_binary(Enum.reverse([last | chunks]))}

      {^port, {:data, {:noeol, more}}} ->
        collect_full_line(port, [more | chunks])

      {^port, {:exit_status, status}} ->
        {:error, "Muro Rust Hopper runner exited unexpectedly with status #{status}"}
    after
      600_000 ->
        {:error, "Muro Rust Hopper runner timed out"}
    end
  end

  defp parse_summary!("DONE " <> rest) do
    String.to_integer(String.trim(rest))
  end

  defp parse_result_line!(line) do
    parts = String.split(line)

    [
      min_steps,
      mean_steps_x1000,
      min_ret,
      mean_ret,
      min_dx,
      mean_dx,
      all_surv,
      worst_idx,
      fail_step | rest
    ] = parts

    {obs_toks, rest2} = Enum.split(rest, 11)
    {q_toks, rest3} = Enum.split(rest2, 6)
    {v_toks, [r0_tok]} = Enum.split(rest3, 6)

    %{
      min_steps: String.to_integer(min_steps),
      mean_steps: String.to_integer(mean_steps_x1000) / 1000.0,
      min_return_q40: String.to_integer(min_ret),
      mean_return_q40: String.to_integer(mean_ret),
      min_dx_q40: String.to_integer(min_dx),
      mean_dx_q40: String.to_integer(mean_dx),
      all_survived: all_surv == "1",
      worst_start_idx: String.to_integer(worst_idx),
      fail_step: String.to_integer(fail_step),
      fail_obs_q40: Enum.map(obs_toks, &String.to_integer/1),
      final_q_q40: Enum.map(q_toks, &String.to_integer/1),
      final_v_q40: Enum.map(v_toks, &String.to_integer/1),
      final_r_q40: String.to_integer(r0_tok)
    }
  end

  # --- Generic Rust driver linked against Muro-emitted `rl_hopper.rs` ---------

  defp rust_driver_source do
    ~S"""
    #[allow(warnings)]
    mod rl_hopper;
    use rl_hopper::*;
    use std::io::{self, BufRead, BufWriter, Write};

    const INIT_Z_U: u64 = 1_374_389_534_720;

    #[derive(Clone)]
    struct LinFeat {
        terms: Vec<(usize, SInt)>,
        thr: SInt,
    }

    #[derive(Clone)]
    enum AxisProg {
        Leaf(i8),
        Branch(LinFeat, Box<AxisProg>, Box<AxisProg>),
    }

    #[derive(Clone)]
    struct PolicyProg {
        thigh: AxisProg,
        leg: AxisProg,
        foot: AxisProg,
    }

    #[inline]
    fn to_sint(k: i64) -> SInt {
        if k < 0 {
            sInt(true, k.unsigned_abs())
        } else {
            sInt(false, k as u64)
        }
    }

    #[inline]
    fn from_sint(s: SInt) -> i64 {
        match s {
            SInt::sInt(true, m) => -(m as i64),
            SInt::sInt(false, m) => m as i64,
        }
    }

    #[inline]
    fn to_torque(t: i8) -> JointTorque {
        match t {
            -1 => tNeg(),
            0 => tZZero(),
            _ => tPos(),
        }
    }

    #[inline]
    fn state_obs(st: HopperState) -> [SInt; 11] {
        let Vec6::vec6(_q0, q1, q2, q3, q4, q5) = hopperQpos(st);
        let Vec6::vec6(v0, v1, v2, v3, v4, v5) = hopperQvel(st);
        let init_z = sInt(false, INIT_Z_U);
        [subS(q1, init_z), q2, q3, q4, q5, v0, v1, v2, v3, v4, v5]
    }

    #[inline]
    fn eval_feat(f: &LinFeat, obs: &[SInt; 11]) -> bool {
        let mut acc = sInt(false, 0);
        for &(d, w) in &f.terms {
            acc = addS(acc, mulS(w, obs[d]));
        }
        ltS(acc, f.thr)
    }

    #[inline]
    fn eval_axis(p: &AxisProg, obs: &[SInt; 11]) -> JointTorque {
        match p {
            AxisProg::Leaf(t) => to_torque(*t),
            AxisProg::Branch(f, yes, no) => {
                if eval_feat(f, obs) {
                    eval_axis(yes, obs)
                } else {
                    eval_axis(no, obs)
                }
            }
        }
    }

    #[inline]
    fn eval_policy(p: &PolicyProg, st: HopperState) -> Action {
        let obs = state_obs(st);
        mkAct(
            eval_axis(&p.thigh, &obs),
            eval_axis(&p.leg, &obs),
            eval_axis(&p.foot, &obs),
        )
    }

    fn parse_axis(toks: &[&str], pos: &mut usize) -> AxisProg {
        match toks[*pos] {
            "L" => {
                *pos += 1;
                let t: i8 = toks[*pos].parse().unwrap();
                *pos += 1;
                AxisProg::Leaf(t)
            }
            "B" => {
                *pos += 1;
                let n: usize = toks[*pos].parse().unwrap();
                *pos += 1;
                let mut terms = Vec::with_capacity(n);
                for _ in 0..n {
                    let d: usize = toks[*pos].parse().unwrap();
                    let w: i64 = toks[*pos + 1].parse().unwrap();
                    *pos += 2;
                    terms.push((d, to_sint(w)));
                }
                let thr: i64 = toks[*pos].parse().unwrap();
                *pos += 1;
                let yes = Box::new(parse_axis(toks, pos));
                let no = Box::new(parse_axis(toks, pos));
                AxisProg::Branch(LinFeat { terms, thr: to_sint(thr) }, yes, no)
            }
            other => panic!("unexpected token {}", other),
        }
    }

    fn parse_policy(line: &str) -> PolicyProg {
        let sections: Vec<&str> = line.split('|').collect();
        let mut axes = Vec::with_capacity(3);
        for sec in sections {
            let toks: Vec<&str> = sec.split_whitespace().collect();
            let mut pos = 0;
            axes.push(parse_axis(&toks, &mut pos));
        }
        PolicyProg {
            thigh: axes[0].clone(),
            leg: axes[1].clone(),
            foot: axes[2].clone(),
        }
    }

    fn eval_one_policy(pol: &PolicyProg, starts: &[[i64; 12]], horizon: usize) -> (String, u64) {
        let n_starts = starts.len();
        let mut min_steps = usize::MAX;
        let mut sum_steps: u64 = 0;
        let mut min_ret = i128::MAX;
        let mut sum_ret: i128 = 0;
        let mut min_dx = i128::MAX;
        let mut sum_dx: i128 = 0;
        let mut all_surv = true;
        let mut worst_idx: usize = 0;
        let mut worst_steps = usize::MAX;
        let mut worst_ret = i128::MAX;
        let mut worst_fail_obs = [0i64; 11];
        let mut final_q0 = [0i64; 6];
        let mut final_v0 = [0i64; 6];
        let mut final_r0: i128 = 0;
        let mut total_exec: u64 = 0;

        for (si, st_arr) in starts.iter().enumerate() {
            let q0_init = st_arr[0];
            let mut st = hopperState(
                vec6(
                    to_sint(st_arr[0]),
                    to_sint(st_arr[1]),
                    to_sint(st_arr[2]),
                    to_sint(st_arr[3]),
                    to_sint(st_arr[4]),
                    to_sint(st_arr[5]),
                ),
                vec6(
                    to_sint(st_arr[6]),
                    to_sint(st_arr[7]),
                    to_sint(st_arr[8]),
                    to_sint(st_arr[9]),
                    to_sint(st_arr[10]),
                    to_sint(st_arr[11]),
                ),
                0u64,
            );
            let mut surv: usize = 0;
            let mut ret: i128 = 0;
            let mut fail_obs = [0i64; 11];

            for _ in 0..horizon {
                let act = eval_policy(pol, st);
                let out = stepDiscrete(st, act);
                total_exec += 1;
                let st2 = stepOutState(out);
                let r = from_sint(stepOutReward(out)) as i128;
                let h = stepOutHealthy(out);
                ret += r;
                st = st2;
                if h {
                    surv += 1;
                } else {
                    let o = state_obs(st);
                    for k in 0..11 {
                        fail_obs[k] = from_sint(o[k]);
                    }
                    break;
                }
            }

            if surv == horizon {
                let o = state_obs(st);
                for k in 0..11 {
                    fail_obs[k] = from_sint(o[k]);
                }
            } else {
                all_surv = false;
            }

            let Vec6::vec6(fq0, fq1, fq2, fq3, fq4, fq5) = hopperQpos(st);
            let Vec6::vec6(fv0, fv1, fv2, fv3, fv4, fv5) = hopperQvel(st);
            let dx = (from_sint(fq0) as i128) - (q0_init as i128);

            if si == 0 {
                final_q0 = [
                    from_sint(fq0),
                    from_sint(fq1),
                    from_sint(fq2),
                    from_sint(fq3),
                    from_sint(fq4),
                    from_sint(fq5),
                ];
                final_v0 = [
                    from_sint(fv0),
                    from_sint(fv1),
                    from_sint(fv2),
                    from_sint(fv3),
                    from_sint(fv4),
                    from_sint(fv5),
                ];
                final_r0 = ret;
            }

            if surv < min_steps {
                min_steps = surv;
            }
            sum_steps += surv as u64;
            if ret < min_ret {
                min_ret = ret;
            }
            sum_ret += ret;
            if dx < min_dx {
                min_dx = dx;
            }
            sum_dx += dx;

            if surv < worst_steps || (surv == worst_steps && ret < worst_ret) {
                worst_steps = surv;
                worst_ret = ret;
                worst_idx = si;
                worst_fail_obs = fail_obs;
            }
        }

        let mean_steps_x1000 = (sum_steps * 1000) / (n_starts as u64);
        let mean_ret = sum_ret / (n_starts as i128);
        let mean_dx = sum_dx / (n_starts as i128);

        let mut s = format!(
            "{} {} {} {} {} {} {} {} {}",
            min_steps,
            mean_steps_x1000,
            min_ret,
            mean_ret,
            min_dx,
            mean_dx,
            if all_surv { 1 } else { 0 },
            worst_idx,
            worst_steps
        );
        for x in worst_fail_obs {
            s.push(' ');
            s.push_str(&x.to_string());
        }
        for x in final_q0 {
            s.push(' ');
            s.push_str(&x.to_string());
        }
        for x in final_v0 {
            s.push(' ');
            s.push_str(&x.to_string());
        }
        s.push(' ');
        s.push_str(&final_r0.to_string());
        (s, total_exec)
    }

    fn main() {
        let threads: usize = std::env::args()
            .nth(1)
            .and_then(|s| s.parse().ok())
            .unwrap_or(2)
            .max(1);

        let stdin = io::stdin();
        let mut lines = stdin.lock().lines();
        let stdout = io::stdout();
        let mut out = BufWriter::new(stdout.lock());

        while let Some(Ok(line)) = lines.next() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            if trimmed == "QUIT" {
                break;
            }
            let hdr: Vec<&str> = trimmed.split_whitespace().collect();
            if hdr.is_empty() || hdr[0] != "BATCH" {
                panic!("bad command: {}", trimmed);
            }
            let n_pols: usize = hdr[1].parse().unwrap();
            let n_starts: usize = hdr[2].parse().unwrap();
            let horizon: usize = hdr[3].parse().unwrap();

            let mut starts: Vec<[i64; 12]> = Vec::with_capacity(n_starts);
            for _ in 0..n_starts {
                let sl = lines.next().unwrap().unwrap();
                let mut arr = [0i64; 12];
                for (k, tok) in sl.split_whitespace().enumerate() {
                    arr[k] = tok.parse().unwrap();
                }
                starts.push(arr);
            }

            let mut pols: Vec<PolicyProg> = Vec::with_capacity(n_pols);
            for _ in 0..n_pols {
                let pl = lines.next().unwrap().unwrap();
                pols.push(parse_policy(&pl));
            }

            let mut results: Vec<String> = vec![String::new(); n_pols];
            let mut total_steps: u64 = 0;

            if threads == 1 || n_pols <= 1 {
                for (i, pol) in pols.iter().enumerate() {
                    let (r, st) = eval_one_policy(pol, &starts, horizon);
                    results[i] = r;
                    total_steps += st;
                }
            } else {
                let chunk = (n_pols + threads - 1) / threads;
                let starts_ref = &starts;
                let pols_ref = &pols;
                let mut partial: Vec<(usize, Vec<String>, u64)> = Vec::new();
                std::thread::scope(|s| {
                    let mut handles = Vec::new();
                    for t in 0..threads {
                        let lo = t * chunk;
                        if lo >= n_pols {
                            break;
                        }
                        let hi = ((t + 1) * chunk).min(n_pols);
                        handles.push(s.spawn(move || {
                            let mut local = Vec::with_capacity(hi - lo);
                            let mut local_steps: u64 = 0;
                            for i in lo..hi {
                                let (r, st) = eval_one_policy(&pols_ref[i], starts_ref, horizon);
                                local.push(r);
                                local_steps += st;
                            }
                            (lo, local, local_steps)
                        }));
                    }
                    for h in handles {
                        partial.push(h.join().unwrap());
                    }
                });
                for (lo, local, st) in partial {
                    total_steps += st;
                    for (k, r) in local.into_iter().enumerate() {
                        results[lo + k] = r;
                    }
                }
            }

            for r in results {
                writeln!(out, "{}", r).unwrap();
            }
            writeln!(out, "DONE {}", total_steps).unwrap();
            out.flush().unwrap();
        }
    }
    """
  end
end
