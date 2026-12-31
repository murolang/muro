defmodule Muro.Synth.Numeric.HopperRunner do
  @moduledoc false

  # Book-driven native batched rollout runner for Q40 numeric synthesis inside
  # `mix muro.synth --on numeric`.
  #
  # Emits the passed Q40 numeric Muro environment book directly through
  # `Muro.Emit.Rust.render/3`, generates a Rust batch evaluator parameterized
  # strictly by the book's own `State`, `Action`, `StepOut`, `PolicyProg`,
  # `num-dims`, `obsAt`, `evalPolicy`, and `step` definitions (`mod muro_env;`),
  # verifies 0-ULP bit-exactness against Muro-emitted Elixir on startup, and
  # evaluates batches of factored `PolicyProg` trees across CPU threads via an
  # Erlang Port.
  #
  # Zero hand-written dynamics or feature evaluators: every observation calls
  # Muro's emitted `muro_env::obsAt`, every policy evaluation calls Muro's
  # emitted `muro_env::evalPolicy` (preserving the book's exact `evalLinSum`
  # fold order), and every physics step calls Muro's emitted `muro_env::step`.

  alias Muro.Emit.Rust
  alias Muro.Synth.Numeric.Host

  @runner_version "v2"

  @type term_spec :: {non_neg_integer(), integer()}
  @type feat_spec :: {[term_spec()], integer()}
  @type axis_prog ::
          {:leaf, integer()}
          | {:branch, feat_spec(), axis_prog(), axis_prog()}
  @type policy_prog ::
          {:q40_policy, [axis_prog()]}
          | {:hopper_policy, axis_prog(), axis_prog(), axis_prog()}

  @doc """
  Compile (or reuse cached) Muro-emitted Rust batch evaluator for a Q40 numeric
  environment book or opened `:q40` `Host`, verify 0-ULP bit-exactness against
  Muro-emitted Elixir, and start the worker Port.
  """
  def start(book_or_host, opts \\ [])

  def start(path, opts) when is_binary(path) and is_list(opts) do
    host_opts = Keyword.take(opts, [:fuel, :book])

    case Host.open(path, host_opts) do
      {:ok, %{mode: :q40} = host} ->
        start(host, opts)

      {:ok, _other_host} ->
        {:error, "book #{path} does not implement the Q40 numeric synthesis interface"}

      {:error, _kind, msg} ->
        {:error, msg}
    end
  end

  def start(%{mode: :q40} = host, opts) when is_list(opts) do
    threads = Keyword.get(opts, :threads, 2)
    verify_elixir = Keyword.get(opts, :verify_elixir, true)
    cache_root = Keyword.get(opts, :cache_root)
    t0 = System.monotonic_time(:millisecond)

    with :ok <- validate_unboxed_for_rust(host),
         {:ok, bin_path, compile_ms, cached?} <- ensure_binary(host, cache_root),
         {:ok, port} <- open_port(bin_path, threads) do
      runner = %{
        port: port,
        bin_path: bin_path,
        book_path: host.path,
        host: host,
        num_dims: host.num_dims,
        state_dims: host.state_dims,
        num_axes: host.policy_schema.num_axes,
        threads: threads,
        compile_ms: compile_ms,
        cached?: cached?,
        boot_ms: System.monotonic_time(:millisecond) - t0
      }

      if verify_elixir do
        case verify_zero_ulp(runner, host) do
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
  Evaluate a list of `PolicyProg`s across a list of Q40 start coordinate vectors
  (flat lists of `state_dims` signed integers, or `{q, v}` pairs) for up to
  `horizon` steps each on the Muro-emitted Rust worker.
  """
  def eval_batch(%{port: port}, policies, [], horizon)
      when is_port(port) and is_list(policies) and horizon >= 1 do
    {:error, "eval_batch requires at least one start state"}
  end

  def eval_batch(%{port: port, host: host} = runner, policies, starts, horizon)
      when is_port(port) and is_list(policies) and is_list(starts) and horizon >= 1 do
    t0 = System.monotonic_time(:millisecond)
    norm_starts = Enum.map(starts, &normalize_start/1)
    norm_policies = Enum.map(policies, &Host.normalize_q40_policy(&1, host.policy_schema))

    header = "BATCH #{length(norm_policies)} #{length(norm_starts)} #{horizon}\n"

    starts_io =
      Enum.map(norm_starts, fn coords ->
        [Enum.map_join(coords, " ", &Integer.to_string/1), "\n"]
      end)

    policies_io =
      Enum.map(norm_policies, fn pol ->
        [encode_policy(pol), "\n"]
      end)

    Port.command(port, [header, starts_io, policies_io])

    case recv_lines(port, length(norm_policies) + 1, []) do
      {:ok, [summary_line | rev_res]} ->
        steps_executed = parse_summary!(summary_line)

        results =
          rev_res
          |> Enum.reverse()
          |> Enum.map(&parse_result_line!(&1, runner.num_dims, runner.state_dims))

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
  Convert a numeric value to Q40 signed integer using `scale` (defaults to `2^40`).
  """
  def q40(x, scale \\ 1_099_511_627_776)
  def q40(x, scale) when is_float(x), do: round(x * scale)
  def q40(x, scale) when is_integer(x), do: x * scale

  @doc """
  Initial state coordinates of `host` as a flat list of `state_dims` signed Q40 integers.
  """
  def init_state_coords(%{mode: :q40, init_coords: coords}), do: coords

  @doc """
  Count predicate terms across all branch nodes in a `PolicyProg`.
  """
  def policy_size({:q40_policy, axes}) when is_list(axes) do
    Enum.reduce(axes, 0, fn ax, acc -> acc + axis_size(ax) end)
  end

  def policy_size({:hopper_policy, pt, pl, pf}) do
    axis_size(pt) + axis_size(pl) + axis_size(pf)
  end

  @doc """
  Maximum branching depth across all axes in a `PolicyProg` (0 for leaves only).
  """
  def policy_depth({:q40_policy, axes}) when is_list(axes) do
    axes |> Enum.map(&axis_depth/1) |> Enum.max(fn -> 0 end)
  end

  def policy_depth({:hopper_policy, pt, pl, pf}) do
    Enum.max([axis_depth(pt), axis_depth(pl), axis_depth(pf)])
  end

  @doc """
  Maximum branching depth of a single `AxisProg` (0 for a leaf).
  """
  def axis_depth({:leaf, _}), do: 0

  def axis_depth({:branch, _feat, yes, no}),
    do: 1 + max(axis_depth(yes), axis_depth(no))

  defp axis_size({:leaf, _}), do: 0

  defp axis_size({:branch, {terms, _thr}, yes, no}),
    do: max(length(terms), 1) + axis_size(yes) + axis_size(no)

  defp normalize_start({q, v}) when is_list(q) and is_list(v), do: q ++ v
  defp normalize_start(coords) when is_list(coords), do: coords

  defp validate_unboxed_for_rust(host) do
    vec_boxed =
      Enum.find(host.state_schema.fields, fn
        {:vec, _ty, _ctor, _atom, false, _n} -> true
        _ -> false
      end)

    cond do
      not host.sint_schema.unboxed? ->
        {:error, "Q40 Rust runner requires unboxed data SInt"}

      not host.state_schema.unboxed? ->
        {:error, "Q40 Rust runner requires unboxed data #{host.state_schema.type}"}

      vec_boxed != nil ->
        {:vec, vty, _, _, _, _} = vec_boxed
        {:error, "Q40 Rust runner requires unboxed data #{vty}"}

      true ->
        :ok
    end
  end

  # --- Binary build & caching -------------------------------------------------

  defp ensure_binary(host, cache_root) do
    erased = host.book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    case Rust.render(erased, "muro_env", []) do
      {:error, msg} ->
        {:error, msg}

      {:ok, rs_src} ->
        driver = rust_driver_source(host)

        hash =
          :crypto.hash(:sha256, [@runner_version, "\0", rs_src, "\0", driver])
          |> Base.encode16(case: :lower)
          |> binary_part(0, 16)

        root = cache_root || Path.join(System.tmp_dir!(), "muro_synth_q40_rust")
        cache_dir = Path.join(root, hash)
        bin_path = Path.join(cache_dir, "q40_eval")

        if File.regular?(bin_path) do
          {:ok, bin_path, 0, true}
        else
          compile_binary(cache_dir, bin_path, rs_src, driver)
        end
    end
  end

  defp compile_binary(cache_dir, bin_path, rs_src, driver) do
    t0 = System.monotonic_time(:millisecond)
    rand = :crypto.strong_rand_bytes(6) |> Base.encode16(case: :lower)
    build_id = "#{System.pid()}_#{System.unique_integer([:positive])}_#{rand}"
    tmp_dir = Path.join(cache_dir, "build_#{build_id}")
    env_rs_path = Path.join(tmp_dir, "muro_env.rs")
    driver_path = Path.join(tmp_dir, "driver.rs")
    tmp_bin = Path.join(tmp_dir, "q40_eval")

    with :ok <- file_op(fn -> File.mkdir_p(tmp_dir) end, tmp_dir) do
      try do
        with :ok <- file_op(fn -> File.write(env_rs_path, rs_src) end, env_rs_path),
             :ok <- file_op(fn -> File.write(driver_path, driver) end, driver_path) do
          case System.find_executable("rustc") do
            nil ->
              {:error, "rustc not found on PATH for Muro Rust synthesis runner"}

            rustc ->
              {out, code} =
                System.cmd(
                  rustc,
                  ["--edition=2021", "-O", driver_path, "-o", tmp_bin],
                  stderr_to_stdout: true
                )

              if code == 0 do
                case File.rename(tmp_bin, bin_path) do
                  :ok ->
                    {:ok, bin_path, System.monotonic_time(:millisecond) - t0, false}

                  {:error, reason} ->
                    if File.regular?(bin_path) do
                      {:ok, bin_path, System.monotonic_time(:millisecond) - t0, true}
                    else
                      {:error,
                       "could not install compiled runner at #{bin_path}: #{inspect(reason)}"}
                    end
                end
              else
                {:error, "rustc failed on Muro-emitted muro_env.rs:\n#{out}"}
              end
          end
        end
      after
        _ = File.rm_rf(tmp_dir)
      end
    end
  end

  defp file_op(fun, path) do
    case fun.() do
      :ok -> :ok
      {:error, reason} -> {:error, "could not write #{path}: #{inspect(reason)}"}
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
  # a short state-feedback rollout using the book's own `evalPolicy` and `step`.
  defp verify_zero_ulp(runner, host) do
    steps = min(15, host.horizon)
    pol = sample_crosscheck_policy(host)
    start = host.init_coords

    case eval_batch(runner, [pol], [start], steps) do
      {:error, reason} ->
        {:error, reason}

      {:ok, %{results: [rust_res]}} ->
        pol_term = host.encode_policy.(pol)
        s0 = host.mk_state.(start)

        {ex_st, ex_r, ex_steps} =
          Enum.reduce_while(1..steps, {s0, 0, 0}, fn _, {st, r_acc, cnt} ->
            act = host.eval_policy_term.(pol_term, st)
            out = host.step_raw.(st, act)
            {st2, r_q40, healthy} = host.unpack_step_out.(out)
            r_acc2 = r_acc + r_q40

            if healthy do
              {:cont, {st2, r_acc2, cnt + 1}}
            else
              {:halt, {st2, r_acc2, cnt}}
            end
          end)

        ex_coords = host.unpack_state.(ex_st)

        if rust_res.min_steps == ex_steps and
             rust_res.final_coords_q40 == ex_coords and
             rust_res.final_r_q40 == ex_r do
          :ok
        else
          {:error,
           "0-ULP cross-check failed between Muro Rust and Muro Elixir: " <>
             "rust=#{inspect(rust_res)} elixir=#{inspect({ex_steps, ex_coords, ex_r})}"}
        end
    end
  end

  defp sample_crosscheck_policy(host) do
    axes =
      host.policy_schema.axes
      |> Enum.with_index()
      |> Enum.map(fn {axis, idx} ->
        k = length(axis.ctors)
        c0 = 0
        c1 = k - 1
        d = rem(idx, host.num_dims)

        if rem(idx, 2) == 0 do
          {:branch, {[{d, host.scale}], 0}, {:leaf, c1}, {:leaf, c0}}
        else
          {:leaf, c0}
        end
      end)

    {:q40_policy, axes}
  end

  # --- Wire protocol ----------------------------------------------------------

  defp encode_policy({:q40_policy, axes}) do
    Enum.map_join(axes, " | ", &encode_axis/1)
  end

  defp encode_axis({:leaf, idx}), do: "L #{idx}"

  defp encode_axis({:branch, {terms, thr}, yes, no}) do
    t_str = Enum.map_join(terms, " ", fn {d, w} -> "#{d} #{w}" end)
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
        {:error, "Muro Rust Q40 runner exited unexpectedly with status #{status}"}
    after
      600_000 ->
        {:error, "Muro Rust Q40 runner timed out"}
    end
  end

  defp collect_full_line(port, chunks) do
    receive do
      {^port, {:data, {:eol, last}}} ->
        {:ok, IO.iodata_to_binary(Enum.reverse([last | chunks]))}

      {^port, {:data, {:noeol, more}}} ->
        collect_full_line(port, [more | chunks])

      {^port, {:exit_status, status}} ->
        {:error, "Muro Rust Q40 runner exited unexpectedly with status #{status}"}
    after
      600_000 ->
        {:error, "Muro Rust Q40 runner timed out"}
    end
  end

  defp parse_summary!("DONE " <> rest) do
    String.to_integer(String.trim(rest))
  end

  defp parse_result_line!(line, num_dims, state_dims) do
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

    {obs_toks, rest2} = Enum.split(rest, num_dims)
    {coord_toks, [r0_tok]} = Enum.split(rest2, state_dims)
    final_coords = Enum.map(coord_toks, &String.to_integer/1)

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
      final_coords_q40: final_coords,
      final_r_q40: String.to_integer(r0_tok)
    }
  end

  # --- Book-driven Rust driver linked against Muro-emitted `muro_env.rs` ------

  defp rust_driver_source(host) do
    ps = host.policy_schema
    ss = host.state_schema
    so = host.step_out_schema
    si = host.sint_schema

    state_ty_rs = Rust.source_id(ss.type)
    step_out_ty_rs = Rust.source_id(so.type)
    sint_ty_rs = Rust.source_id(si.type)
    sint_ctor_rs = Rust.source_id(si.ctor)
    axis_ty_rs = Rust.source_id(ps.leaf_arg_type)

    nil_fn_rs = Rust.source_id(ps.nil_ctor)
    cons_fn_rs = Rust.source_id(ps.cons_ctor)
    feat_fn_rs = Rust.source_id(ps.feat_ctor)
    leaf_fn_rs = Rust.source_id(ps.leaf_ctor)
    branch_fn_rs = Rust.source_id(ps.branch_ctor)
    prog_fn_rs = Rust.source_id(ps.prog_ctor)
    obs_fn_rs = Rust.source_id("obsAt")
    eval_pol_fn_rs = Rust.source_id("evalPolicy")
    step_fn_rs = Rust.source_id("step")

    axis_arms =
      ps.axes
      |> hd()
      |> Map.fetch!(:ctors)
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {ctor, idx} ->
        "        #{idx} => #{Rust.source_id(ctor)}(),"
      end)

    prog_args_rs =
      0..(ps.num_axes - 1)
      |> Enum.map_join(", ", fn i -> "axes[#{i}].clone()" end)

    pack_body = render_rust_pack_state(ss)
    unpack_body = render_rust_unpack_state(ss)
    unpack_out_body = render_rust_unpack_step_out(so)

    """
    #[allow(warnings)]
    mod muro_env;
    use muro_env::*;
    use std::io::{self, BufRead, BufWriter, Write};

    const NUM_DIMS: usize = #{host.num_dims};
    const STATE_DIMS: usize = #{host.state_dims};
    const NUM_AXES: usize = #{ps.num_axes};

    #[inline]
    fn to_sint(k: i64) -> #{sint_ty_rs} {
        if k < 0 {
            #{sint_ctor_rs}(true, k.unsigned_abs())
        } else {
            #{sint_ctor_rs}(false, k as u64)
        }
    }

    #[inline]
    fn from_sint(s: #{sint_ty_rs}) -> i64 {
        match s {
            #{sint_ty_rs}::#{sint_ctor_rs}(true, m) => -(m as i64),
            #{sint_ty_rs}::#{sint_ctor_rs}(false, m) => m as i64,
        }
    }

    #[inline]
    fn to_axis_ctor(idx: usize) -> #{axis_ty_rs} {
        match idx {
    #{axis_arms}
            other => panic!("unexpected axis constructor index {}", other),
        }
    }

    #[inline]
    fn pack_state(arr: &[i64; STATE_DIMS]) -> #{state_ty_rs} {
    #{pack_body}
    }

    #[inline]
    fn unpack_state(st: #{state_ty_rs}) -> [i64; STATE_DIMS] {
    #{unpack_body}
    }

    #[inline]
    fn unpack_step_out(out: #{step_out_ty_rs}) -> (#{state_ty_rs}, #{sint_ty_rs}, bool) {
    #{unpack_out_body}
    }

    fn parse_axis(toks: &[&str], pos: &mut usize) -> AxisProg {
        match toks[*pos] {
            "L" => {
                *pos += 1;
                let idx: usize = toks[*pos].parse().unwrap();
                *pos += 1;
                #{leaf_fn_rs}(to_axis_ctor(idx))
            }
            "B" => {
                *pos += 1;
                let n: usize = toks[*pos].parse().unwrap();
                *pos += 1;
                let mut pairs: Vec<(u64, i64)> = Vec::with_capacity(n);
                for _ in 0..n {
                    let d: u64 = toks[*pos].parse().unwrap();
                    let w: i64 = toks[*pos + 1].parse().unwrap();
                    *pos += 2;
                    pairs.push((d, w));
                }
                let mut terms = #{nil_fn_rs}();
                for &(d, w) in pairs.iter().rev() {
                    terms = #{cons_fn_rs}(d, to_sint(w), terms);
                }
                let thr: i64 = toks[*pos].parse().unwrap();
                *pos += 1;
                let yes = parse_axis(toks, pos);
                let no = parse_axis(toks, pos);
                #{branch_fn_rs}(#{feat_fn_rs}(terms, to_sint(thr)), yes, no)
            }
            other => panic!("unexpected token {}", other),
        }
    }

    fn parse_policy(line: &str) -> PolicyProg {
        let sections: Vec<&str> = line.split('|').collect();
        assert_eq!(sections.len(), NUM_AXES, "policy axis count mismatch");
        let mut axes = Vec::with_capacity(NUM_AXES);
        for sec in sections {
            let toks: Vec<&str> = sec.split_whitespace().collect();
            let mut pos = 0;
            axes.push(parse_axis(&toks, &mut pos));
        }
        #{prog_fn_rs}(#{prog_args_rs})
    }

    #[inline]
    fn read_obs(st: &#{state_ty_rs}) -> [i64; NUM_DIMS] {
        let mut obs = [0i64; NUM_DIMS];
        for k in 0..NUM_DIMS {
            obs[k] = from_sint(#{obs_fn_rs}(st.clone(), k as u64));
        }
        obs
    }

    fn eval_one_policy(pol: &PolicyProg, starts: &[[i64; STATE_DIMS]], horizon: usize) -> (String, u64) {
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
        let mut worst_fail_obs = [0i64; NUM_DIMS];
        let mut final_coords0 = [0i64; STATE_DIMS];
        let mut final_r0: i128 = 0;
        let mut total_exec: u64 = 0;

        for (si, st_arr) in starts.iter().enumerate() {
            let c0_init = st_arr[0];
            let mut st = pack_state(st_arr);
            let mut surv: usize = 0;
            let mut ret: i128 = 0;
            let mut fail_obs = [0i64; NUM_DIMS];

            for _ in 0..horizon {
                let act = #{eval_pol_fn_rs}(pol.clone(), st.clone());
                let out = #{step_fn_rs}(st, act);
                total_exec += 1;
                let (st2, r_s, h) = unpack_step_out(out);
                let r = from_sint(r_s) as i128;
                ret += r;
                st = st2;
                if h {
                    surv += 1;
                } else {
                    fail_obs = read_obs(&st);
                    break;
                }
            }

            if surv == horizon {
                fail_obs = read_obs(&st);
            } else {
                all_surv = false;
            }

            let final_coords = unpack_state(st);
            let dx = (final_coords[0] as i128) - (c0_init as i128);

            if si == 0 {
                final_coords0 = final_coords;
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
        for x in final_coords0 {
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
            assert!(n_starts > 0, "eval_batch requires at least one start state");

            let mut starts: Vec<[i64; STATE_DIMS]> = Vec::with_capacity(n_starts);
            for _ in 0..n_starts {
                let sl = lines.next().unwrap().unwrap();
                let mut arr = [0i64; STATE_DIMS];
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

  defp render_rust_pack_state(ss) do
    {args_rev, _offset} =
      Enum.reduce(ss.fields, {[], 0}, fn
        :sint, {acc, off} ->
          {["to_sint(arr[#{off}])" | acc], off + 1}

        {:vec, _vty, vctor, _vatom, _unb, n}, {acc, off} ->
          elems = Enum.map_join(off..(off + n - 1), ", ", &"to_sint(arr[#{&1}])")
          {["#{Rust.source_id(vctor)}(#{elems})" | acc], off + n}

        :u64, {acc, off} ->
          {["0u64" | acc], off}

        :nat, {acc, off} ->
          {["0u64" | acc], off}
      end)

    "    #{Rust.source_id(ss.ctor)}(#{Enum.join(Enum.reverse(args_rev), ", ")})"
  end

  defp render_rust_unpack_state(ss) do
    field_vars =
      ss.fields
      |> Enum.with_index()
      |> Enum.map(fn {field, idx} ->
        case field do
          :u64 -> "_f#{idx}"
          :nat -> "_f#{idx}"
          _ -> "f#{idx}"
        end
      end)

    outer_pat =
      "    let #{Rust.source_id(ss.type)}::#{Rust.source_id(ss.ctor)}(#{Enum.join(field_vars, ", ")}) = st;"

    {unpack_lines_rev, assigns_rev, _off} =
      ss.fields
      |> Enum.with_index()
      |> Enum.reduce({[], [], 0}, fn
        {:sint, idx}, {ul, asg, off} ->
          {ul, ["    out[#{off}] = from_sint(f#{idx});" | asg], off + 1}

        {{:vec, vty, vctor, _vatom, _unb, n}, idx}, {ul, asg, off} ->
          evars = Enum.map(0..(n - 1), &"v#{idx}_#{&1}")

          pat =
            "    let #{Rust.source_id(vty)}::#{Rust.source_id(vctor)}(#{Enum.join(evars, ", ")}) = f#{idx};"

          elem_assigns =
            evars
            |> Enum.with_index()
            |> Enum.map(fn {ev, k} -> "    out[#{off + k}] = from_sint(#{ev});" end)

          {[pat | ul], Enum.reverse(elem_assigns) ++ asg, off + n}

        {_other, _idx}, acc ->
          acc
      end)

    Enum.join(
      [outer_pat] ++
        Enum.reverse(unpack_lines_rev) ++
        ["    let mut out = [0i64; STATE_DIMS];"] ++
        Enum.reverse(assigns_rev) ++
        ["    out"],
      "\n"
    )
  end

  defp render_rust_unpack_step_out(so) do
    if so.state_fn && so.reward_fn && so.healthy_fn do
      "    (#{Rust.source_id(so.state_fn)}(out.clone()), #{Rust.source_id(so.reward_fn)}(out.clone()), #{Rust.source_id(so.healthy_fn)}(out))"
    else
      "    match out { #{Rust.source_id(so.type)}::#{Rust.source_id(so.ctor)}(f0, f1, f2) => (f#{so.state_idx}, f#{so.reward_idx}, f#{so.healthy_idx}) }"
    end
  end
end
