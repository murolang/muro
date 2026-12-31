defmodule Muro.RlGridGpuTest do
  @moduledoc """
  Runs the batched GPU RL rollout (policy kernel + step kernels) emitted from
  `examples/rl_grid_policy.muro` on a live wgpu adapter, across batch sizes
  0, 12, 64, 65, 256, and 4096 parallel environments, and checks that every
  lane matches the CPU reference and reaches the goal in exact shortest-path
  steps. A missing adapter skips the live execution.
  """

  use ExUnit.Case, async: false

  @moduletag :gpu
  @moduletag timeout: 1_200_000

  @policy_path "examples/rl_grid_policy.muro"
  @valid_cells [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15]
  @expected_dists %{
    0 => 6,
    2 => 4,
    3 => 5,
    4 => 5,
    6 => 3,
    7 => 4,
    8 => 4,
    9 => 3,
    10 => 2,
    12 => 5,
    14 => 1,
    15 => 0
  }

  test "batched GPU RL rollout reaches goal in exact shortest-path steps on all lanes" do
    dir = Path.join(System.tmp_dir!(), "muro_rl_gpu_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)

    assert {:ok, _} = Muro.emit_wgsl(@policy_path, out: dir)
    File.mkdir_p!(Path.join(dir, "src/bin"))
    File.write!(Path.join(dir, "src/bin/gpu_rollout.rs"), runner())

    target = Path.join(Muro.TestTmp.shared_dir(), "muro_gpu_target")
    File.mkdir_p!(target)
    env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target) |> Map.to_list()

    case System.cmd("cargo", ["clippy", "--version"], cd: dir, stderr_to_stdout: true, env: env) do
      {_, 0} ->
        {clippy_out, clippy_status} =
          System.cmd(
            "cargo",
            ["clippy", "--all-targets", "--", "-D", "warnings"],
            cd: dir,
            stderr_to_stdout: true,
            env: env
          )

        assert clippy_status == 0, clippy_out

      _ ->
        :ok
    end

    {out, status} =
      System.cmd(
        "cargo",
        ["run", "--quiet", "--release", "--bin", "gpu_rollout"],
        cd: dir,
        stderr_to_stdout: true,
        env: env
      )

    if status == 2 or String.contains?(out, "skipped: no adapter") do
      IO.puts(:stderr, "skipped: no adapter found")
    else
      assert status == 0, out

      for line <- String.split(out, "\n", trim: true),
          String.starts_with?(line, "adapter: ") or String.starts_with?(line, "device_type: ") or
            String.starts_with?(line, "backend: ") do
        IO.puts(line)
      end

      assert out =~ "TRANSITIONS_48_OK"
      assert out =~ "OOB_ACTIONS_OK"

      for n <- [0, 12, 64, 65, 256, 4096] do
        assert out =~ "BATCH_OK #{n}"
      end

      assert out =~ "INIT_OK 4096"

      for s <- @valid_cells do
        d = Map.fetch!(@expected_dists, s)
        assert out =~ "LANE12 start=#{s} steps=#{d} return=#{-d}"
      end
    end
  end

  defp runner do
    """
    const VALID_CELLS: [u32; 12] = [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15];
    const GOAL: u32 = 15;

    fn is_wall(s: u32) -> bool {
        matches!(s, 1 | 5 | 11 | 13)
    }

    fn expected_dist(s: u32) -> u32 {
        match s {
            0 => 6,
            2 => 4,
            3 => 5,
            4 => 5,
            6 => 3,
            7 => 4,
            8 => 4,
            9 => 3,
            10 => 2,
            12 => 5,
            14 => 1,
            15 => 0,
            _ => unreachable!("invalid cell"),
        }
    }

    fn ref_step(s: u32, a: u32) -> (u32, f32, u32) {
        if s == GOAL {
            return (GOAL, 0.0, 1);
        }
        let row = s / 4;
        let col = s % 4;
        let (nr, nc) = match a {
            0 => (row.saturating_sub(1), col),
            1 => ((row + 1).min(3), col),
            2 => (row, col.saturating_sub(1)),
            3 => (row, (col + 1).min(3)),
            _ => (row, col),
        };
        let cand = nr * 4 + nc;
        let ns = if is_wall(cand) { s } else { cand };
        let done = if ns == GOAL { 1 } else { 0 };
        (ns, -1.0, done)
    }

    // Mesa llvmpipe (LLVM 20) may compile `select(-1.0, 0.0, cond)` to
    // `-f32(!cond)`, producing `-0.0` (`0x80000000`) when `cond` is true.
    // Normalize signed zero before bit-exact comparison; non-zero floats
    // (such as `-1.0`) and NaN remain checked bit-for-bit.
    fn norm_zero_bits(x: f32) -> u32 {
        if x == 0.0 {
            0.0f32.to_bits()
        } else {
            x.to_bits()
        }
    }

    fn main() {
        let Some(gpu) = rl_grid_policy::Gpu::open() else {
            eprintln!("skipped: no adapter found");
            std::process::exit(2);
        };

        // 1. Verify all 48 (valid_state, action) transitions on the GPU.
        let mut t_states = Vec::with_capacity(48);
        let mut t_actions = Vec::with_capacity(48);
        for &s in &VALID_CELLS {
            for a in 0..4u32 {
                t_states.push(s);
                t_actions.push(a);
            }
        }
        let gpu_next = rl_grid_policy::batchNextStates(&gpu, &t_states, &t_actions).expect("next");
        let gpu_rew = rl_grid_policy::batchRewards(&gpu, &t_states, &t_actions).expect("rew");
        let gpu_rew_code =
            rl_grid_policy::batchRewardCodes(&gpu, &t_states, &t_actions).expect("rew_code");
        let gpu_done = rl_grid_policy::batchDones(&gpu, &t_states, &t_actions).expect("done");
        for i in 0..48 {
            let (es, er, ed) = ref_step(t_states[i], t_actions[i]);
            let ec = if t_states[i] == GOAL { 0u32 } else { 1u32 };
            assert_eq!(gpu_next[i], es, "next mismatch at index {i}");
            assert_eq!(norm_zero_bits(gpu_rew[i]), norm_zero_bits(er), "reward mismatch at index {i}");
            assert_eq!(gpu_rew_code[i], ec, "reward code mismatch at index {i}");
            assert_eq!(gpu_done[i], ed, "done mismatch at index {i}");
        }
        println!("TRANSITIONS_48_OK");

        // 1b. Verify out-of-range actions (a >= 4) leave state unchanged and
        // reward depends only on whether the current state is the goal.
        let oob_acts: [u32; 5] = [4, 5, 7, 255, u32::MAX];
        let mut oob_s = Vec::with_capacity(VALID_CELLS.len() * oob_acts.len());
        let mut oob_a = Vec::with_capacity(VALID_CELLS.len() * oob_acts.len());
        for &s in &VALID_CELLS {
            for &a in &oob_acts {
                oob_s.push(s);
                oob_a.push(a);
            }
        }
        let oob_next = rl_grid_policy::batchNextStates(&gpu, &oob_s, &oob_a).expect("oob_next");
        let oob_rew = rl_grid_policy::batchRewards(&gpu, &oob_s, &oob_a).expect("oob_rew");
        let oob_code = rl_grid_policy::batchRewardCodes(&gpu, &oob_s, &oob_a).expect("oob_code");
        let oob_done = rl_grid_policy::batchDones(&gpu, &oob_s, &oob_a).expect("oob_done");
        for i in 0..oob_s.len() {
            let s = oob_s[i];
            let er: f32 = if s == GOAL { 0.0 } else { -1.0 };
            let ec: u32 = if s == GOAL { 0 } else { 1 };
            let ed: u32 = if s == GOAL { 1 } else { 0 };
            assert_eq!(oob_next[i], s, "oob next mismatch at index {i}");
            assert_eq!(norm_zero_bits(oob_rew[i]), norm_zero_bits(er), "oob reward mismatch at index {i}");
            assert_eq!(oob_code[i], ec, "oob reward code mismatch at index {i}");
            assert_eq!(oob_done[i], ed, "oob done mismatch at index {i}");
        }
        println!("OOB_ACTIONS_OK");

        // 2. Verify batchInitStart on 4096 parallel environments.
        let init_4096 = rl_grid_policy::batchInitStart(&gpu, 4096).expect("init");
        assert_eq!(init_4096.len(), 4096);
        assert!(init_4096.iter().all(|&s| s == 0));
        println!("INIT_OK 4096");

        // 3. Full GPU batched rollouts (policy kernel -> step kernels) across sizes.
        for n in [0usize, 12, 64, 65, 256, 4096] {
            let starts: Vec<u32> = (0..n).map(|i| VALID_CELLS[i % VALID_CELLS.len()]).collect();
            let mut states = starts.clone();
            let mut reached: Vec<Option<u32>> = starts
                .iter()
                .map(|&s| if s == GOAL { Some(0) } else { None })
                .collect();
            let mut total_return: Vec<f32> = vec![0.0; n];

            for step in 1..=8u32 {
                let actions = rl_grid_policy::batchPolicy(&gpu, &states).expect("policy");
                let rewards = rl_grid_policy::batchRewards(&gpu, &states, &actions).expect("rewards");
                let dones = rl_grid_policy::batchDones(&gpu, &states, &actions).expect("dones");
                let nexts = rl_grid_policy::batchNextStates(&gpu, &states, &actions).expect("nexts");

                for i in 0..n {
                    let s = states[i];
                    let ns = nexts[i];
                    let r = rewards[i];
                    let d = dones[i];
                    assert!(ns < 16 && !is_wall(ns), "invalid state {ns}");
                    assert_eq!(d, if ns == GOAL { 1 } else { 0 }, "done mismatch");
                    let exp_r: f32 = if s == GOAL { 0.0 } else { -1.0 };
                    assert_eq!(norm_zero_bits(r), norm_zero_bits(exp_r), "reward bits mismatch");
                    if s == GOAL {
                        assert_eq!(ns, GOAL, "goal not absorbing");
                    }
                    total_return[i] += r;
                    if reached[i].is_none() && ns == GOAL {
                        reached[i] = Some(step);
                    }
                }
                states = nexts;
            }

            for i in 0..n {
                let s0 = starts[i];
                let dist = expected_dist(s0);
                assert_eq!(states[i], GOAL, "lane {i} did not stay at goal");
                assert_eq!(reached[i], Some(dist), "lane {i} start {s0} step count mismatch");
                let exp_ret = if dist == 0 { 0.0f32 } else { -(dist as f32) };
                assert_eq!(
                    norm_zero_bits(total_return[i]),
                    norm_zero_bits(exp_ret),
                    "lane {i} start {s0} return mismatch"
                );
                if n == 12 {
                    println!("LANE12 start={s0} steps={dist} return={}", total_return[i] as i32);
                }
            }
            println!("BATCH_OK {n}");
        }
    }
    """
  end
end
