defmodule Muro.TestTmpTest do
  use ExUnit.Case, async: false

  # The base directory of each test is its own, under this run's temp
  # directory, so the reaper under test only sees what the test makes.
  setup do
    base = Path.join(System.tmp_dir!(), "test_tmp_unit_#{System.unique_integer([:positive])}")
    File.mkdir_p!(base)
    on_exit(fn -> File.rm_rf(base) end)
    {:ok, base: base}
  end

  defp rand, do: :crypto.strong_rand_bytes(8) |> Base.encode16(case: :lower)

  defp run_dir(base, pid, prefix \\ "muro-test") do
    dir = Path.join(base, "#{prefix}-#{pid}-#{rand()}")
    File.mkdir_p!(dir)
    File.write!(Path.join(dir, "file"), "x")
    dir
  end

  defp uid do
    {:ok, %File.Stat{uid: uid}} = File.lstat(System.tmp_dir!())
    uid
  end

  @dead_pid "999999"

  test "a live pid is kept", %{base: base} do
    dir = run_dir(base, System.pid())
    other = run_dir(base, "4242")
    Muro.TestTmp.reap(base, alive?: fn _ -> true end)
    assert File.dir?(dir)
    assert File.dir?(other)
  end

  test "a dead pid is removed, with its contents", %{base: base} do
    dead = run_dir(base, @dead_pid)
    live = run_dir(base, "4242")

    Muro.TestTmp.reap(base, alive?: fn pid -> pid != @dead_pid end)

    refute File.exists?(dead)
    assert File.dir?(live)
    # No tombstone is left behind.
    assert Enum.sort(File.ls!(base)) == [Path.basename(live)]
  end

  test "names that do not match are ignored", %{base: base} do
    keep = [
      "muro-test-123",
      "muro-test-123-xyz",
      "muro-test-#{@dead_pid}-#{String.duplicate("a", 15)}",
      "muro-test-#{@dead_pid}-#{String.duplicate("a", 17)}",
      "muro-test-abc-#{rand()}",
      "muro-tsc",
      "muro_synth_loop_1",
      "other-#{@dead_pid}-#{rand()}"
    ]

    for name <- keep, do: File.mkdir_p!(Path.join(base, name))
    file = Path.join(base, "muro-test-#{@dead_pid}-#{rand()}")
    File.write!(file, "a file, not a directory")

    Muro.TestTmp.reap(base, alive?: fn _ -> false end)

    for name <- keep, do: assert(File.dir?(Path.join(base, name)), name)
    assert File.regular?(file)
  end

  test "a symlink with a matching name is ignored", %{base: base} do
    target = Path.join(base, "target")
    File.mkdir_p!(target)
    link = Path.join(base, "muro-test-#{@dead_pid}-#{rand()}")
    File.ln_s!(target, link)

    Muro.TestTmp.reap(base, alive?: fn _ -> false end)

    assert {:ok, %File.Stat{type: :symlink}} = File.lstat(link)
    assert File.dir?(target)
  end

  test "an ambiguous liveness result means keep", %{base: base} do
    dir = run_dir(base, @dead_pid)
    # The real check: only "No such process" is dead.
    assert Muro.TestTmp.dead_message?("kill: 999999: No such process\n")
    assert Muro.TestTmp.dead_message?("/bin/kill: (999999): No such process\n")
    refute Muro.TestTmp.dead_message?("kill: 1: Operation not permitted\n")
    refute Muro.TestTmp.dead_message?("")

    # EPERM and any other failure are alive.
    refute Muro.TestTmp.dead_message?("Operation not permitted")

    Muro.TestTmp.reap(base, alive?: fn _ -> true end)
    assert File.dir?(dir)
  end

  test "the real liveness check tells a live process from a dead one" do
    assert Muro.TestTmp.process_alive?(System.pid())
    refute Muro.TestTmp.process_alive?(@dead_pid)
  end

  test "a directory owned by another uid is kept", %{base: base} do
    dir = run_dir(base, @dead_pid)
    Muro.TestTmp.reap(base, alive?: fn _ -> false end, uid: uid() + 1)
    assert File.dir?(dir)

    Muro.TestTmp.reap(base, alive?: fn _ -> false end, uid: uid())
    refute File.exists?(dir)
  end

  test "a tombstone left by an interrupted reap is removed only if its pid is gone", %{base: base} do
    gone = Path.join(base, "muro-test-reap-#{@dead_pid}-#{rand()}")
    busy = Path.join(base, "muro-test-reap-4242-#{rand()}")
    File.mkdir_p!(gone)
    File.mkdir_p!(busy)

    Muro.TestTmp.reap(base, alive?: fn pid -> pid != @dead_pid end)

    refute File.exists?(gone)
    assert File.dir?(busy)
  end

  test "the visor prefix is reaped by the same rules, and the muro prefix is left alone", %{
    base: base
  } do
    visor = run_dir(base, @dead_pid, "muro-visor-test")
    muro = run_dir(base, @dead_pid, "muro-test")

    Muro.TestTmp.reap(base, prefix: "muro-visor-test", alive?: fn _ -> false end)

    refute File.exists?(visor)
    assert File.dir?(muro)
  end

  test "install makes a run directory named with the pid and a random suffix" do
    # TMPDIR is restored: this test runs inside the suite's own run directory.
    tmpdir = System.get_env("TMPDIR")
    shared = System.get_env("MURO_TEST_SHARED_TMP")

    root = Muro.TestTmp.install(prefix: "muro-unit-install")

    try do
      assert Path.basename(root) =~ ~r/\Amuro-unit-install-#{System.pid()}-[0-9a-f]{16}\z/
      assert System.get_env("TMPDIR") == root
    after
      if tmpdir, do: System.put_env("TMPDIR", tmpdir), else: System.delete_env("TMPDIR")

      if shared,
        do: System.put_env("MURO_TEST_SHARED_TMP", shared),
        else: System.delete_env("MURO_TEST_SHARED_TMP")

      File.rm_rf(root)
    end
  end

  test "a pid that is alive after the tombstone rename still has its tombstone deleted", %{
    base: base
  } do
    dir = run_dir(base, @dead_pid)
    {:ok, calls} = Agent.start_link(fn -> 0 end)

    # Dead on the check before the rename, alive on every later check.
    alive? = fn _pid -> Agent.get_and_update(calls, fn n -> {n > 0, n + 1} end) end

    Muro.TestTmp.reap(base, alive?: alive?)

    refute File.exists?(dir)
    assert File.ls!(base) == []
    assert Agent.get(calls, & &1) == 1
  end

  test "an invalid lock pid is broken only after the grace period", %{base: base} do
    for {label, content} <- [{"garbage", "not-a-pid"}, {"empty", ""}] do
      path = Path.join(base, "bad-" <> label)
      lock = path <> ".lock"
      File.mkdir_p!(lock)
      File.write!(Path.join(lock, "pid"), content)

      # Fresh: kept, so the caller times out.
      assert Muro.TestTmp.with_lock(path, fn -> :ran end, 1_000) == :timeout, label
      assert File.dir?(lock), label

      # Older than the 60 second grace period: broken.
      old = System.os_time(:second) - 120
      File.touch!(lock, old)
      assert Muro.TestTmp.with_lock(path, fn -> :ran end, 5_000) == :ran, label
    end
  end

  test "publish moves a finished staging install into place", %{base: base} do
    staging = Path.join(base, "staging")
    shared = Path.join(base, "shared")
    File.mkdir_p!(staging)
    File.write!(Path.join(staging, "tsc"), "x")

    assert Muro.TestTmp.publish(staging, shared) == :ok
    assert File.regular?(Path.join(shared, "tsc"))
    refute File.exists?(staging)
  end

  test "publish retries once after removing a target that is in the way", %{base: base} do
    staging = Path.join(base, "staging")
    shared = Path.join(base, "shared")
    File.mkdir_p!(staging)
    File.write!(Path.join(staging, "tsc"), "new")
    File.mkdir_p!(shared)
    File.write!(Path.join(shared, "partial"), "old")

    {:ok, calls} = Agent.start_link(fn -> 0 end)

    rename = fn from, to ->
      n = Agent.get_and_update(calls, fn n -> {n, n + 1} end)
      if n == 0, do: {:error, :eexist}, else: File.rename(from, to)
    end

    assert Muro.TestTmp.publish(staging, shared, rename: rename) == :ok
    assert File.regular?(Path.join(shared, "tsc"))
    refute File.exists?(Path.join(shared, "partial"))
    refute File.exists?(staging)
  end

  test "a failed publish keeps the staging install", %{base: base} do
    staging = Path.join(base, "staging")
    shared = Path.join(base, "shared")
    File.mkdir_p!(staging)
    File.write!(Path.join(staging, "tsc"), "new")

    rename = fn _from, _to -> {:error, :eacces} end

    assert {:error, {:rename_failed, :eacces, :eacces}} =
             Muro.TestTmp.publish(staging, shared, rename: rename)

    assert File.regular?(Path.join(staging, "tsc"))
  end

  test "a publish whose target cannot be removed keeps the staging install", %{base: base} do
    staging = Path.join(base, "staging")
    shared = Path.join(base, "shared")
    File.mkdir_p!(staging)
    File.write!(Path.join(staging, "tsc"), "new")

    rename = fn _from, _to -> {:error, :eexist} end
    rm_rf = fn path -> {:error, :eacces, path} end

    assert {:error, {:remove_target_failed, :eacces, ^shared, :eexist}} =
             Muro.TestTmp.publish(staging, shared, rename: rename, rm_rf: rm_rf)

    assert File.regular?(Path.join(staging, "tsc"))
  end

  test "the lock runs one holder at a time", %{base: base} do
    path = Path.join(base, "locked")
    parent = self()

    tasks =
      for i <- 1..4 do
        Task.async(fn ->
          Muro.TestTmp.with_lock(path, fn ->
            send(parent, {:enter, i})
            Process.sleep(50)
            send(parent, {:leave, i})
          end)
        end)
      end

    Enum.each(tasks, &Task.await(&1, 30_000))

    events =
      for _ <- 1..8 do
        receive do
          e -> e
        end
      end

    pairs = Enum.chunk_every(events, 2)
    assert Enum.all?(pairs, fn [{:enter, a}, {:leave, b}] -> a == b end)
    refute File.exists?(path <> ".lock")
  end

  test "a lock left by a dead process is broken", %{base: base} do
    path = Path.join(base, "stale")
    File.mkdir_p!(path <> ".lock")
    File.write!(Path.join(path <> ".lock", "pid"), @dead_pid)

    assert Muro.TestTmp.with_lock(path, fn -> :ran end, 5_000) == :ran
  end

  test "a lock held by a live process is waited for, then times out", %{base: base} do
    path = Path.join(base, "busy")
    File.mkdir_p!(path <> ".lock")
    File.write!(Path.join(path <> ".lock", "pid"), System.pid())

    assert Muro.TestTmp.with_lock(path, fn -> :ran end, 1_000) == :timeout
    assert File.dir?(path <> ".lock")
  end
end
