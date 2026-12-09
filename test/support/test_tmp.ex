defmodule Muro.TestTmp do
  @moduledoc false

  # One private temp directory per test run.
  #
  # `install/1` points `TMPDIR` at a directory made for this run, so every
  # `System.tmp_dir!/0` call in a test, in the code under test, and in a
  # subprocess it starts lands under that directory. The directory is removed
  # when the suite ends, so a test no longer has to remove what it makes, and a
  # new test cannot forget to. A run that was killed before it could clean up
  # leaves its directory behind, and the next run removes it once its OS
  # process is gone.
  #
  # A run directory is named `<prefix>-<pid>-<random>`. The reaper only ever
  # looks at names of that shape and at its own tombstones,
  # `<prefix>-reap-<pid>-<random>`. It removes one only when all of these hold:
  #
  #   * the entry is a directory, not a symlink or a file (`File.lstat/1`);
  #   * it is owned by the current user;
  #   * the pid is gone: `kill -0` failed and said "No such process". Any other
  #     failure, such as "Operation not permitted" for another user's process,
  #     counts as alive, and a missing `kill` counts as alive too.
  #
  # To remove a run directory the reaper first renames it to a tombstone and then
  # deletes the tombstone. The checks above run before the rename. A tombstone
  # is never renamed back: the directory was already judged stale, and a pid
  # that was reused by a new run does not matter, because the new run has its
  # own random suffix and so its own directory.
  #
  # A cache that is meant to outlive one run (the Go module cache, the
  # TypeScript compiler, the cargo target directory) lives in `shared_dir/0`,
  # which is the temp directory the run started with.

  @shared_env "MURO_TEST_SHARED_TMP"
  @default_prefix "muro-test"
  @lock_grace_s 60

  @doc """
  Makes this run's directory, points `TMPDIR` at it, and reaps the run
  directories of runs that are gone. Options: `:prefix` (default
  `"muro-test"`).
  """
  def install(opts \\ []) do
    prefix = Keyword.get(opts, :prefix, @default_prefix)
    base = shared_dir()
    reap(base, prefix: prefix)

    root = Path.join(base, "#{prefix}-#{System.pid()}-#{random()}")
    File.mkdir_p!(root)

    System.put_env(@shared_env, base)
    System.put_env("TMPDIR", root)
    ExUnit.after_suite(fn _result -> File.rm_rf(root) end)
    root
  end

  @doc "The temp directory that outlives this run. Use it for a shared cache."
  def shared_dir, do: System.get_env(@shared_env) || System.tmp_dir!()

  @doc """
  Removes the stale run directories of `prefix` in `base`.

  Options, for tests: `:alive?` (a function from a pid string to a boolean)
  and `:uid` (the current user's id).
  """
  def reap(base, opts \\ []) do
    prefix = Keyword.get(opts, :prefix, @default_prefix)
    alive? = Keyword.get(opts, :alive?, &process_alive?/1)
    uid = Keyword.get(opts, :uid, current_uid())

    run = ~r/\A#{Regex.escape(prefix)}-(\d+)-([0-9a-f]{16})\z/
    tomb = ~r/\A#{Regex.escape(prefix)}-reap-(\d+)-([0-9a-f]{16})\z/

    if is_integer(uid) do
      case File.ls(base) do
        {:ok, names} ->
          for name <- names do
            cond do
              m = Regex.run(run, name) ->
                [_, pid, _] = m
                reap_run(base, name, prefix, pid, uid, alive?)

              m = Regex.run(tomb, name) ->
                [_, pid, _] = m
                reap_tombstone(Path.join(base, name), pid, uid, alive?)

              true ->
                :ok
            end
          end

        _ ->
          :ok
      end
    end

    :ok
  end

  defp reap_run(base, name, prefix, pid, uid, alive?) do
    path = Path.join(base, name)

    if pid != System.pid() and removable?(path, uid) and not alive?.(pid) do
      tomb = Path.join(base, "#{prefix}-reap-#{pid}-#{random()}")

      case File.rename(path, tomb) do
        :ok -> delete_tombstone(tomb, uid)
        _ -> :ok
      end
    end

    :ok
  end

  defp reap_tombstone(tomb, pid, uid, alive?) do
    if pid != System.pid() and removable?(tomb, uid) and not alive?.(pid) do
      File.rm_rf(tomb)
    end

    :ok
  end

  # After the rename the tombstone is deleted. It is not renamed back, even if
  # the pid is alive now: the directory was judged stale before the rename, and
  # a new run with a reused pid has its own directory. The tombstone is deleted
  # only if it is still a directory owned by `uid`.
  defp delete_tombstone(tomb, uid) do
    if removable?(tomb, uid), do: File.rm_rf(tomb)
    :ok
  end

  # A directory (not a symlink) owned by `uid`.
  defp removable?(path, uid) do
    case File.lstat(path) do
      {:ok, %File.Stat{type: :directory, uid: owner}} -> owner == uid
      _ -> false
    end
  end

  @doc false
  # true unless `kill -0` failed and said the process does not exist.
  def process_alive?(pid) do
    kill = System.find_executable("kill") || "/bin/kill"

    case System.cmd(kill, ["-0", pid], stderr_to_stdout: true, env: [{"LC_ALL", "C"}]) do
      {_, 0} -> true
      {out, _} -> not dead_message?(out)
    end
  rescue
    _ -> true
  end

  @doc false
  def dead_message?(out) when is_binary(out) do
    String.contains?(String.downcase(out), "no such process")
  end

  defp current_uid do
    case System.cmd("id", ["-u"], stderr_to_stdout: true) do
      {out, 0} ->
        case Integer.parse(String.trim(out)) do
          {uid, ""} -> uid
          _ -> nil
        end

      _ ->
        nil
    end
  rescue
    _ -> nil
  end

  defp random, do: :crypto.strong_rand_bytes(8) |> Base.encode16(case: :lower)

  @doc """
  Runs `fun` while holding a lock named `<path>.lock`, a directory made with
  `mkdir`, which is atomic across processes. Waits for the lock for at most
  `wait_ms`. A lock whose owner process is gone is removed. Returns the value
  of `fun`, or `:timeout` when the lock was not acquired.
  """
  def with_lock(path, fun, wait_ms \\ 300_000) do
    lock = path <> ".lock"
    deadline = System.monotonic_time(:millisecond) + wait_ms
    acquire(lock, fun, deadline)
  end

  defp acquire(lock, fun, deadline) do
    case File.mkdir(lock) do
      :ok ->
        File.write(Path.join(lock, "pid"), System.pid())

        try do
          fun.()
        after
          File.rm_rf(lock)
        end

      {:error, :eexist} ->
        break_stale_lock(lock)

        if System.monotonic_time(:millisecond) >= deadline do
          :timeout
        else
          Process.sleep(500)
          acquire(lock, fun, deadline)
        end

      {:error, _} ->
        :timeout
    end
  end

  defp break_stale_lock(lock) do
    content =
      case File.read(Path.join(lock, "pid")) do
        {:ok, pid} -> String.trim(pid)
        {:error, _} -> ""
      end

    if Regex.match?(~r/\A\d+\z/, content) do
      # A valid pid: break the lock only if that process is gone.
      if not process_alive?(content), do: File.rm_rf(lock)
    else
      # No pid file, an empty one, or one that is not a pid. The owner writes
      # its pid just after it makes the lock, so such a lock is broken only
      # when it is older than @lock_grace_s. It cannot wedge forever.
      if lock_older_than_grace?(lock), do: File.rm_rf(lock)
    end

    :ok
  end

  defp lock_older_than_grace?(lock) do
    case File.lstat(lock, time: :posix) do
      {:ok, %File.Stat{mtime: mtime}} -> System.os_time(:second) - mtime > @lock_grace_s
      _ -> false
    end
  end

  @doc """
  The TypeScript compiler: `tsc` on `PATH`, or a copy installed with npm under
  the shared temp directory. `nil` when neither is available.

  Two suites that start together install it once. The install runs under a
  lock, into a private prefix, and that prefix is renamed to `muro-tsc` only
  when it is complete, so no suite sees a half-installed compiler.
  """
  def tsc_bin do
    case System.find_executable("tsc") do
      path when is_binary(path) ->
        path

      nil ->
        shared = Path.join(shared_dir(), "muro-tsc")
        bin = Path.join(shared, "node_modules/.bin/tsc")

        cond do
          File.regular?(bin) ->
            bin

          is_nil(System.find_executable("npm")) or is_nil(System.find_executable("node")) ->
            nil

          true ->
            _ = with_lock(shared, fn -> install_tsc(shared) end)
            if File.regular?(bin), do: bin
        end
    end
  end

  defp install_tsc(shared) do
    bin = Path.join(shared, "node_modules/.bin/tsc")

    unless File.regular?(bin) do
      staging = shared <> ".install-" <> random()
      File.mkdir_p!(staging)

      result =
        System.cmd(
          "npm",
          [
            "install",
            "--prefix",
            staging,
            "typescript@5",
            "--no-save",
            "--no-package-lock",
            "--silent"
          ],
          stderr_to_stdout: true
        )

      case result do
        {_out, 0} ->
          case publish(staging, shared) do
            :ok ->
              :ok

            {:error, reason} ->
              IO.puts(
                :stderr,
                "muro tests: the TypeScript compiler was installed in #{staging} but could not be " <>
                  "moved to #{shared}: #{inspect(reason)}. The staging directory is kept."
              )
          end

        {out, status} ->
          IO.puts(
            :stderr,
            "muro tests: npm install of typescript@5 failed (exit #{status}):\n#{out}"
          )

          File.rm_rf(staging)
      end
    end

    :ok
  end

  @doc false
  # Moves a finished staging install to `shared`. If the rename fails, the
  # target is removed and the rename is tried once more. The staging directory
  # is never removed here, so a finished install is not lost. `:ops` replaces
  # `File.rename/2` and `File.rm_rf/1` in tests.
  def publish(staging, shared, ops \\ []) do
    rename = Keyword.get(ops, :rename, &File.rename/2)
    rm_rf = Keyword.get(ops, :rm_rf, &File.rm_rf/1)

    case rename.(staging, shared) do
      :ok ->
        :ok

      {:error, first} ->
        case rm_rf.(shared) do
          {:ok, _} ->
            case rename.(staging, shared) do
              :ok -> :ok
              {:error, second} -> {:error, {:rename_failed, first, second}}
            end

          {:error, path, reason} ->
            {:error, {:remove_target_failed, path, reason, first}}
        end
    end
  end
end
