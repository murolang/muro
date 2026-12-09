defmodule Muro.TestTmp do
  @moduledoc false

  # One private temp directory per test run.
  #
  # `install/0` points `TMPDIR` at a directory made for this run, so every
  # `System.tmp_dir!/0` call in a test, in the code under test, and in a
  # subprocess it starts lands under that directory. The directory is removed
  # when the suite ends, so a test no longer has to remove what it makes, and a
  # new test cannot forget to. A run that was killed before it could clean up
  # leaves its directory behind, and the next run removes it once its OS
  # process is gone.
  #
  # A cache that is meant to outlive one run (the Go module cache, the
  # TypeScript compiler, the cargo target directory) lives in `shared_dir/0`,
  # which is the temp directory the run started with.

  @shared_env "MURO_TEST_SHARED_TMP"
  @prefix "muro-test-"

  def install do
    base = shared_dir()
    prune_stale(base)

    root = Path.join(base, @prefix <> System.pid())
    File.rm_rf!(root)
    File.mkdir_p!(root)

    System.put_env(@shared_env, base)
    System.put_env("TMPDIR", root)
    ExUnit.after_suite(fn _result -> File.rm_rf(root) end)
    root
  end

  @doc "The temp directory that outlives this run. Use it for a shared cache."
  def shared_dir, do: System.get_env(@shared_env) || System.tmp_dir!()

  defp prune_stale(base) do
    pattern = ~r/\A#{Regex.escape(@prefix)}(\d+)\z/

    case File.ls(base) do
      {:ok, names} ->
        for name <- names,
            [_, pid] <- [Regex.run(pattern, name)],
            pid != System.pid(),
            not alive?(pid) do
          File.rm_rf(Path.join(base, name))
        end

      _ ->
        :ok
    end

    :ok
  end

  defp alive?(pid) do
    case System.cmd("kill", ["-0", pid], stderr_to_stdout: true) do
      {_, 0} -> true
      _ -> false
    end
  rescue
    _ -> true
  end
end
