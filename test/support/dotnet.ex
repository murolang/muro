defmodule Muro.Test.Dotnet do
  @moduledoc false

  # `MURO_DOTNET` names the executable when it is set. Otherwise this is
  # `~/.dotnet/dotnet`, then `dotnet` on `PATH`. Looked up when a test
  # asks, not stored in a module attribute: Elixir would narrow that
  # attribute to `binary()` on a machine that has the SDK and to `nil`
  # on a machine that does not, and the other clause would not match.
  #
  # A live test is skipped when none of those is a file, when
  # `dotnet --list-sdks` does not exit 0 with an SDK line on stdout, or
  # when a probe fails or does not finish within 5 seconds. The target
  # framework is `net<major>.<minor>` from stdout of `dotnet --version`
  # of that executable, with that same bound, so the suite does not
  # name a framework the installed SDK does not provide.

  def sdk_available?, do: is_binary(target_framework())

  def target_framework do
    case :persistent_term.get({__MODULE__, :framework}, :unset) do
      :unset ->
        framework = probe(resolve_exe())
        :persistent_term.put({__MODULE__, :framework}, framework)
        framework

      framework ->
        framework
    end
  end

  def env do
    base = [
      {"DOTNET_CLI_TELEMETRY_OPTOUT", "1"},
      {"DOTNET_NOLOGO", "1"},
      {"DOTNET_SKIP_FIRST_TIME_EXPERIENCE", "1"},
      {"DOTNET_MULTILEVEL_LOOKUP", "0"}
    ]

    case resolve_exe() do
      exe when is_binary(exe) ->
        root_env(exe) ++ base

      nil ->
        base
    end
  end

  def cmd(args) when is_list(args) do
    case resolve_exe() do
      bin when is_binary(bin) ->
        System.cmd(bin, args, stderr_to_stdout: true, env: env())

      nil ->
        {"dotnet is not available", 1}
    end
  end

  defp resolve_exe do
    env = System.get_env("MURO_DOTNET")
    home = Path.expand("~/.dotnet/dotnet")

    cond do
      is_binary(env) and env != "" and File.regular?(env) -> env
      is_binary(env) and env != "" -> System.find_executable(env)
      File.regular?(home) -> home
      true -> System.find_executable("dotnet")
    end
  end

  defp root_env(exe) do
    dir = Path.dirname(exe)
    if File.dir?(Path.join(dir, "sdk")), do: [{"DOTNET_ROOT", dir}], else: []
  end

  defp probe(exe) when is_binary(exe) do
    env = root_env(exe) ++ base_env()

    try do
      {cmd, args} = list_sdks_cmd(exe)

      task =
        Task.async(fn ->
          System.cmd(cmd, args, env: env, stderr_to_stdout: true)
        end)

      case Task.yield(task, 5_000) || Task.shutdown(task, :brutal_kill) do
        {:ok, {out, 0}} ->
          if sdk_line?(out), do: framework_of(exe, env), else: nil

        _ ->
          nil
      end
    rescue
      _ -> nil
    end
  end

  defp probe(nil), do: nil

  defp list_sdks_cmd(exe), do: bounded_cmd(exe, ["--list-sdks"])

  # GNU `timeout` kills a `dotnet` that ignores the task shutdown.
  # Both probes use the same 5 second bound.
  defp bounded_cmd(exe, dotnet_args) do
    case System.find_executable("timeout") do
      bin when is_binary(bin) ->
        case System.cmd(bin, ["--version"], stderr_to_stdout: true) do
          {out, 0} ->
            if String.contains?(out, "GNU coreutils") do
              {bin, ["--kill-after=1", "5", exe | dotnet_args]}
            else
              {exe, dotnet_args}
            end

          _ ->
            {exe, dotnet_args}
        end

      nil ->
        {exe, dotnet_args}
    end
  end

  defp sdk_line?(out) do
    out
    |> String.split("\n", trim: true)
    |> Enum.any?(fn line ->
      case String.trim_leading(line) do
        <<c, _::binary>> when c in ?0..?9 -> true
        _ -> false
      end
    end)
  end

  # Stdout only. A line on stderr is not a version. The wait is the
  # same 5 seconds as `dotnet --list-sdks`.
  defp framework_of(exe, env) do
    {cmd, args} = bounded_cmd(exe, ["--version"])

    task =
      Task.async(fn ->
        System.cmd(cmd, args, env: env)
      end)

    case Task.yield(task, 5_000) || Task.shutdown(task, :brutal_kill) do
      {:ok, {ver, 0}} ->
        case Regex.run(~r/(\d+)\.(\d+)/, ver) do
          [_, major, minor] -> "net#{major}.#{minor}"
          _ -> nil
        end

      _ ->
        nil
    end
  end

  defp base_env do
    [
      {"DOTNET_CLI_TELEMETRY_OPTOUT", "1"},
      {"DOTNET_NOLOGO", "1"},
      {"DOTNET_SKIP_FIRST_TIME_EXPERIENCE", "1"},
      {"DOTNET_MULTILEVEL_LOOKUP", "0"}
    ]
  end
end
