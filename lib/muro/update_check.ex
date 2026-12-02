defmodule Muro.UpdateCheck do
  @moduledoc """
  A silent "a new muro is available" notice for the self-contained executable.

  After a command finishes, the executable asks GitHub for the latest
  release of `murolang/muro`. When that release is newer than this
  executable, is a final release, and already has the asset for this
  OS and CPU, one short notice goes to standard error. Standard output
  and the exit code are never changed.

  The notice needs all of these:

    * `draft` and `prerelease` are both false.
    * `tag_name` is a final SemVer version strictly above this one.
    * `assets` lists `muro-<version>-<os>-<arch>` for this host, and
      that asset is fully uploaded. The release workflow creates the
      GitHub release first and attaches the binaries after its smoke
      test, so `releases/latest` can name a version whose binaries are
      not there yet. That version is not announced. When the OS or CPU
      is not one of the four released targets, any uploaded
      `muro-<version>-*` binary counts.

  Everything else is silent: no network, DNS failure, a timeout, a
  non-200 answer (a rate limit is a 403), a body that is not JSON, a
  read-only or missing cache directory.

  The answer is cached for one hour in `$XDG_CACHE_HOME/muro/update-check`
  (`~/.cache/muro/update-check` when that is unset). A fresh cache makes
  no request. `MURO_NO_UPDATE_CHECK` (any value except empty, `0`,
  `false`, `no`, `off`) and `CI` (any value except empty, `0`, `false`)
  turn the check off. It runs only in the executable, never under Mix
  or in a host application that depends on muro.
  """

  @url "https://api.github.com/repos/murolang/muro/releases/latest"
  @repo_url "https://github.com/murolang/muro"
  @ttl_seconds 3600
  @connect_timeout 1_000
  @request_timeout 1_500
  # Starting :ssl and reading the CA store are outside the request
  # timeout, so the whole fetch has this ceiling too.
  @hard_timeout 2_500
  @off ["", "0", "false", "no", "off"]

  @doc false
  def ttl_seconds, do: @ttl_seconds

  @doc false
  def url, do: @url

  @doc """
  Print the notice to standard error when one is due. Always returns `:ok`.

  Options, for tests: `:release?` (default: this is the executable),
  `:env` (a function from a variable name to a string or nil), `:fetch`
  (a zero-arity function returning `{:ok, body}` or `{:error, reason}`),
  `:cache_path`, `:now` (unix seconds), `:current` (a version string),
  `:target` (`{os, arch}` atoms or `nil`), `:url`.
  """
  def notify(opts \\ []) do
    case check(opts) do
      {:update, info} -> IO.write(:stderr, notice(info))
      :none -> :ok
    end

    :ok
  rescue
    _ -> :ok
  catch
    _, _ -> :ok
  end

  @doc """
  `{:update, info}` when a notice is due, `:none` otherwise. Never raises.
  """
  def check(opts \\ []) do
    if enabled?(opts), do: run(opts), else: :none
  rescue
    _ -> :none
  catch
    _, _ -> :none
  end

  @doc false
  def enabled?(opts \\ []) do
    env = Keyword.get(opts, :env, &System.get_env/1)
    release? = Keyword.get_lazy(opts, :release?, &Muro.Application.release_cli?/0)

    release? == true and not set?(env.("MURO_NO_UPDATE_CHECK")) and not set?(env.("CI"))
  end

  defp set?(nil), do: false
  defp set?(value) when is_binary(value), do: String.downcase(String.trim(value)) not in @off

  defp run(opts) do
    current = Keyword.get_lazy(opts, :current, &Mix.Tasks.Muro.version/0)
    now = Keyword.get_lazy(opts, :now, fn -> System.os_time(:second) end)
    env = Keyword.get(opts, :env, &System.get_env/1)
    path = Keyword.get_lazy(opts, :cache_path, fn -> cache_path(env) end)

    with {:ok, current_version} <- Version.parse(current),
         {:ok, latest, available?} <- latest(path, now, current_version, opts) do
      if available? and Version.compare(latest, current_version) == :gt do
        {:update, %{current: current, latest: to_string(latest)}}
      else
        :none
      end
    else
      _ -> :none
    end
  end

  # A fresh cache answers with no request. A missing, unreadable,
  # malformed, or expired cache asks GitHub and then tries to write.
  # A failed or unusable answer is cached as "nothing new" for the same
  # hour, so an offline machine does not wait on every command.
  defp latest(path, now, current, opts) do
    case read_cache(path, now) do
      {:ok, latest, available?} ->
        {:ok, latest, available?}

      :stale ->
        {latest, available?} =
          with {:ok, body} <- fetch(opts),
               {:ok, latest, available?} <- evaluate(body, current, opts) do
            {latest, available?}
          else
            _ -> {current, false}
          end

        write_cache(path, now, latest, available?)
        {:ok, latest, available?}
    end
  end

  @doc false
  # Decode the release JSON. `{:ok, latest, available?}` where `latest`
  # is the release version, or this version when nothing newer counts.
  def evaluate(body, current, opts \\ []) when is_binary(body) do
    with {:ok, %{} = release} <- decode(body),
         false <- Map.get(release, "draft") != false,
         false <- Map.get(release, "prerelease") != false,
         {:ok, latest} <- parse_tag(Map.get(release, "tag_name")) do
      target = Keyword.get_lazy(opts, :target, &target/0)
      {:ok, latest, Version.compare(latest, current) == :gt and asset?(release, latest, target)}
    else
      _ -> {:error, :not_a_release}
    end
  end

  defp parse_tag("v" <> rest), do: parse_final(rest)
  defp parse_tag(_other), do: :error

  defp parse_final(text) do
    case Version.parse(text) do
      {:ok, %Version{pre: []} = version} -> {:ok, version}
      _ -> :error
    end
  end

  defp asset?(release, version, target) do
    prefix = "muro-#{version}-"

    case Map.get(release, "assets") do
      assets when is_list(assets) ->
        names =
          for %{"name" => name} = asset <- assets, is_binary(name), uploaded?(asset), do: name

        case target do
          {os, arch} -> "#{prefix}#{os}-#{arch}" in names
          nil -> Enum.any?(names, &binary_asset?(&1, prefix))
        end

      _ ->
        false
    end
  end

  defp binary_asset?(name, prefix) do
    String.starts_with?(name, prefix) and not String.ends_with?(name, ".sha256")
  end

  # The API says "uploaded" once an asset is complete.
  defp uploaded?(%{"state" => state}), do: state == "uploaded"
  defp uploaded?(_asset), do: true

  @doc false
  # The release asset suffix for this host, or nil when it is not one
  # of the four released targets.
  def target(
        os \\ :os.type(),
        arch \\ List.to_string(:erlang.system_info(:system_architecture))
      ) do
    with {:ok, os} <- target_os(os),
         {:ok, arch} <- target_arch(arch) do
      {os, arch}
    else
      _ -> nil
    end
  end

  defp target_os({:unix, :darwin}), do: {:ok, :macos}
  defp target_os({:unix, :linux}), do: {:ok, :linux}
  defp target_os(_other), do: :error

  defp target_arch(arch) do
    cond do
      String.starts_with?(arch, "aarch64") or String.starts_with?(arch, "arm64") ->
        {:ok, :aarch64}

      String.starts_with?(arch, "x86_64") or String.starts_with?(arch, "amd64") ->
        {:ok, :x86_64}

      true ->
        :error
    end
  end

  @doc false
  def notice(%{current: current, latest: latest}) do
    """
    A new version of muro is available: #{current} -> #{latest}
    Update: mise use -g github:murolang/muro@#{latest} (or download from #{@repo_url}/releases/tag/v#{latest})
    Silence this notice: MURO_NO_UPDATE_CHECK=1
    """
  end

  # The cache is three lines:
  #   <unix seconds of the check>
  #   <latest version>
  #   <available | missing>
  @doc false
  def cache_path(env \\ &System.get_env/1) do
    base =
      case env.("XDG_CACHE_HOME") do
        dir when is_binary(dir) and dir != "" -> if Path.type(dir) == :absolute, do: dir
        _ -> nil
      end

    base =
      base ||
        case env.("HOME") do
          home when is_binary(home) and home != "" -> Path.join(home, ".cache")
          _ -> nil
        end

    if base, do: Path.join([base, "muro", "update-check"])
  end

  defp read_cache(nil, _now), do: :stale

  defp read_cache(path, now) do
    with {:ok, text} <- File.read(path),
         [stamp, version, state] <- String.split(String.trim(text), "\n"),
         {at, ""} <- Integer.parse(stamp),
         true <- now - at >= 0 and now - at < @ttl_seconds,
         {:ok, latest} <- Version.parse(version),
         true <- state in ["available", "missing"] do
      {:ok, latest, state == "available"}
    else
      _ -> :stale
    end
  rescue
    _ -> :stale
  end

  defp write_cache(nil, _now, _latest, _available?), do: :ok

  defp write_cache(path, now, latest, available?) do
    state = if available?, do: "available", else: "missing"
    tmp = path <> ".#{System.unique_integer([:positive])}.tmp"

    with :ok <- File.mkdir_p(Path.dirname(path)),
         :ok <- File.write(tmp, "#{now}\n#{latest}\n#{state}\n"),
         :ok <- File.rename(tmp, path) do
      :ok
    else
      _ ->
        File.rm(tmp)
        :error
    end
  rescue
    _ -> :error
  end

  # ---- fetch ----

  defp fetch(opts) do
    fetcher =
      case Keyword.get(opts, :fetch) do
        nil -> fn -> http_get(Keyword.get(opts, :url, @url)) end
        fun when is_function(fun, 0) -> fun
      end

    task =
      Task.async(fn ->
        try do
          fetcher.()
        rescue
          error -> {:error, error}
        catch
          kind, reason -> {:error, {kind, reason}}
        end
      end)

    case Task.yield(task, @hard_timeout) || Task.shutdown(task, :brutal_kill) do
      {:ok, {:ok, body}} when is_binary(body) -> {:ok, body}
      _ -> {:error, :fetch}
    end
  end

  defp http_get(url) do
    with :ok <- ensure_http() do
      headers = [
        {~c"accept", ~c"application/vnd.github+json"},
        {~c"user-agent", user_agent()}
      ]

      case :httpc.request(
             :get,
             {String.to_charlist(url), headers},
             [
               autoredirect: false,
               timeout: @request_timeout,
               connect_timeout: @connect_timeout,
               ssl: ssl_opts(URI.parse(url))
             ],
             body_format: :binary
           ) do
        {:ok, {{_version, 200, _reason}, _headers, body}} -> {:ok, body}
        {:ok, {{_version, status, _reason}, _headers, _body}} -> {:error, {:status, status}}
        {:error, reason} -> {:error, reason}
      end
    end
  end

  defp ensure_http do
    with :ok <- Muro.Deps.Hex.Http.ensure_otp([:asn1, :crypto, :public_key, :ssl, :inets]),
         {:ok, _} <- Application.ensure_all_started(:public_key),
         {:ok, _} <- Application.ensure_all_started(:ssl),
         {:ok, _} <- Application.ensure_all_started(:inets) do
      :ok
    else
      {:error, reason} -> {:error, reason}
    end
  end

  defp ssl_opts(%URI{scheme: "https", host: host}) when is_binary(host) do
    [
      verify: :verify_peer,
      cacerts: apply(:public_key, :cacerts_get, []),
      depth: 4,
      server_name_indication: String.to_charlist(host),
      customize_hostname_check: [
        match_fun: apply(:public_key, :pkix_verify_hostname_match_fun, [:https])
      ]
    ]
  end

  defp ssl_opts(_uri), do: []

  defp user_agent do
    vsn =
      case Application.spec(:muro, :vsn) do
        nil -> "dev"
        list -> List.to_string(list)
      end

    String.to_charlist("muro/" <> vsn <> " (update check)")
  end

  defp decode(body) do
    if Code.ensure_loaded?(JSON) do
      case apply(JSON, :decode, [body]) do
        {:ok, term} -> {:ok, term}
        _ -> :error
      end
    else
      case Muro.Deps.Hex.JSON.decode(body) do
        {:ok, term} -> {:ok, term}
        _ -> :error
      end
    end
  rescue
    _ -> :error
  end
end
