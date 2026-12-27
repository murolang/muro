defmodule Muro.UpdateCheckTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Muro.UpdateCheck

  @now 1_800_000_000
  @linux {:linux, :x86_64}

  setup do
    dir =
      Path.join(System.tmp_dir!(), "muro-update-check-#{System.unique_integer([:positive])}")

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    {:ok, dir: dir, cache: Path.join([dir, "muro", "update-check"])}
  end

  defp release(overrides \\ %{}) do
    Map.merge(
      %{
        "tag_name" => "v0.23.1",
        "draft" => false,
        "prerelease" => false,
        "assets" => assets("0.23.1")
      },
      overrides
    )
  end

  defp assets(version, state \\ "uploaded") do
    for asset <- [
          "macos-aarch64",
          "macos-x86_64",
          "linux-x86_64",
          "linux-aarch64",
          "windows-x86_64.exe"
        ],
        suffix <- ["", ".sha256"] do
      %{"name" => "muro-#{version}-#{asset}#{suffix}", "state" => state}
    end
  end

  defp json(map), do: map |> encode()

  defp encode(map) when is_map(map) do
    "{" <>
      Enum.map_join(map, ",", fn {k, v} -> encode(to_string(k)) <> ":" <> encode(v) end) <> "}"
  end

  defp encode(list) when is_list(list), do: "[" <> Enum.map_join(list, ",", &encode/1) <> "]"
  defp encode(true), do: "true"
  defp encode(false), do: "false"
  defp encode(nil), do: "null"
  defp encode(n) when is_integer(n), do: Integer.to_string(n)
  defp encode(text) when is_binary(text), do: inspect(text)

  defp opts(ctx, extra) do
    Keyword.merge(
      [
        release?: true,
        env: fn _name -> nil end,
        cache_path: ctx.cache,
        now: @now,
        current: "0.23.0",
        target: @linux
      ],
      extra
    )
  end

  defp fetching(body) do
    parent = self()

    fn ->
      send(parent, :fetched)
      body
    end
  end

  # Returns {stdout, stderr}.
  defp run(options) do
    parent = self()

    stdout =
      capture_io(fn ->
        stderr = capture_io(:stderr, fn -> assert UpdateCheck.notify(options) == :ok end)
        send(parent, {:stderr, stderr})
      end)

    assert_received {:stderr, stderr}
    {stdout, stderr}
  end

  describe "the notice" do
    test "a newer release with this host's asset prints the upgrade steps on stderr", ctx do
      {out, err} = run(opts(ctx, fetch: fetching({:ok, json(release())})))

      assert out == ""

      assert err ==
               "A new version of muro is available: 0.23.0 -> 0.23.1\n" <>
                 "Update: mise use -g github:murolang/muro@0.23.1 " <>
                 "(or download from https://github.com/murolang/muro/releases/tag/v0.23.1)\n" <>
                 "Silence this notice: MURO_NO_UPDATE_CHECK=1\n"

      assert_received :fetched
    end

    test "each of the five targets looks for its own asset", ctx do
      only = fn name ->
        json(release(%{"assets" => [%{"name" => name, "state" => "uploaded"}]}))
      end

      for {target, name} <- [
            {{:macos, :aarch64}, "muro-0.23.1-macos-aarch64"},
            {{:macos, :x86_64}, "muro-0.23.1-macos-x86_64"},
            {{:linux, :x86_64}, "muro-0.23.1-linux-x86_64"},
            {{:linux, :aarch64}, "muro-0.23.1-linux-aarch64"},
            {{:windows, :x86_64}, "muro-0.23.1-windows-x86_64.exe"}
          ] do
        File.rm_rf!(ctx.cache)
        {_, err} = run(opts(ctx, target: target, fetch: fetching({:ok, only.(name)})))
        assert err =~ "0.23.0 -> 0.23.1"

        File.rm_rf!(ctx.cache)
        other = if target == @linux, do: {:macos, :aarch64}, else: @linux
        {_, err} = run(opts(ctx, target: other, fetch: fetching({:ok, only.(name)})))
        assert err == ""
      end
    end

    test "windows requires the .exe suffix and ignores its checksum", ctx do
      no_exe =
        json(
          release(%{
            "assets" => [%{"name" => "muro-0.23.1-windows-x86_64", "state" => "uploaded"}]
          })
        )

      assert {"", ""} ==
               run(opts(ctx, target: {:windows, :x86_64}, fetch: fetching({:ok, no_exe})))

      File.rm_rf!(ctx.cache)

      only_sum =
        json(
          release(%{
            "assets" => [
              %{"name" => "muro-0.23.1-windows-x86_64.exe.sha256", "state" => "uploaded"}
            ]
          })
        )

      assert {"", ""} ==
               run(opts(ctx, target: {:windows, :x86_64}, fetch: fetching({:ok, only_sum})))
    end

    test "a newer release without this host's asset stays silent", ctx do
      body = json(release(%{"assets" => Enum.reject(assets("0.23.1"), &(&1["name"] =~ "linux"))}))
      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, body})))
    end

    test "a release with no assets yet stays silent", ctx do
      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, json(release(%{"assets" => []}))})))
      body = json(Map.delete(release(), "assets"))
      File.rm_rf!(ctx.cache)
      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, body})))
    end

    test "an asset that is still uploading stays silent", ctx do
      body = json(release(%{"assets" => assets("0.23.1", "starter")}))
      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, body})))
    end

    test "assets of another version do not count", ctx do
      body = json(release(%{"assets" => assets("0.23.0")}))
      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, body})))
    end

    test "a host that is not a released target needs any uploaded binary", ctx do
      body = json(release())
      {_, err} = run(opts(ctx, target: nil, fetch: fetching({:ok, body})))
      assert err =~ "0.23.0 -> 0.23.1"

      File.rm_rf!(ctx.cache)
      only_sums = json(release(%{"assets" => [%{"name" => "muro-0.23.1-linux-x86_64.sha256"}]}))
      assert {"", ""} == run(opts(ctx, target: nil, fetch: fetching({:ok, only_sums})))
    end

    test "the same version stays silent", ctx do
      assert {"", ""} ==
               run(opts(ctx, current: "0.23.1", fetch: fetching({:ok, json(release())})))
    end

    test "an older release stays silent", ctx do
      body = json(release(%{"tag_name" => "v0.22.9", "assets" => assets("0.22.9")}))
      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, body})))
    end

    test "versions compare as SemVer, not as text", ctx do
      body = json(release(%{"tag_name" => "v0.100.0", "assets" => assets("0.100.0")}))
      {_, err} = run(opts(ctx, current: "0.23.0", fetch: fetching({:ok, body})))
      assert err =~ "0.23.0 -> 0.100.0"

      File.rm_rf!(ctx.cache)
      body = json(release(%{"tag_name" => "v0.9.0", "assets" => assets("0.9.0")}))
      assert {"", ""} == run(opts(ctx, current: "0.23.0", fetch: fetching({:ok, body})))
    end

    test "a draft stays silent", ctx do
      assert {"", ""} ==
               run(opts(ctx, fetch: fetching({:ok, json(release(%{"draft" => true}))})))
    end

    test "a prerelease stays silent", ctx do
      assert {"", ""} ==
               run(opts(ctx, fetch: fetching({:ok, json(release(%{"prerelease" => true}))})))
    end

    test "a pre-release tag stays silent", ctx do
      body = json(release(%{"tag_name" => "v0.24.0-rc.1", "assets" => assets("0.24.0-rc.1")}))
      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, body})))
    end

    test "a tag that is not a version stays silent", ctx do
      for tag <- ["latest", "v1", "nightly-2026", "", nil, 5] do
        File.rm_rf!(ctx.cache)
        body = json(release(%{"tag_name" => tag}))
        assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, body})))
      end
    end
  end

  describe "failures are silent" do
    test "an error from the fetcher", ctx do
      assert {"", ""} == run(opts(ctx, fetch: fetching({:error, :nxdomain})))
      assert_received :fetched
    end

    test "a fetcher that raises, throws, or exits", ctx do
      for fun <- [fn -> raise "boom" end, fn -> throw(:boom) end, fn -> exit(:boom) end] do
        File.rm_rf!(ctx.cache)
        assert {"", ""} == run(opts(ctx, fetch: fun))
      end
    end

    test "bad JSON", ctx do
      for body <- [
            "",
            "not json",
            "{",
            "[]",
            "null",
            "42",
            ~s({"tag_name": "v0.23.1"}),
            "\xFF\xFE"
          ] do
        File.rm_rf!(ctx.cache)
        assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, body})))
      end
    end

    test "a body that is not text", ctx do
      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, :nope})))
    end

    test "an unreadable current version", ctx do
      assert {"", ""} == run(opts(ctx, current: "dev", fetch: fetching({:ok, json(release())})))
    end

    test "an unwritable cache still prints the notice", ctx do
      File.write!(Path.join(ctx.dir, "muro"), "a file where the directory should be")
      {_, err} = run(opts(ctx, fetch: fetching({:ok, json(release())})))
      assert err =~ "0.23.0 -> 0.23.1"
    end

    test "no cache location at all still works", ctx do
      {_, err} = run(opts(ctx, cache_path: nil, fetch: fetching({:ok, json(release())})))
      assert err =~ "0.23.0 -> 0.23.1"
    end
  end

  describe "cache" do
    test "a fresh cache makes no request and still prints the notice", ctx do
      File.mkdir_p!(Path.dirname(ctx.cache))
      File.write!(ctx.cache, "#{@now - 60}\n0.23.1\navailable\n")

      {_, err} = run(opts(ctx, fetch: fetching({:ok, "unused"})))
      assert err =~ "0.23.0 -> 0.23.1"
      refute_received :fetched
    end

    test "a fresh cache that names no new asset stays silent without a request", ctx do
      File.mkdir_p!(Path.dirname(ctx.cache))
      File.write!(ctx.cache, "#{@now - 60}\n0.23.1\nmissing\n")

      assert {"", ""} == run(opts(ctx, fetch: fetching({:ok, json(release())})))
      refute_received :fetched
    end

    test "a fresh cache is compared with the running version", ctx do
      File.mkdir_p!(Path.dirname(ctx.cache))
      File.write!(ctx.cache, "#{@now - 60}\n0.23.1\navailable\n")

      assert {"", ""} == run(opts(ctx, current: "0.23.1", fetch: fetching({:ok, "unused"})))
      refute_received :fetched
    end

    test "the cache lasts one hour", ctx do
      assert UpdateCheck.ttl_seconds() == 3600

      File.mkdir_p!(Path.dirname(ctx.cache))
      File.write!(ctx.cache, "#{@now - 3599}\n0.23.1\navailable\n")
      run(opts(ctx, fetch: fetching({:ok, json(release())})))
      refute_received :fetched

      File.write!(ctx.cache, "#{@now - 3600}\n0.23.1\navailable\n")
      run(opts(ctx, fetch: fetching({:ok, json(release())})))
      assert_received :fetched
    end

    test "an expired cache asks again and rewrites the cache", ctx do
      File.mkdir_p!(Path.dirname(ctx.cache))
      File.write!(ctx.cache, "#{@now - 7200}\n0.23.1\nmissing\n")

      {_, err} = run(opts(ctx, fetch: fetching({:ok, json(release())})))
      assert err =~ "0.23.0 -> 0.23.1"
      assert_received :fetched
      assert File.read!(ctx.cache) == "#{@now}\n0.23.1\navailable\n"
    end

    test "the first check writes the cache and the second makes no request", ctx do
      fetch = fetching({:ok, json(release())})
      {_, first} = run(opts(ctx, fetch: fetch))
      assert_received :fetched
      assert File.read!(ctx.cache) == "#{@now}\n0.23.1\navailable\n"

      {_, second} = run(opts(ctx, now: @now + 600, fetch: fetch))
      refute_received :fetched
      assert first == second
      assert Path.wildcard(Path.join(Path.dirname(ctx.cache), "*")) == [ctx.cache]
    end

    test "a failed check is cached too, so an offline machine asks once an hour", ctx do
      fetch = fetching({:error, :econnrefused})
      assert {"", ""} == run(opts(ctx, fetch: fetch))
      assert_received :fetched
      assert File.read!(ctx.cache) == "#{@now}\n0.23.0\nmissing\n"

      assert {"", ""} == run(opts(ctx, now: @now + 60, fetch: fetch))
      refute_received :fetched

      assert {"", ""} == run(opts(ctx, now: @now + 3600, fetch: fetch))
      assert_received :fetched
    end

    test "a damaged or future-dated cache is ignored", ctx do
      File.mkdir_p!(Path.dirname(ctx.cache))

      for text <- [
            "",
            "garbage",
            "x\n0.23.1\navailable\n",
            "#{@now}\nnot-a-version\navailable\n",
            "#{@now}\n0.23.1\nmaybe\n",
            "#{@now + 5000}\n0.23.1\nmissing\n"
          ] do
        File.write!(ctx.cache, text)
        {_, err} = run(opts(ctx, fetch: fetching({:ok, json(release())})))
        assert err =~ "0.23.0 -> 0.23.1"
        assert_received :fetched
      end
    end

    test "the cache lives under XDG_CACHE_HOME, HOME, LOCALAPPDATA, then USERPROFILE" do
      env = fn vars -> fn name -> Map.get(vars, name) end end

      assert UpdateCheck.cache_path(env.(%{"XDG_CACHE_HOME" => "/x/cache", "HOME" => "/h"})) ==
               "/x/cache/muro/update-check"

      assert UpdateCheck.cache_path(env.(%{"HOME" => "/h"})) == "/h/.cache/muro/update-check"

      assert UpdateCheck.cache_path(env.(%{"XDG_CACHE_HOME" => "", "HOME" => "/h"})) ==
               "/h/.cache/muro/update-check"

      assert UpdateCheck.cache_path(env.(%{"XDG_CACHE_HOME" => "rel", "HOME" => "/h"})) ==
               "/h/.cache/muro/update-check"

      assert UpdateCheck.cache_path(
               env.(%{
                 "LOCALAPPDATA" => "C:\\Users\\a\\AppData\\Local",
                 "USERPROFILE" => "C:\\Users\\a"
               })
             ) == "C:\\Users\\a\\AppData\\Local/muro/update-check"

      assert UpdateCheck.cache_path(
               env.(%{"LOCALAPPDATA" => "rel", "USERPROFILE" => "C:\\Users\\a"})
             ) == "C:\\Users\\a/.cache/muro/update-check"

      assert UpdateCheck.cache_path(env.(%{"USERPROFILE" => "C:\\Users\\a"})) ==
               "C:\\Users\\a/.cache/muro/update-check"

      assert UpdateCheck.cache_path(env.(%{"XDG_CACHE_HOME" => "D:\\cache"})) ==
               "D:\\cache/muro/update-check"

      assert UpdateCheck.cache_path(env.(%{})) == nil
    end

    test "a fresh cache with CRLF line endings still works", ctx do
      File.mkdir_p!(Path.dirname(ctx.cache))
      File.write!(ctx.cache, "#{@now - 60}\r\n0.23.1\r\navailable\r\n")

      {_, err} = run(opts(ctx, fetch: fetching({:ok, "unused"})))
      assert err =~ "0.23.0 -> 0.23.1"
      refute_received :fetched
    end
  end

  describe "gates" do
    setup ctx do
      {:ok, fetch: fetching({:ok, json(release())}), ctx: ctx}
    end

    test "MURO_NO_UPDATE_CHECK suppresses the check", %{ctx: ctx, fetch: fetch} do
      for value <- ["1", "true", "yes", "anything"] do
        env = fn name -> if name == "MURO_NO_UPDATE_CHECK", do: value end
        assert {"", ""} == run(opts(ctx, env: env, fetch: fetch))
        refute_received :fetched
      end
    end

    test "CI suppresses the check", %{ctx: ctx, fetch: fetch} do
      for value <- ["true", "1", "github"] do
        env = fn name -> if name == "CI", do: value end
        assert {"", ""} == run(opts(ctx, env: env, fetch: fetch))
        refute_received :fetched
      end
    end

    test "an empty or false setting does not suppress the check", %{ctx: ctx, fetch: fetch} do
      for {name, value} <- [
            {"MURO_NO_UPDATE_CHECK", ""},
            {"MURO_NO_UPDATE_CHECK", "0"},
            {"MURO_NO_UPDATE_CHECK", "false"},
            {"MURO_NO_UPDATE_CHECK", "no"},
            {"MURO_NO_UPDATE_CHECK", "off"},
            {"CI", ""},
            {"CI", "0"},
            {"CI", "false"},
            {"CI", "no"},
            {"CI", "off"}
          ] do
        File.rm_rf!(ctx.cache)
        env = fn n -> if n == name, do: value end
        {_, err} = run(opts(ctx, env: env, fetch: fetch))
        assert err =~ "0.23.0 -> 0.23.1"
      end
    end

    test "it does not run outside the executable", %{ctx: ctx, fetch: fetch} do
      assert {"", ""} == run(opts(ctx, release?: false, fetch: fetch))
      refute_received :fetched
      refute File.exists?(ctx.cache)
    end

    test "Mix and the test suite are not the executable" do
      refute Muro.Application.release_cli?()
      refute UpdateCheck.enabled?(env: fn _ -> nil end)
    end

    test "the executable's own commands print no notice under Mix" do
      parent = self()

      stderr =
        capture_io(:stderr, fn ->
          out = capture_io(fn -> assert Muro.CLI.main(["--version"]) == 0 end)
          send(parent, {:out, out})
        end)

      assert stderr == ""
      assert_received {:out, "Muro v" <> _}
    end
  end

  describe "the default fetcher" do
    defp serve(reply) do
      {:ok, listen} =
        :gen_tcp.listen(0, [:binary, active: false, reuseaddr: true, ip: {127, 0, 0, 1}])

      {:ok, port} = :inet.port(listen)
      parent = self()

      pid =
        spawn_link(fn ->
          {:ok, sock} = :gen_tcp.accept(listen)
          {:ok, request} = :gen_tcp.recv(sock, 0, 5000)
          send(parent, {:request, request})
          reply.(sock)
        end)

      on_exit(fn ->
        Process.unlink(pid)
        Process.exit(pid, :kill)
        :gen_tcp.close(listen)
      end)

      "http://127.0.0.1:#{port}/repos/murolang/muro/releases/latest"
    end

    defp http(status, body) do
      fn sock ->
        :ok =
          :gen_tcp.send(
            sock,
            "HTTP/1.1 #{status}\r\ncontent-type: application/json\r\n" <>
              "content-length: #{byte_size(body)}\r\nconnection: close\r\n\r\n#{body}"
          )

        :gen_tcp.close(sock)
      end
    end

    test "reads a 200 from a local listener and prints the notice", ctx do
      url = serve(http("200 OK", json(release())))
      {out, err} = run(opts(ctx, url: url))

      assert out == ""
      assert err =~ "A new version of muro is available: 0.23.0 -> 0.23.1"
      assert_received {:request, request}
      assert request =~ "GET /repos/murolang/muro/releases/latest"
      assert request =~ ~r/user-agent: muro\/.* \(update check\)/i
      assert request =~ ~r/accept: application\/vnd.github\+json/i
    end

    test "a 403 rate limit is silent", ctx do
      url = serve(http("403 Forbidden", ~s({"message":"API rate limit exceeded"})))
      assert {"", ""} == run(opts(ctx, url: url))
      assert_received {:request, _}
    end

    test "a 404, a 500, and a redirect are silent", ctx do
      for status <- ["404 Not Found", "500 Internal Server Error", "302 Found"] do
        File.rm_rf!(ctx.cache)
        url = serve(http(status, json(release())))
        assert {"", ""} == run(opts(ctx, url: url))
      end
    end

    test "a 200 with a body that is not JSON is silent", ctx do
      url = serve(http("200 OK", "<html>captive portal</html>"))
      assert {"", ""} == run(opts(ctx, url: url))
    end

    test "a server that never answers is cut off by the timeout", ctx do
      url =
        serve(fn sock ->
          Process.sleep(10_000)
          :gen_tcp.close(sock)
        end)

      {micros, result} = :timer.tc(fn -> run(opts(ctx, url: url)) end)
      assert result == {"", ""}
      assert micros < 4_000_000
      assert File.read!(ctx.cache) == "#{@now}\n0.23.0\nmissing\n"
    end

    test "a refused connection is silent", ctx do
      {:ok, listen} = :gen_tcp.listen(0, ip: {127, 0, 0, 1})
      {:ok, port} = :inet.port(listen)
      :gen_tcp.close(listen)

      assert {"", ""} ==
               run(opts(ctx, url: "http://127.0.0.1:#{port}/repos/murolang/muro/releases/latest"))
    end

    test "the real endpoint is the GitHub latest release of murolang/muro" do
      assert UpdateCheck.url() == "https://api.github.com/repos/murolang/muro/releases/latest"
    end
  end

  describe "target/3" do
    test "maps the OS and the Erlang architecture string to the asset target" do
      assert UpdateCheck.target({:unix, :linux}, "x86_64-pc-linux-musl") == {:linux, :x86_64}

      assert UpdateCheck.target({:unix, :linux}, "aarch64-unknown-linux-gnu") ==
               {:linux, :aarch64}

      assert UpdateCheck.target({:unix, :darwin}, "aarch64-apple-darwin25.1.0") ==
               {:macos, :aarch64}

      assert UpdateCheck.target({:unix, :darwin}, "x86_64-apple-darwin24.0.0") ==
               {:macos, :x86_64}

      assert UpdateCheck.target({:win32, :nt}, "x86_64-pc-windows") == {:windows, :x86_64}
      assert UpdateCheck.target({:win32, :nt}, "win32", 8) == {:windows, :x86_64}
      assert UpdateCheck.target({:win32, :nt}, "win32", 4) == nil
      assert UpdateCheck.target({:win32, :nt}, "aarch64-pc-windows", 8) == nil

      assert UpdateCheck.target({:unix, :linux}, "riscv64-unknown-linux-gnu") == nil
    end
  end
end
