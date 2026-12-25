defmodule Muro.LspTest do
  use ExUnit.Case, async: false

  alias Muro.Lsp.{Analyze, Position, Server, Transport, Uri}

  # -- Real stdio subprocess helper ------------------------------------------

  defp start_stdio_server(cli_args) do
    elixir = System.find_executable("elixir")
    assert is_binary(elixir), "elixir executable not found"

    pa_args =
      :code.get_path()
      |> Enum.map(&List.to_string/1)
      |> Enum.flat_map(&["-pa", &1])

    script =
      "Application.ensure_all_started(:muro); System.halt(Muro.CLI.main([\"lsp\" | System.argv()]))"

    port =
      Port.open({:spawn_executable, elixir}, [
        :binary,
        :stream,
        :exit_status,
        :use_stdio,
        args: pa_args ++ ["-e", script, "--" | cli_args]
      ])

    %{port: port, buffer: <<>>, queue: []}
  end

  defp send_msg(%{port: port} = client, msg) when is_map(msg) do
    Port.command(port, Transport.encode(msg))
    client
  end

  defp recv_msg(%{queue: [msg | rest]} = client, _timeout) do
    {msg, %{client | queue: rest}}
  end

  defp recv_msg(%{port: port, buffer: buf} = client, timeout) do
    receive do
      {^port, {:data, chunk}} ->
        {msgs, rest} = Transport.decode_stream(buf <> chunk)

        case msgs do
          [first | more] ->
            {first, %{client | buffer: rest, queue: more}}

          [] ->
            recv_msg(%{client | buffer: rest}, timeout)
        end

      {^port, {:exit_status, status}} ->
        flunk("LSP server exited unexpectedly with status #{status} (buffer: #{inspect(buf)})")
    after
      timeout ->
        flunk("Timed out waiting for LSP message (buffer: #{inspect(buf)})")
    end
  end

  defp recv_until(client, pred, timeout) do
    {msg, client} = recv_msg(client, timeout)

    if pred.(msg) do
      {msg, client}
    else
      recv_until(client, pred, timeout)
    end
  end

  defp recv_response(client, id, timeout \\ 10_000) do
    recv_until(client, &(Map.get(&1, "id") == id), timeout)
  end

  defp recv_diagnostics(client, uri, timeout \\ 10_000) do
    recv_until(
      client,
      fn msg ->
        Map.get(msg, "method") == "textDocument/publishDiagnostics" and
          get_in(msg, ["params", "uri"]) == uri
      end,
      timeout
    )
  end

  # The error and the debounced diagnostics can arrive in either order.
  defp recv_error_and_diagnostics(client, code, version, timeout \\ 10_000) do
    deadline = System.monotonic_time(:millisecond) + timeout
    do_recv_error_and_diagnostics(client, code, version, deadline, nil, nil)
  end

  defp do_recv_error_and_diagnostics(client, _code, _version, _deadline, error, diag)
       when not is_nil(error) and not is_nil(diag) do
    {error, diag, client}
  end

  defp do_recv_error_and_diagnostics(client, code, version, deadline, error, diag) do
    remaining = deadline - System.monotonic_time(:millisecond)

    if remaining <= 0 do
      flunk("Timed out waiting for error #{code} and publishDiagnostics version #{version}")
    end

    {msg, client} = recv_msg(client, remaining)

    cond do
      get_in(msg, ["error", "code"]) == code ->
        do_recv_error_and_diagnostics(client, code, version, deadline, msg, diag)

      Map.get(msg, "method") == "textDocument/publishDiagnostics" and
          get_in(msg, ["params", "version"]) == version ->
        do_recv_error_and_diagnostics(client, code, version, deadline, error, msg)

      true ->
        do_recv_error_and_diagnostics(client, code, version, deadline, error, diag)
    end
  end

  defp await_exit(%{port: port}, timeout \\ 10_000) do
    receive do
      {^port, {:exit_status, code}} -> code
      {^port, {:data, _}} -> await_exit(%{port: port}, timeout)
    after
      timeout -> flunk("Timed out waiting for LSP server exit")
    end
  end

  defp initialize(client, id) do
    root_path = File.cwd!()

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => id,
        "method" => "initialize",
        "params" => %{
          "processId" => nil,
          "rootUri" => Uri.path_to_uri(root_path),
          "capabilities" => %{}
        }
      })

    {resp, client} = recv_response(client, id)

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "method" => "initialized",
        "params" => %{}
      })

    {resp, client}
  end

  defp did_open(client, uri, text, version \\ 1) do
    send_msg(client, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => uri,
          "languageId" => "muro",
          "version" => version,
          "text" => text
        }
      }
    })
  end

  defp did_change(client, uri, text, version) do
    send_msg(client, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didChange",
      "params" => %{
        "textDocument" => %{"uri" => uri, "version" => version},
        "contentChanges" => [%{"text" => text}]
      }
    })
  end

  defp shutdown_and_exit(client, id) do
    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => id,
        "method" => "shutdown",
        "params" => nil
      })

    {resp, client} = recv_response(client, id)
    assert resp["result"] == nil

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "method" => "exit",
        "params" => nil
      })

    await_exit(client)
  end

  # -- In-process server helper for fast debouncing & multi-buffer tests -----

  defp start_inproc_server(opts) do
    parent = self()
    writer = fn framed -> send(parent, {:lsp_out, framed}) end
    {:ok, server} = Server.start_link(Keyword.merge(opts, owner: parent, transport: writer))
    server
  end

  defp recv_inproc(timeout \\ 5_000) do
    receive do
      {:lsp_out, framed} ->
        {[msg], <<>>} = Transport.decode_stream(framed)
        msg
    after
      timeout -> flunk("Timed out waiting for in-process LSP message")
    end
  end

  defp recv_inproc_until(pred, timeout \\ 5_000) do
    msg = recv_inproc(timeout)
    if pred.(msg), do: msg, else: recv_inproc_until(pred, timeout)
  end

  defp find_lsp_pos(text, needle) do
    {byte_off, _len} = :binary.match(text, needle)
    Position.byte_to_lsp(text, byte_off, :utf16)
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_lsp_test_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp initialize_inproc(server, id \\ 1) do
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => id,
      "method" => "initialize",
      "params" => %{"capabilities" => %{}}
    })

    assert %{"id" => ^id} = recv_inproc()
    :ok
  end

  defp recv_inproc_all_until(pred, acc \\ [], timeout \\ 5_000) do
    msg = recv_inproc(timeout)
    acc = [msg | acc]
    if pred.(msg), do: Enum.reverse(acc), else: recv_inproc_all_until(pred, acc, timeout)
  end

  defp blocking_analyzer do
    parent = self()

    fn path, text, opts ->
      send(parent, {:analysis_started, self(), text})

      receive do
        :release -> Analyze.analyze(path, text, opts)
      end
    end
  end

  defp write_locked_pkg(dir, name, files) when is_map(files) do
    File.write!(Path.join(dir, "muro.exs"), """
    [
      muro_deps: [
        #{name}: {:git, "https://example.com/#{name}.git", tag: "v1.0.0"}
      ]
    ]
    """)

    Enum.each(files, fn {rel, bytes} ->
      path = Path.join(dir, rel)
      File.mkdir_p!(Path.dirname(path))
      File.write!(path, bytes)
    end)

    {:ok, deps} = Muro.Manifest.load_deps(dir)
    prefix = "muro_deps/" <> name <> "/"

    hashed =
      files
      |> Enum.filter(fn {rel, _bytes} -> String.starts_with?(rel, prefix) end)
      |> Map.new(fn {rel, bytes} ->
        {String.replace_prefix(rel, prefix, ""), Muro.Hash.sha256(bytes)}
      end)

    packages =
      Map.new(deps, fn dep ->
        {dep.name,
         %{
           files: hashed,
           resolved: {:git, String.duplicate("ab", 20)},
           source: dep.source,
           version: "1.0.0"
         }}
      end)

    File.write!(Path.join(dir, "muro.lock"), Muro.Lock.encode(packages))
  end

  # -- End-to-end stdio tests ------------------------------------------------

  test "stdio LSP server handles initialize, half_ok.muro diagnostics, symbols, hover, definition, and clean shutdown" do
    client = start_stdio_server(["--debounce", "0"])
    {init_resp, client} = initialize(client, 1)

    caps = init_resp["result"]["capabilities"]
    assert caps["positionEncoding"] == "utf-16"
    assert caps["textDocumentSync"]["openClose"] == true
    assert caps["textDocumentSync"]["change"] == 2
    assert caps["hoverProvider"] == true
    assert caps["documentSymbolProvider"] == true
    assert caps["definitionProvider"] == true
    assert init_resp["result"]["serverInfo"]["name"] == "muro"

    path = Path.expand("examples/half_ok.muro")
    uri = Uri.path_to_uri(path)
    src = File.read!(path)

    client = did_open(client, uri, src)
    {diag_msg, client} = recv_diagnostics(client, uri)
    assert diag_msg["params"]["diagnostics"] == []

    # Document symbols
    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 2,
        "method" => "textDocument/documentSymbol",
        "params" => %{"textDocument" => %{"uri" => uri}}
      })

    {sym_resp, client} = recv_response(client, 2)
    symbols = sym_resp["result"]
    assert Enum.map(symbols, & &1["name"]) == ["plus", "IsEven", "half", "plus_suc", "half_ok"]

    for sym <- symbols do
      assert Position.range_contains?(sym["range"], sym["selectionRange"])
    end

    half_sym = Enum.find(symbols, &(&1["name"] == "half"))
    assert half_sym["detail"] == "run : Π (n : Nat) → Nat"

    # Hover on `half` call inside `half_ok` (line with Unicode symbols)
    half_call_pos = find_lsp_pos(src, "half n")

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 3,
        "method" => "textDocument/hover",
        "params" => %{"textDocument" => %{"uri" => uri}, "position" => half_call_pos}
      })

    {hover_resp, client} = recv_response(client, 3)
    assert hover_resp["result"]["contents"]["value"] =~ "def half : run Π (n : Nat) → Nat"

    # Hover on local binder `e2` at usage site `half_ok p e2`
    {use_off, _} = :binary.match(src, "half_ok p e2")
    e2_use_pos = Position.byte_to_lsp(src, use_off + byte_size("half_ok p "), :utf16)

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 4,
        "method" => "textDocument/hover",
        "params" => %{"textDocument" => %{"uri" => uri}, "position" => e2_use_pos}
      })

    {e2_hover, client} = recv_response(client, 4)
    assert e2_hover["result"]["contents"]["value"] =~ "e2 : IsEven suc(suc(p))"
    assert e2_hover["result"]["contents"]["value"] =~ "Local binder"

    # Go to definition on local variable `e2` jumps to its `λ (e2 : ...)` binder
    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 5,
        "method" => "textDocument/definition",
        "params" => %{"textDocument" => %{"uri" => uri}, "position" => e2_use_pos}
      })

    {e2_def, client} = recv_response(client, 5)
    assert e2_def["result"]["uri"] == uri
    # Line 46 (0-based 45): `| suc p => λ (e2 : IsEven suc(suc(p))) →`
    assert e2_def["result"]["range"]["start"]["line"] == 45

    # Go to definition on `plus_suc` call inside `half_ok`
    {ps_off, _} = :binary.match(src, "rewrite plus_suc (half p)")
    ps_pos = Position.byte_to_lsp(src, ps_off + byte_size("rewrite "), :utf16)

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 6,
        "method" => "textDocument/definition",
        "params" => %{"textDocument" => %{"uri" => uri}, "position" => ps_pos}
      })

    {ps_def, client} = recv_response(client, 6)
    assert ps_def["result"]["uri"] == uri
    # `def plus_suc` is on line 28 (0-based 27)
    assert ps_def["result"]["range"]["start"]["line"] == 27

    # Shutdown, verify post-shutdown request gets InvalidRequest, then exit 0
    client =
      send_msg(client, %{"jsonrpc" => "2.0", "id" => 7, "method" => "shutdown", "params" => nil})

    {shut_resp, client} = recv_response(client, 7)
    assert shut_resp["result"] == nil

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 8,
        "method" => "textDocument/documentSymbol",
        "params" => %{"textDocument" => %{"uri" => uri}}
      })

    {after_shut, client} = recv_response(client, 8)
    assert after_shut["error"]["code"] == -32600

    client = send_msg(client, %{"jsonrpc" => "2.0", "method" => "exit", "params" => nil})
    assert await_exit(client) == 0
  end

  test "stdio LSP server exits 1 when exit arrives without shutdown" do
    client = start_stdio_server(["--debounce", "0"])
    {_init, client} = initialize(client, 1)
    client = send_msg(client, %{"jsonrpc" => "2.0", "method" => "exit", "params" => nil})
    assert await_exit(client) == 1
  end

  test "stdio diagnostics match muro check for type errors, holes, mismatch parties, duplicates, and parse errors" do
    client = start_stdio_server(["--debounce", "0"])
    {_init, client} = initialize(client, 1)

    # 1. failed.muro (conversion error)
    failed_path = Path.expand("test/fixtures/check-json/failed.muro")
    failed_uri = Uri.path_to_uri(failed_path)
    failed_src = File.read!(failed_path)
    {:failures, [diagnose_item]} = Muro.Load.diagnose(failed_path)

    client = did_open(client, failed_uri, failed_src)
    {msg, client} = recv_diagnostics(client, failed_uri)
    [diag] = msg["params"]["diagnostics"]
    assert diag["severity"] == 1
    assert diag["source"] == "muro"
    assert diag["range"]["start"] == %{"line" => 0, "character" => 0}
    assert diag["range"]["end"] == %{"line" => 0, "character" => 23}
    assert diagnose_item.message =~ diag["message"]
    assert diag["message"] =~ "cannot convert Unit ≁ Nat"

    # Hover on refused `bad` shows declared type and refusal explanation
    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 10,
        "method" => "textDocument/hover",
        "params" => %{
          "textDocument" => %{"uri" => failed_uri},
          "position" => %{"line" => 0, "character" => 4}
        }
      })

    {bad_hover, client} = recv_response(client, 10)
    assert bad_hover["result"]["contents"]["value"] =~ "def bad : run Nat"
    assert bad_hover["result"]["contents"]["value"] =~ "Refused"
    assert bad_hover["result"]["contents"]["value"] =~ "cannot convert Unit ≁ Nat"

    # 2. hole.muro (exact UTF-16 range on `?`, expected + context, hover obligation)
    hole_path = Path.expand("test/fixtures/check-json/hole.muro")
    hole_uri = Uri.path_to_uri(hole_path)
    hole_src = File.read!(hole_path)

    client = did_open(client, hole_uri, hole_src)
    {hole_msg, client} = recv_diagnostics(client, hole_uri)
    [hole_diag] = hole_msg["params"]["diagnostics"]
    assert hole_diag["severity"] == 1
    assert hole_diag["code"] == "unsolved-hole"
    # `def goal : evidence {0 ≡ 0 : Nat} := ?` -> `?` is at UTF-16 column 37..38
    assert hole_diag["range"] == %{
             "start" => %{"line" => 0, "character" => 37},
             "end" => %{"line" => 0, "character" => 38}
           }

    assert hole_diag["message"] =~ "unsolved hole"
    assert hole_diag["message"] =~ "expected: {0 ≡ 0 : Nat}"
    assert hole_diag["message"] =~ "context: (empty)"

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 11,
        "method" => "textDocument/hover",
        "params" => %{
          "textDocument" => %{"uri" => hole_uri},
          "position" => %{"line" => 0, "character" => 37}
        }
      })

    {hole_hover, client} = recv_response(client, 11)
    assert hole_hover["result"]["contents"]["value"] =~ "unsolved hole"
    assert hole_hover["result"]["contents"]["value"] =~ "expected: {0 ≡ 0 : Nat}"

    # 3. mismatch.muro (multiple failures in book order + relatedInformation)
    mismatch_path = Path.expand("test/fixtures/check-json/mismatch.muro")
    mismatch_uri = Uri.path_to_uri(mismatch_path)
    mismatch_src = File.read!(mismatch_path)
    {:failures, mismatch_items} = Muro.Load.diagnose(mismatch_path)
    assert length(mismatch_items) == 2

    client = did_open(client, mismatch_uri, mismatch_src)
    {mis_msg, client} = recv_diagnostics(client, mismatch_uri)
    [wire_diag, untold_diag] = mis_msg["params"]["diagnostics"]
    assert wire_diag["range"]["start"]["line"] == 8
    assert wire_diag["message"] =~ "diverged"
    wire_rel = wire_diag["relatedInformation"]
    assert length(wire_rel) == 2
    assert Enum.any?(wire_rel, &(&1["message"] =~ "left party left"))
    assert Enum.any?(wire_rel, &(&1["message"] =~ "right party right"))

    assert untold_diag["range"]["start"]["line"] == 10
    untold_rel = untold_diag["relatedInformation"]
    assert length(untold_rel) == 2
    assert Enum.any?(untold_rel, &(&1["message"] =~ "role alice"))
    assert Enum.any?(untold_rel, &(&1["message"] =~ "role bob"))

    # 4. parse.muro (parse error does not crash server)
    parse_path = Path.expand("test/fixtures/check-json/parse.muro")
    parse_uri = Uri.path_to_uri(parse_path)
    parse_src = File.read!(parse_path)

    client = did_open(client, parse_uri, parse_src)
    {parse_msg, client} = recv_diagnostics(client, parse_uri)
    [parse_diag] = parse_msg["params"]["diagnostics"]
    assert parse_diag["severity"] == 1
    assert parse_diag["code"] == "parse-error"
    assert parse_diag["range"]["start"]["line"] == 0

    # Document symbols on unparseable doc returns [] without crashing
    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 12,
        "method" => "textDocument/documentSymbol",
        "params" => %{"textDocument" => %{"uri" => parse_uri}}
      })

    {sym_resp, client} = recv_response(client, 12)
    assert sym_resp["result"] == []

    # Recovery via didChange clears diagnostics
    client = did_change(client, parse_uri, "def ok : run Nat := 0\n", 2)
    {fixed_msg, client} = recv_diagnostics(client, parse_uri)
    assert fixed_msg["params"]["diagnostics"] == []

    assert shutdown_and_exit(client, 99) == 0
  end

  test "stdio LSP server reports out of fuel as a distinct warning status" do
    client = start_stdio_server(["--fuel", "1", "--debounce", "0"])
    {_init, client} = initialize(client, 1)

    path = Path.expand("test/fixtures/check-json/fuel.muro")
    uri = Uri.path_to_uri(path)
    src = File.read!(path)

    client = did_open(client, uri, src)
    {diag_msg, client} = recv_diagnostics(client, uri)
    diags = diag_msg["params"]["diagnostics"]
    assert diags != []
    assert Enum.all?(diags, &(&1["severity"] == 2))
    assert Enum.all?(diags, &(&1["code"] == "out-of-fuel"))

    id_diag = Enum.find(diags, &(&1["message"] =~ "id "))
    three_diag = Enum.find(diags, &(&1["message"] =~ "three "))
    assert id_diag["range"]["start"]["line"] == 0
    assert three_diag["range"]["start"]["line"] == 6

    assert shutdown_and_exit(client, 2) == 0
  end

  test "didChange is debounced and coalesces rapid edits" do
    server = start_inproc_server(debounce_ms: 80)

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 1,
      "method" => "initialize",
      "params" => %{"capabilities" => %{}}
    })

    assert %{"id" => 1} = recv_inproc()

    dir = tmp_dir()
    uri = Uri.path_to_uri(Path.join(dir, "unsaved.muro"))

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => uri,
          "languageId" => "muro",
          "version" => 1,
          "text" => "def a : run Nat := 0\n"
        }
      }
    })

    open_diag = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert open_diag["params"]["version"] == 1
    assert open_diag["params"]["diagnostics"] == []

    # Three rapid edits within the 80ms debounce window
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didChange",
      "params" => %{
        "textDocument" => %{"uri" => uri, "version" => 2},
        "contentChanges" => [%{"text" => "def a : run Nat :=\n"}]
      }
    })

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didChange",
      "params" => %{
        "textDocument" => %{"uri" => uri, "version" => 3},
        "contentChanges" => [%{"text" => "def a : run Nat := tt\n"}]
      }
    })

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didChange",
      "params" => %{
        "textDocument" => %{"uri" => uri, "version" => 4},
        "contentChanges" => [%{"text" => "def a : run Nat := 42\n"}]
      }
    })

    # Only version 4 should be published after the debounce window
    final_diag = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert final_diag["params"]["version"] == 4
    assert final_diag["params"]["diagnostics"] == []
    refute_receive {:lsp_out, _}, 120

    # didClose clears diagnostics
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didClose",
      "params" => %{"textDocument" => %{"uri" => uri}}
    })

    close_diag = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert close_diag["params"]["diagnostics"] == []

    GenServer.stop(server)
  end

  test "unsaved buffers resolve local, std:*, and prelude imports, and support go to definition" do
    dir = tmp_dir()
    dep_path = Path.join(dir, "dep.muro")
    main_path = Path.join(dir, "main.muro")

    File.write!(dep_path, """
    def answer : run Nat := 7
    """)

    # main.muro is not written to disk; it is only opened in memory.
    main_src = """
    import "dep.muro"
    import "std:list.muro"

    def demo : run Π (xs : List Nat) → Nat :=
      λ (xs : List Nat) →
        plus answer (length Nat xs)

    def sym-demo : evidence Π (n : Nat) → {n ≡ n : Nat} :=
      λ (n : Nat) → sym Nat n n refl
    """

    server = start_inproc_server(debounce_ms: 0, root: dir)

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 1,
      "method" => "initialize",
      "params" => %{"rootUri" => Uri.path_to_uri(dir), "capabilities" => %{}}
    })

    assert %{"id" => 1} = recv_inproc()

    main_uri = Uri.path_to_uri(main_path)
    dep_uri = Uri.path_to_uri(dep_path)

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => main_uri,
          "languageId" => "muro",
          "version" => 1,
          "text" => main_src
        }
      }
    })

    diag = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert diag["params"]["uri"] == main_uri
    assert diag["params"]["diagnostics"] == []

    # Go to definition on local import `answer` -> dep.muro
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 2,
      "method" => "textDocument/definition",
      "params" => %{
        "textDocument" => %{"uri" => main_uri},
        "position" => find_lsp_pos(main_src, "answer")
      }
    })

    dep_def = recv_inproc_until(&(&1["id"] == 2))
    assert dep_def["result"]["uri"] == dep_uri
    assert dep_def["result"]["range"]["start"]["line"] == 0

    # Go to definition on `std:list.muro` function `length`
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 3,
      "method" => "textDocument/definition",
      "params" => %{
        "textDocument" => %{"uri" => main_uri},
        "position" => find_lsp_pos(main_src, "length")
      }
    })

    std_def = recv_inproc_until(&(&1["id"] == 3))
    std_target_path = Uri.uri_to_path(std_def["result"]["uri"])
    assert String.ends_with?(std_target_path, "list.muro")
    assert File.regular?(std_target_path)
    # `def length` is on line 21 (0-based 20) of std:list.muro
    assert std_def["result"]["range"]["start"]["line"] == 20

    # Go to definition on `import "std:list.muro"` string literal
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 4,
      "method" => "textDocument/definition",
      "params" => %{
        "textDocument" => %{"uri" => main_uri},
        "position" => find_lsp_pos(main_src, "std:list.muro")
      }
    })

    imp_def = recv_inproc_until(&(&1["id"] == 4))
    assert String.ends_with?(Uri.uri_to_path(imp_def["result"]["uri"]), "list.muro")

    # Go to definition on prelude `sym`
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 5,
      "method" => "textDocument/definition",
      "params" => %{
        "textDocument" => %{"uri" => main_uri},
        "position" => find_lsp_pos(main_src, "sym Nat")
      }
    })

    pre_def = recv_inproc_until(&(&1["id"] == 5))
    pre_path = Uri.uri_to_path(pre_def["result"]["uri"])
    assert String.ends_with?(pre_path, "prelude.muro")
    assert File.regular?(pre_path)

    # Hover on `length` shows std:list.muro signature printed via Muro.Print
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 6,
      "method" => "textDocument/hover",
      "params" => %{
        "textDocument" => %{"uri" => main_uri},
        "position" => find_lsp_pos(main_src, "length")
      }
    })

    len_hover = recv_inproc_until(&(&1["id"] == 6))
    assert len_hover["result"]["contents"]["value"] =~ "def length : run"
    assert len_hover["result"]["contents"]["value"] =~ "std:list.muro"

    # Editing dep.muro in memory (without saving to disk!) invalidates main.muro
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => dep_uri,
          "languageId" => "muro",
          "version" => 1,
          "text" => "def answer : run Unit := tt\n"
        }
      }
    })

    rechecked =
      recv_inproc_until(fn msg ->
        msg["method"] == "textDocument/publishDiagnostics" and
          msg["params"]["uri"] == main_uri and
          msg["params"]["diagnostics"] != []
      end)

    assert Enum.any?(rechecked["params"]["diagnostics"], &(&1["message"] =~ "cannot convert"))

    GenServer.stop(server)
  end

  test "document symbols and hover cover data constructors, match binders, and protocol books" do
    # 1. examples/keyed-commands.muro
    kc_path = Path.expand("examples/keyed-commands.muro")
    kc_src = File.read!(kc_path)
    kc = Analyze.analyze(kc_path, kc_src)
    assert kc.diagnostics == []

    syms = Analyze.document_symbols(kc)

    assert Enum.map(syms, & &1["name"]) == [
             "Command",
             "Report",
             "task-work",
             "server-wait",
             "task",
             "server",
             "slot",
             "commands",
             "earlier-first"
           ]

    cmd_sym = Enum.find(syms, &(&1["name"] == "Command"))
    assert Enum.map(cmd_sym["children"], & &1["name"]) == ["command"]
    assert Position.range_contains?(cmd_sym["range"], hd(cmd_sym["children"])["range"])

    fam_sym = Enum.find(syms, &(&1["name"] == "commands"))
    assert Enum.map(fam_sym["children"], & &1["name"]) == ["command"]

    # 2. lib/muro/std/list.muro: constructors and pattern-bound variables
    list_path = Path.expand("lib/muro/std/list.muro")
    list_src = File.read!(list_path)
    list_a = Analyze.analyze(list_path, list_src)
    assert list_a.diagnostics == []

    list_syms = Analyze.document_symbols(list_a)
    list_sym = Enum.find(list_syms, &(&1["name"] == "List"))
    assert Enum.map(list_sym["children"], & &1["name"]) == ["nil", "cons"]

    # Hover on pattern binder `as` in `| cons _ as => suc (length A as)`
    {pat_off, _} = :binary.match(list_src, "| cons _ as => suc (length A as)")

    as_use_pos =
      Position.byte_to_lsp(list_src, pat_off + byte_size("| cons _ as => suc (length A "), :utf16)

    as_hover = Analyze.hover(list_a, as_use_pos)
    assert as_hover["contents"]["value"] =~ "as : List A"

    # Go to definition on `cons` in pattern jumps to constructor `cons` in `data List`
    cons_pat_pos = Position.byte_to_lsp(list_src, pat_off + byte_size("| "), :utf16)
    cons_def = Analyze.definition(list_a, cons_pat_pos)
    assert cons_def["uri"] == Uri.path_to_uri(list_path)
    assert cons_def["range"]["start"]["line"] == 6
  end

  test "duplicate name diagnostics cross-link both declarations" do
    dup_path = Path.expand("examples/bad_dup.muro")
    dup_src = File.read!(dup_path)
    analysis = Analyze.analyze(dup_path, dup_src)
    assert length(analysis.diagnostics) == 2

    for diag <- analysis.diagnostics do
      assert diag["severity"] == 1
      assert diag["code"] == "duplicate-name"
      assert length(diag["relatedInformation"]) == 1
    end
  end

  test "position conversions handle Unicode BMP and surrogate pairs accurately" do
    # `Π` is 2 UTF-8 bytes (1 UTF-16 unit), `≡` is 3 UTF-8 bytes (1 UTF-16 unit),
    # `😀` is 4 UTF-8 bytes (2 UTF-16 code units).
    line = "Π ≡ 😀 x"
    # Byte offsets: Π=0..2, ' '=2..3, ≡=3..6, ' '=6..7, 😀=7..11, ' '=11..12, x=12..13
    # UTF-16 chars: Π=0, ' '=1, ≡=2, ' '=3, 😀=4..6, ' '=6, x=7
    pos_x = Position.byte_to_lsp(line, 12, :utf16)
    assert pos_x == %{"line" => 0, "character" => 7}
    assert Position.lsp_to_byte(line, pos_x, :utf16) == 12

    pos_x_utf8 = Position.byte_to_lsp(line, 12, :utf8)
    assert pos_x_utf8 == %{"line" => 0, "character" => 12}
    assert Position.lsp_to_byte(line, pos_x_utf8, :utf8) == 12

    # Incremental edit on Unicode text
    assert {:ok, "Π ≡ 😀 Nat"} =
             Position.apply_content_changes(
               line,
               [
                 %{
                   "range" => %{
                     "start" => %{"line" => 0, "character" => 7},
                     "end" => %{"line" => 0, "character" => 8}
                   },
                   "text" => "Nat"
                 }
               ],
               :utf16
             )
  end

  test "incremental edits keep CRLF line endings and reject a malformed range" do
    crlf = "ab\r\ncd\r\n"

    assert {:ok, "ZZ\r\ncd\r\n"} =
             Position.apply_content_changes(
               crlf,
               [
                 %{
                   "range" => %{
                     "start" => %{"line" => 0, "character" => 0},
                     "end" => %{"line" => 0, "character" => 2}
                   },
                   "text" => "ZZ"
                 }
               ],
               :utf16
             )

    # End of line 0 is before the CRLF, so this deletes the break and joins the lines.
    assert {:ok, "abcd\r\n"} =
             Position.apply_content_changes(
               crlf,
               [
                 %{
                   "range" => %{
                     "start" => %{"line" => 0, "character" => 2},
                     "end" => %{"line" => 1, "character" => 0}
                   },
                   "text" => ""
                 }
               ],
               :utf16
             )

    assert {:error, :invalid_range} =
             Position.apply_content_changes(
               crlf,
               [
                 %{
                   "range" => %{
                     "start" => %{"line" => "0", "character" => 0},
                     "end" => %{"line" => 0, "character" => 1}
                   },
                   "text" => "X"
                 }
               ],
               :utf16
             )

    assert :error = Position.lsp_to_byte(crlf, %{"line" => "0", "character" => 0}, :utf16)
  end

  test "transport framing decodes chunked and multi-message UTF-8 streams" do
    m1 = %{"jsonrpc" => "2.0", "id" => 1, "method" => "test", "params" => %{"s" => "Π → λ"}}
    m2 = %{"jsonrpc" => "2.0", "id" => 2, "result" => %{"eq" => "{0 ≡ 0 : Nat}"}}
    wire = Transport.encode(m1) <> Transport.encode(m2)

    # Split mid-header / mid-body
    {part1, part2} = String.split_at(wire, 15)
    assert {[], ^part1} = Transport.decode_stream(part1)
    assert {[^m1, ^m2], <<>>} = Transport.decode_stream(part1 <> part2)

    bad_len = "Content-Length: nope\r\n\r\n" <> Transport.encode(m1)
    assert {[{:error, :invalid_content_length}], <<>>} = Transport.decode_stream(bad_len)

    negative = "Content-Length: -3\r\n\r\n{}"
    assert {[{:error, :invalid_content_length}], <<>>} = Transport.decode_stream(negative)

    non_utf8 = <<0xFF, 0xFE, "\r\n\r\n{\"a\":1}">>
    assert {[{:error, :malformed_header}], <<>>} = Transport.decode_stream(non_utf8)
  end

  test "CLI validates lsp options and rejects positional arguments" do
    assert {:raise, "", "--fuel must be a positive integer"} = Muro.CLI.Lsp.run(["--fuel", "0"])

    assert {:raise, "", "--debounce must be a non-negative integer"} =
             Muro.CLI.Lsp.run(["--debounce", "-5"])

    assert {:raise, "", "usage: mix muro.lsp [--fuel N] [--debounce MS]"} =
             Muro.CLI.Lsp.run(["extra.muro"])
  end

  test "stdio LSP server survives malformed JSON and unknown methods" do
    client = start_stdio_server(["--debounce", "0"])
    {_init, client} = initialize(client, 1)

    # Send malformed JSON with valid Content-Length framing
    bad_body = "{not valid json"
    Port.command(client.port, "Content-Length: #{byte_size(bad_body)}\r\n\r\n" <> bad_body)
    {parse_err, client} = recv_msg(client, 5_000)
    assert parse_err["error"]["code"] == -32700

    # Send unknown request method
    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 2,
        "method" => "textDocument/nonexistent",
        "params" => %{}
      })

    {not_found, client} = recv_response(client, 2)
    assert not_found["error"]["code"] == -32601

    assert shutdown_and_exit(client, 3) == 0
  end

  test "errors in an imported file attach to the import line with relatedInformation" do
    dir = tmp_dir()
    broken_path = Path.join(dir, "broken.muro")
    main_path = Path.join(dir, "main.muro")

    File.write!(broken_path, "def bad : run Nat := tt\n")
    main_src = "import \"broken.muro\"\ndef ok : run Nat := 0\n"

    analysis = Analyze.analyze(main_path, main_src, workspace_root: dir)
    assert [diag] = analysis.diagnostics
    assert diag["severity"] == 1
    # Diagnostic lands on the `import "broken.muro"` line (line 0)
    assert diag["range"]["start"]["line"] == 0
    assert [rel] = diag["relatedInformation"]
    assert rel["location"]["uri"] == Uri.path_to_uri(broken_path)
    assert rel["location"]["range"]["start"]["line"] == 0
  end

  test "doc clauses and axiom dependencies appear on hover and run-axiom refusals link the axiom" do
    dir = tmp_dir()
    path = Path.join(dir, "ax.muro")

    src = """
    axiom magic : evidence Nat

    def proof : evidence Nat := magic
    doc proof "Uses the magic axiom."

    def illegal : run Nat := magic
    """

    analysis = Analyze.analyze(path, src, workspace_root: dir)

    # `illegal` fails with both the mode-wall error and the axiom-in-run error
    assert length(analysis.diagnostics) == 2
    wall_diag = Enum.find(analysis.diagnostics, &(&1["code"] == "mode-wall"))
    ax_diag = Enum.find(analysis.diagnostics, &(&1["code"] == "axiom-in-run"))
    assert wall_diag["severity"] == 1
    assert wall_diag["message"] =~ "no promotion"
    assert ax_diag["severity"] == 1
    assert ax_diag["message"] =~ "a run depends on"
    assert Enum.any?(ax_diag["relatedInformation"], &(&1["message"] =~ "axiom magic"))

    # Hover on `illegal` shows the refusal explanations
    illegal_pos = find_lsp_pos(src, "illegal : run")
    illegal_hover = Analyze.hover(analysis, illegal_pos)
    assert illegal_hover["contents"]["value"] =~ "Violates the mode wall"
    assert illegal_hover["contents"]["value"] =~ "cannot depend on an axiom"

    # Hover on `proof` shows doc text and axiom dependency
    proof_pos = find_lsp_pos(src, "proof : evidence")
    proof_hover = Analyze.hover(analysis, proof_pos)
    assert proof_hover["contents"]["value"] =~ "def proof : evidence Nat"
    assert proof_hover["contents"]["value"] =~ "Uses the magic axiom."
    assert proof_hover["contents"]["value"] =~ "Depends on axiom"

    # Go to definition on `doc proof` jumps to `def proof`
    {doc_off, _} = :binary.match(src, "doc proof")
    doc_name_pos = Position.byte_to_lsp(src, doc_off + byte_size("doc "), :utf16)
    doc_def = Analyze.definition(analysis, doc_name_pos)
    assert doc_def["range"]["start"]["line"] == 2
  end

  test "incremental didChange applies a ranged CRLF edit and still accepts a full change" do
    server = start_inproc_server(debounce_ms: 0)
    initialize_inproc(server)

    dir = tmp_dir()
    uri = Uri.path_to_uri(Path.join(dir, "crlf.muro"))
    text = "def a : run Nat := tt\r\n"

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => uri,
          "languageId" => "muro",
          "version" => 1,
          "text" => text
        }
      }
    })

    open_diag = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert open_diag["params"]["diagnostics"] != []

    # "tt" is characters 19..21. The following character is the CR of CRLF, which stays.
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didChange",
      "params" => %{
        "textDocument" => %{"uri" => uri, "version" => 2},
        "contentChanges" => [
          %{
            "range" => %{
              "start" => %{"line" => 0, "character" => 19},
              "end" => %{"line" => 0, "character" => 21}
            },
            "text" => "0"
          }
        ]
      }
    })

    fixed = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert fixed["params"]["version"] == 2
    assert fixed["params"]["diagnostics"] == []

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 2,
      "method" => "textDocument/hover",
      "params" => %{
        "textDocument" => %{"uri" => uri},
        "position" => %{"line" => 0, "character" => 4}
      }
    })

    hover = recv_inproc_until(&(&1["id"] == 2))
    assert hover["result"]["contents"]["value"] =~ "run Nat"

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didChange",
      "params" => %{
        "textDocument" => %{"uri" => uri, "version" => 3},
        "contentChanges" => [%{"text" => "def a : run Nat := tt\n"}]
      }
    })

    again = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert again["params"]["version"] == 3
    assert again["params"]["diagnostics"] != []

    GenServer.stop(server)
  end

  test "reopening during an in-flight check ignores the stale analysis" do
    server = start_inproc_server(debounce_ms: 0, analyzer: blocking_analyzer())
    initialize_inproc(server)

    dir = tmp_dir()
    uri = Uri.path_to_uri(Path.join(dir, "reopen.muro"))
    bad = "def a : run Nat := tt\n"
    good = "def a : run Nat := 0\n"

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => uri,
          "languageId" => "muro",
          "version" => 1,
          "text" => bad
        }
      }
    })

    assert_receive {:analysis_started, bad_pid, ^bad}

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didClose",
      "params" => %{"textDocument" => %{"uri" => uri}}
    })

    close_diag = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert close_diag["params"]["diagnostics"] == []
    refute Map.has_key?(close_diag["params"], "version")

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => uri,
          "languageId" => "muro",
          "version" => 2,
          "text" => good
        }
      }
    })

    assert_receive {:analysis_started, good_pid, ^good}
    send(good_pid, :release)

    good_diag = recv_inproc_until(&(&1["method"] == "textDocument/publishDiagnostics"))
    assert good_diag["params"]["version"] == 2
    assert good_diag["params"]["diagnostics"] == []

    bad_ref = Process.monitor(bad_pid)
    send(bad_pid, :release)
    assert_receive {:DOWN, ^bad_ref, :process, ^bad_pid, _reason}, 5_000

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 4,
      "method" => "textDocument/hover",
      "params" => %{
        "textDocument" => %{"uri" => uri},
        "position" => %{"line" => 0, "character" => 4}
      }
    })

    msgs = recv_inproc_all_until(&(&1["id"] == 4))
    refute Enum.any?(msgs, &(&1["method"] == "textDocument/publishDiagnostics"))
    hover = Enum.find(msgs, &(&1["id"] == 4))
    assert hover["result"]["contents"]["value"] =~ "def a : run Nat"
    refute hover["result"]["contents"]["value"] =~ "cannot convert"

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 5,
      "method" => "textDocument/definition",
      "params" => %{
        "textDocument" => %{"uri" => uri},
        "position" => %{"line" => 0, "character" => 4}
      }
    })

    defn = recv_inproc_until(&(&1["id"] == 5))
    assert defn["result"]["uri"] == uri
    assert defn["result"]["range"]["start"]["line"] == 0

    GenServer.stop(server)
  end

  test "analysis that finishes after shutdown is not published" do
    server = start_inproc_server(debounce_ms: 0, analyzer: blocking_analyzer())
    initialize_inproc(server)

    dir = tmp_dir()
    uri = Uri.path_to_uri(Path.join(dir, "shutdown.muro"))
    text = "def a : run Nat := tt\n"

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => uri,
          "languageId" => "muro",
          "version" => 1,
          "text" => text
        }
      }
    })

    assert_receive {:analysis_started, pid, ^text}

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 2,
      "method" => "shutdown",
      "params" => nil
    })

    shutdown = recv_inproc_until(&(&1["id"] == 2))
    assert shutdown["result"] == nil

    ref = Process.monitor(pid)
    send(pid, :release)
    assert_receive {:DOWN, ^ref, :process, ^pid, _reason}, 5_000

    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 3,
      "method" => "textDocument/hover",
      "params" => %{
        "textDocument" => %{"uri" => uri},
        "position" => %{"line" => 0, "character" => 4}
      }
    })

    msgs = recv_inproc_all_until(&(&1["id"] == 3))
    refute Enum.any?(msgs, &(&1["method"] == "textDocument/publishDiagnostics"))
    hover = Enum.find(msgs, &(&1["id"] == 3))
    assert hover["error"]["code"] == -32600

    GenServer.stop(server)
  end

  test "malformed didChange and non-map initialize params keep the server up" do
    client = start_stdio_server(["--debounce", "0"])

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 1,
        "method" => "initialize",
        "params" => ["not", "an", "object"]
      })

    {bad_init, client} = recv_response(client, 1)
    assert bad_init["error"]["code"] == -32602
    assert bad_init["error"]["message"] =~ "initialize params"

    {_init, client} = initialize(client, 2)

    dir = tmp_dir()
    path = Path.join(dir, "edit.muro")
    uri = Uri.path_to_uri(path)
    text = "def a : run Nat := 0\n"
    client = did_open(client, uri, text)
    {open_diag, client} = recv_diagnostics(client, uri)
    assert open_diag["params"]["diagnostics"] == []

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "method" => "textDocument/didChange",
        "params" => %{
          "textDocument" => %{"uri" => uri, "version" => 2},
          "contentChanges" => [
            %{
              "range" => %{
                "start" => %{"line" => "0", "character" => 0},
                "end" => %{"line" => 0, "character" => 1}
              },
              "text" => "X"
            }
          ]
        }
      })

    {bad_change, client} = recv_msg(client, 5_000)
    assert bad_change["error"]["code"] == -32602
    assert bad_change["error"]["message"] =~ "invalid textDocument/didChange"

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "id" => 3,
        "method" => "textDocument/hover",
        "params" => %{
          "textDocument" => %{"uri" => uri},
          "position" => %{"line" => 0, "character" => 4}
        }
      })

    {hover, client} = recv_response(client, 3)
    assert hover["result"]["contents"]["value"] =~ "run Nat"

    assert shutdown_and_exit(client, 4) == 0
  end

  test "an invalid didChange leaves the pending debounce check running" do
    client = start_stdio_server(["--debounce", "50"])
    {_init, client} = initialize(client, 1)

    dir = tmp_dir()
    uri = Uri.path_to_uri(Path.join(dir, "pending.muro"))
    client = did_open(client, uri, "def a : run Nat := tt\n")
    {open_diag, client} = recv_diagnostics(client, uri)
    assert open_diag["params"]["version"] == 1
    assert open_diag["params"]["diagnostics"] != []

    client = did_change(client, uri, "def a : run Nat := 0\n", 2)

    client =
      send_msg(client, %{
        "jsonrpc" => "2.0",
        "method" => "textDocument/didChange",
        "params" => %{
          "textDocument" => %{"uri" => uri, "version" => 3},
          "contentChanges" => [
            %{
              "range" => %{
                "start" => %{"line" => "0", "character" => 0},
                "end" => %{"line" => 0, "character" => 1}
              },
              "text" => "X"
            }
          ]
        }
      })

    # No further edit. The version 2 check must still be published.
    {bad_change, diag, client} = recv_error_and_diagnostics(client, -32602, 2)
    assert bad_change["error"]["code"] == -32602
    assert bad_change["error"]["message"] =~ "invalid textDocument/didChange"
    assert diag["params"]["uri"] == uri
    assert diag["params"]["version"] == 2
    assert diag["params"]["diagnostics"] == []

    assert shutdown_and_exit(client, 4) == 0
  end

  test "a non-UTF-8 header and an invalid Content-Length close the server" do
    utf8 = start_stdio_server(["--debounce", "0"])
    {_init, utf8} = initialize(utf8, 1)
    Port.command(utf8.port, <<0xFF, 0xFE, "\r\n\r\n">>)
    {utf8_err, utf8} = recv_msg(utf8, 5_000)
    assert utf8_err["error"]["code"] == -32700
    assert utf8_err["error"]["message"] =~ "Malformed header"
    assert await_exit(utf8) == 1

    bad_len = start_stdio_server(["--debounce", "0"])
    {_init, bad_len} = initialize(bad_len, 1)
    Port.command(bad_len.port, "Content-Length: nope\r\n\r\n{\"jsonrpc\":\"2.0\"}")
    {len_err, bad_len} = recv_msg(bad_len, 5_000)
    assert len_err["error"]["code"] == -32600
    assert len_err["error"]["message"] =~ "Content-Length"
    assert await_exit(bad_len) == 1
  end

  test "a pkg: import error is pinned to that import, not the first import" do
    dir = tmp_dir()

    write_locked_pkg(dir, "shared", %{
      "muro_deps/shared/ok.muro" => "def ok : run Nat := 0\n",
      "muro_deps/shared/broken.muro" => "def bad : run Nat := suc\n"
    })

    main_path = Path.join(dir, "main.muro")

    main_src = """
    import "std:bool.muro"
    import "pkg:shared/ok.muro"
    import "pkg:shared/broken.muro"
    def use : run Nat := bad
    """

    analysis = Analyze.analyze(main_path, main_src, workspace_root: dir)
    pinned = Enum.filter(analysis.diagnostics, &String.contains?(&1["message"], "broken.muro"))
    assert pinned != []

    assert Enum.all?(pinned, fn diag ->
             diag["range"]["start"]["line"] == 2
           end)
  end

  test "closing an edited imported buffer rechecks open dependents against disk" do
    server = start_inproc_server(debounce_ms: 0)
    dir = tmp_dir()
    dep_path = Path.join(dir, "dep.muro")
    main_path = Path.join(dir, "main.muro")

    File.write!(dep_path, "def helper : run Nat := 0\n")
    main_src = "import \"dep.muro\"\ndef use : run Nat := helper\n"
    File.write!(main_path, main_src)

    dep_uri = Uri.path_to_uri(dep_path)
    main_uri = Uri.path_to_uri(main_path)

    # Also exercise LSP 3.17 workspaceFolders fallback when rootUri is omitted.
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "id" => 1,
      "method" => "initialize",
      "params" => %{
        "rootUri" => nil,
        "workspaceFolders" => [%{"uri" => Uri.path_to_uri(dir), "name" => "tmp"}]
      }
    })

    init_resp = recv_inproc_until(&(&1["id"] == 1))
    assert init_resp["result"]["capabilities"]["hoverProvider"] == true

    # Open dep.muro with an unsaved broken edit.
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => dep_uri,
          "languageId" => "muro",
          "version" => 1,
          "text" => "def other : run Nat := 0\n"
        }
      }
    })

    _dep_diag =
      recv_inproc_until(
        &(&1["method"] == "textDocument/publishDiagnostics" and &1["params"]["uri"] == dep_uri)
      )

    # Open main.muro; it fails because unsaved dep.muro removed `helper`.
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didOpen",
      "params" => %{
        "textDocument" => %{
          "uri" => main_uri,
          "languageId" => "muro",
          "version" => 1,
          "text" => main_src
        }
      }
    })

    main_broken =
      recv_inproc_until(
        &(&1["method"] == "textDocument/publishDiagnostics" and &1["params"]["uri"] == main_uri)
      )

    assert main_broken["params"]["diagnostics"] != []

    # Close dep.muro (discarding the unsaved overlay); main.muro must automatically recheck and pass.
    Server.handle_message(server, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/didClose",
      "params" => %{"textDocument" => %{"uri" => dep_uri}}
    })

    main_fixed =
      recv_inproc_until(
        &(&1["method"] == "textDocument/publishDiagnostics" and &1["params"]["uri"] == main_uri)
      )

    assert main_fixed["params"]["diagnostics"] == []
    GenServer.stop(server)
  end

  test "CRLF past-EOL clamp, UTF-8 boundary snapping, and malformed hover/definition positions stay safe" do
    crlf = "ab\r\ncd\r\n"

    assert {:ok, "ZZ\r\ncd\r\n"} =
             Position.apply_content_changes(
               crlf,
               [
                 %{
                   "range" => %{
                     "start" => %{"line" => 0, "character" => 0},
                     "end" => %{"line" => 0, "character" => 9999}
                   },
                   "text" => "ZZ"
                 }
               ],
               :utf16
             )

    # "→" is 3 UTF-8 bytes; byte column 1 inside it snaps to 0 instead of splitting UTF-8.
    assert {:ok, "X→"} =
             Position.apply_content_changes(
               "→",
               [
                 %{
                   "range" => %{
                     "start" => %{"line" => 0, "character" => 0},
                     "end" => %{"line" => 0, "character" => 1}
                   },
                   "text" => "X"
                 }
               ],
               :utf8
             )

    analysis = Analyze.analyze("/tmp/bad_pos.muro", "def a : run Nat := 0\n")
    assert Analyze.hover(analysis, %{"line" => "bad", "character" => 0}) == nil
    assert Analyze.definition(analysis, %{"line" => "bad", "character" => 0}) == nil
  end

  test "LSP hover and go-to-definition resolve repeated binder names in coe and hcom" do
    src = """
    def sym2 : evidence Π (-A : Type) → Π (a : A) → Π (-b : A) →
      Π (p : {a ≡ b : (_ : I) → A}) → {b ≡ a : (_ : I) → A} :=
      λ (-A : Type) → λ (a : A) → λ (-b : A) → λ (p : {a ≡ b : (_ : I) → A}) →
        λ (j : I) → hcom i0 i1 (λ _ → A) j (λ k → p @ k) (λ k → a) (λ _ → a)
    """

    analysis = Analyze.analyze("/tmp/hcom_lsp.muro", src)
    line4 = Enum.at(String.split(src, "\n"), 3)

    utf16_col = fn prefix_match, offset ->
      {idx, _} = :binary.match(line4, prefix_match)

      byte_size(
        :unicode.characters_to_binary(
          binary_part(line4, 0, idx + offset),
          :utf8,
          {:utf16, :little}
        )
      )
      |> div(2)
    end

    col_k1_binder = utf16_col.("(λ k → p @ k)", byte_size("(λ "))
    col_k1_use = utf16_col.("(λ k → p @ k)", byte_size("(λ k → p @ "))
    col_k2_binder = utf16_col.("(λ k → a)", byte_size("(λ "))

    assert %{"contents" => %{"value" => hover2}} =
             Analyze.hover(analysis, %{"line" => 3, "character" => col_k2_binder})

    assert hover2 =~ "k : I"

    assert %{"range" => %{"start" => %{"line" => 3, "character" => ^col_k1_binder}}} =
             Analyze.definition(analysis, %{"line" => 3, "character" => col_k1_use})

    # Annotated binder named `I` (`(λ (I : I) → ...)`) resolves the binder token, not `: I`.
    src_i = "def c : evidence Nat := coe i0 i1 (λ (I : I) → Nat) 0\n"
    analysis_i = Analyze.analyze("/tmp/coe_i_lsp.muro", src_i)
    {idx_b, _} = :binary.match(src_i, "(I : I)")

    col_i_binder =
      div(
        byte_size(
          :unicode.characters_to_binary(
            binary_part(src_i, 0, idx_b + 1),
            :utf8,
            {:utf16, :little}
          )
        ),
        2
      )

    assert %{"contents" => %{"value" => hover_i}} =
             Analyze.hover(analysis_i, %{"line" => 0, "character" => col_i_binder})

    assert hover_i =~ "I : I"
  end
end
