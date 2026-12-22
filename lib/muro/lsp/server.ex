defmodule Muro.Lsp.Server do
  @moduledoc false

  use GenServer

  alias Muro.Check
  alias Muro.Lsp.{Analyze, Position, Transport, Uri}

  @default_debounce_ms 150

  # JSON-RPC 2.0 / LSP error codes
  @err_parse -32700
  @err_invalid_request -32600
  @err_invalid_params -32602
  @err_method_not_found -32601
  @err_server_not_initialized -32002

  @doc "Default debounce interval in milliseconds for `didChange` diagnostics."
  def default_debounce_ms, do: @default_debounce_ms

  @doc """
  Run the LSP server over standard input and output until `exit` or EOF.

  Returns the process exit code (`0` after `shutdown` + `exit` or EOF;
  `1` on `exit` without a preceding `shutdown`, or when standard input
  framing is invalid).
  """
  def run_stdio(opts \\ []) when is_list(opts) do
    device = Keyword.get(opts, :device, :standard_io)
    handle = Transport.prepare(device)

    try do
      {:ok, server} =
        start_link(
          Keyword.merge(opts,
            owner: self(),
            transport: handle
          )
        )

      server_ref = Process.monitor(server)
      {reader, reader_ref} = spawn_monitor(fn -> reader_loop(handle, server) end)

      try do
        wait_stdio(server, server_ref, reader, reader_ref)
      after
        if Process.alive?(reader), do: Process.exit(reader, :kill)
        stop_quietly(server)
      end
    after
      Transport.restore(handle)
    end
  end

  @doc "Start an LSP server process (used by `run_stdio/1` and in-process tests)."
  def start_link(opts) when is_list(opts) do
    GenServer.start_link(__MODULE__, opts)
  end

  @doc "Deliver a decoded JSON-RPC message map to a running server."
  def handle_message(server, message) when is_map(message) do
    GenServer.cast(server, {:message, message})
  end

  # -- GenServer callbacks ---------------------------------------------------

  @impl true
  def init(opts) do
    state = %{
      owner: Keyword.get(opts, :owner),
      transport: Keyword.fetch!(opts, :transport),
      fuel: Keyword.get(opts, :fuel, Check.default_fuel()),
      debounce_ms: Keyword.get(opts, :debounce_ms, @default_debounce_ms),
      root: Keyword.get(opts, :root, File.cwd!()),
      encoding: :utf16,
      initialized?: false,
      shutdown?: false,
      docs: %{},
      tasks: %{},
      # Monotonic per URI, including across didClose, so an in-flight check
      # cannot publish onto a document that was closed and opened again.
      generations: %{},
      analyzer: analyzer_fun(opts)
    }

    {:ok, state}
  end

  @impl true
  def handle_cast({:message, msg}, state) do
    dispatch_message(msg, state)
  end

  def handle_cast({:reader_error, {:parse_error, reason}}, state) do
    send_error(state, nil, @err_parse, "Parse error: #{reason}")
    {:noreply, state}
  end

  def handle_cast({:reader_error, :missing_content_length}, state) do
    send_error(state, nil, @err_invalid_request, "Missing Content-Length header")
    finish(state, 1)
  end

  def handle_cast({:reader_error, :invalid_content_length}, state) do
    send_error(state, nil, @err_invalid_request, "Invalid Content-Length header")
    finish(state, 1)
  end

  def handle_cast({:reader_error, :malformed_header}, state) do
    send_error(state, nil, @err_parse, "Malformed header")
    finish(state, 1)
  end

  def handle_cast({:reader_error, {:malformed_header, reason}}, state) do
    send_error(state, nil, @err_parse, "Malformed header: #{reason}")
    finish(state, 1)
  end

  def handle_cast({:reader_error, _io_error}, state) do
    finish(state, 0)
  end

  def handle_cast(:reader_eof, state) do
    finish(state, 0)
  end

  @impl true
  def handle_info({:debounced_check, uri, seq}, state) do
    case Map.get(state.docs, uri) do
      %{seq: ^seq} = doc ->
        doc = %{doc | timer_ref: nil}
        state = put_in(state, [:docs, uri], doc)
        {:noreply, start_check(uri, state)}

      _ ->
        {:noreply, state}
    end
  end

  def handle_info({:analysis_done, _uri, _seq, _analysis}, %{shutdown?: true} = state) do
    {:noreply, state}
  end

  def handle_info({:analysis_done, uri, seq, analysis}, state) do
    handle_info({:analysis_done, uri, seq, analysis, true}, state)
  end

  def handle_info(
        {:analysis_done, _uri, _seq, _analysis, _propagate?},
        %{shutdown?: true} = state
      ) do
    {:noreply, state}
  end

  def handle_info({:analysis_done, uri, seq, analysis, propagate?}, state) do
    case Map.get(state.docs, uri) do
      %{seq: ^seq} = doc ->
        doc = %{doc | analysis: analysis, analysis_seq: seq}
        state = put_in(state, [:docs, uri], doc)
        publish_diagnostics(state, uri, doc.version, analysis.diagnostics)
        state = if propagate?, do: recheck_dependents(doc.path, uri, state), else: state
        {:noreply, state}

      _ ->
        {:noreply, state}
    end
  end

  def handle_info({:DOWN, ref, :process, _pid, reason}, state) do
    case Map.pop(state.tasks, ref) do
      {nil, _tasks} ->
        {:noreply, state}

      {{_pid, uri, seq}, tasks} ->
        state = %{state | tasks: tasks}

        if reason != :normal and not state.shutdown? do
          case Map.get(state.docs, uri) do
            %{seq: ^seq} = doc ->
              diag = %{
                "range" => %{
                  "start" => %{"line" => 0, "character" => 0},
                  "end" => %{"line" => 0, "character" => 0}
                },
                "severity" => 1,
                "code" => "internal-error",
                "source" => "muro",
                "message" => "checker crashed: #{inspect(reason)}"
              }

              publish_diagnostics(state, uri, doc.version, [diag])

            _ ->
              :ok
          end
        end

        {:noreply, state}
    end
  end

  def handle_info(_other, state) do
    {:noreply, state}
  end

  # -- JSON-RPC dispatch -----------------------------------------------------

  defp dispatch_message(%{"method" => method} = msg, state) when is_binary(method) do
    has_id? = Map.has_key?(msg, "id")
    id = Map.get(msg, "id")
    params = Map.get(msg, "params") || %{}

    cond do
      method == "exit" ->
        code = if state.shutdown?, do: 0, else: 1
        finish(state, code)

      state.shutdown? ->
        if has_id?, do: send_error(state, id, @err_invalid_request, "server is shutting down")
        {:noreply, state}

      not state.initialized? and method != "initialize" ->
        if has_id? do
          send_error(state, id, @err_server_not_initialized, "server not initialized")
        end

        {:noreply, state}

      has_id? ->
        handle_request(method, id, params, state)

      true ->
        handle_notification(method, params, state)
    end
  end

  defp dispatch_message(%{"id" => id}, state) do
    send_error(state, id, @err_invalid_request, "missing method")
    {:noreply, state}
  end

  defp dispatch_message(_other, state) do
    {:noreply, state}
  end

  # -- Requests --------------------------------------------------------------

  defp handle_request("initialize", id, params, state) when is_map(params) do
    try do
      encoding = negotiate_encoding(params)
      root = workspace_root(params, state.root)

      enc_str = if encoding == :utf8, do: "utf-8", else: "utf-16"

      result = %{
        "capabilities" => %{
          "positionEncoding" => enc_str,
          "textDocumentSync" => %{
            "openClose" => true,
            "change" => 2,
            "save" => %{"includeText" => true}
          },
          "hoverProvider" => true,
          "documentSymbolProvider" => true,
          "definitionProvider" => true
        },
        "serverInfo" => %{
          "name" => "muro",
          "version" => server_version()
        }
      }

      state = %{state | initialized?: true, encoding: encoding, root: root}
      send_result(state, id, result)
      {:noreply, state}
    rescue
      _ ->
        send_error(state, id, @err_invalid_params, "invalid initialize params")
        {:noreply, state}
    end
  end

  defp handle_request("initialize", id, _params, state) do
    send_error(state, id, @err_invalid_params, "initialize params must be an object")
    {:noreply, state}
  end

  defp handle_request("shutdown", id, _params, state) do
    state = cancel_all_timers(state)
    state = invalidate_all_tasks(state)
    state = bump_open_docs(state)
    state = %{state | shutdown?: true}
    send_result(state, id, nil)
    {:noreply, state}
  end

  defp handle_request("textDocument/hover", id, params, state) do
    with %{"textDocument" => %{"uri" => uri}, "position" => pos} <- params,
         true <- is_binary(uri) and is_map(pos) do
      {analysis, state} = ensure_analysis(uri, state)

      result =
        if analysis do
          safe_call(fn -> Analyze.hover(analysis, pos, state.encoding) end, nil)
        else
          nil
        end

      send_result(state, id, result)
      {:noreply, state}
    else
      _ ->
        send_result(state, id, nil)
        {:noreply, state}
    end
  end

  defp handle_request("textDocument/documentSymbol", id, params, state) do
    with %{"textDocument" => %{"uri" => uri}} <- params,
         true <- is_binary(uri) do
      {analysis, state} = ensure_analysis(uri, state)

      result =
        if analysis do
          safe_call(fn -> Analyze.document_symbols(analysis, state.encoding) end, [])
        else
          []
        end

      send_result(state, id, result)
      {:noreply, state}
    else
      _ ->
        send_result(state, id, [])
        {:noreply, state}
    end
  end

  defp handle_request("textDocument/definition", id, params, state) do
    with %{"textDocument" => %{"uri" => uri}, "position" => pos} <- params,
         true <- is_binary(uri) and is_map(pos) do
      {analysis, state} = ensure_analysis(uri, state)

      result =
        if analysis do
          safe_call(fn -> Analyze.definition(analysis, pos, state.encoding) end, nil)
        else
          nil
        end

      send_result(state, id, result)
      {:noreply, state}
    else
      _ ->
        send_result(state, id, nil)
        {:noreply, state}
    end
  end

  defp handle_request(method, id, _params, state) do
    send_error(state, id, @err_method_not_found, "method not found: #{method}")
    {:noreply, state}
  end

  # -- Notifications ---------------------------------------------------------

  defp handle_notification("initialized", _params, state) do
    {:noreply, state}
  end

  defp handle_notification("textDocument/didOpen", params, state) do
    case params do
      %{"textDocument" => %{"uri" => uri, "text" => text} = td}
      when is_binary(uri) and is_binary(text) ->
        path = Uri.uri_to_path(uri, state.root)
        version = Map.get(td, "version")

        case Map.get(state.docs, uri) do
          %{timer_ref: timer_ref} -> cancel_timer(timer_ref)
          _ -> :ok
        end

        state = invalidate_tasks(state, uri)
        {seq, state} = bump_generation(state, uri)

        doc = %{
          uri: uri,
          path: path,
          text: text,
          version: version,
          seq: seq,
          analysis: nil,
          analysis_seq: 0,
          timer_ref: nil
        }

        state = put_in(state, [:docs, uri], doc)
        {:noreply, start_check(uri, state)}

      _ ->
        {:noreply, state}
    end
  end

  defp handle_notification("textDocument/didChange", params, state) do
    try do
      handle_did_change(params, state)
    rescue
      _ ->
        send_error(state, nil, @err_invalid_params, "invalid textDocument/didChange")
        {:noreply, state}
    end
  end

  defp handle_notification("textDocument/didSave", params, state) do
    case params do
      %{"textDocument" => %{"uri" => uri}} when is_binary(uri) ->
        case Map.get(state.docs, uri) do
          nil ->
            {:noreply, state}

          doc ->
            cancel_timer(doc.timer_ref)

            text =
              case Map.get(params, "text") do
                t when is_binary(t) and t != doc.text -> t
                _ -> doc.text
              end

            {seq, state} = bump_generation(state, uri)
            doc = %{doc | text: text, seq: seq, timer_ref: nil}
            state = put_in(state, [:docs, uri], doc)
            {:noreply, start_check(uri, state)}
        end

      _ ->
        {:noreply, state}
    end
  end

  defp handle_notification("textDocument/didClose", params, state) do
    case params do
      %{"textDocument" => %{"uri" => uri}} when is_binary(uri) ->
        {doc, docs} = Map.pop(state.docs, uri)
        if doc, do: cancel_timer(doc.timer_ref)
        state = %{state | docs: docs}
        state = invalidate_tasks(state, uri)
        {_seq, state} = bump_generation(state, uri)
        publish_diagnostics(state, uri, nil, [])
        state = if doc, do: recheck_dependents(doc.path, uri, state), else: state
        {:noreply, state}

      _ ->
        {:noreply, state}
    end
  end

  defp handle_notification(_method, _params, state) do
    {:noreply, state}
  end

  defp handle_did_change(params, state) do
    case params do
      %{"textDocument" => %{"uri" => uri} = td, "contentChanges" => changes}
      when is_binary(uri) and is_list(changes) ->
        case Map.get(state.docs, uri) do
          nil ->
            {:noreply, state}

          doc ->
            case Position.apply_content_changes(doc.text, changes, state.encoding) do
              {:ok, new_text} ->
                # A rejected change must leave the previous edit's timer running.
                cancel_timer(doc.timer_ref)
                version = Map.get(td, "version", doc.version)
                {seq, state} = bump_generation(state, uri)
                doc = %{doc | text: new_text, version: version, seq: seq, timer_ref: nil}
                state = put_in(state, [:docs, uri], doc)
                {:noreply, schedule_check(uri, seq, state)}

              {:error, _reason} ->
                send_error(state, nil, @err_invalid_params, "invalid textDocument/didChange")
                {:noreply, state}
            end
        end

      _ ->
        {:noreply, state}
    end
  end

  # -- Scheduling & analysis -------------------------------------------------

  defp schedule_check(uri, _seq, %{debounce_ms: 0} = state) do
    start_check(uri, state)
  end

  defp schedule_check(uri, seq, state) do
    timer_ref = Process.send_after(self(), {:debounced_check, uri, seq}, state.debounce_ms)
    update_in(state, [:docs, uri], &%{&1 | timer_ref: timer_ref})
  end

  defp start_check(uri, state, propagate? \\ true) do
    case Map.get(state.docs, uri) do
      nil ->
        state

      doc ->
        state = invalidate_tasks(state, uri)
        sources = open_sources(state)
        fuel = state.fuel
        encoding = state.encoding
        root = state.root
        server = self()
        seq = doc.seq
        analyzer = state.analyzer

        {pid, ref} =
          spawn_monitor(fn ->
            analysis =
              analyzer.(doc.path, doc.text,
                uri: uri,
                encoding: encoding,
                fuel: fuel,
                sources: sources,
                workspace_root: root
              )

            send(server, {:analysis_done, uri, seq, analysis, propagate?})
          end)

        put_in(state, [:tasks, ref], {pid, uri, seq})
    end
  end

  defp ensure_analysis(uri, state) do
    case Map.get(state.docs, uri) do
      %{analysis: analysis, analysis_seq: seq, seq: seq} when not is_nil(analysis) ->
        {analysis, state}

      %{} = doc ->
        cancel_timer(doc.timer_ref)
        state = invalidate_tasks(state, uri)

        analysis =
          state.analyzer.(doc.path, doc.text,
            uri: uri,
            encoding: state.encoding,
            fuel: state.fuel,
            sources: open_sources(state),
            workspace_root: state.root
          )

        doc = %{doc | analysis: analysis, analysis_seq: doc.seq, timer_ref: nil}
        state = put_in(state, [:docs, uri], doc)
        publish_diagnostics(state, uri, doc.version, analysis.diagnostics)
        state = recheck_dependents(doc.path, uri, state)
        {analysis, state}

      nil ->
        path = Uri.uri_to_path(uri, state.root)

        case File.read(path) do
          {:ok, text} ->
            analysis =
              state.analyzer.(path, text,
                uri: uri,
                encoding: state.encoding,
                fuel: state.fuel,
                sources: open_sources(state),
                workspace_root: state.root
              )

            {analysis, state}

          _ ->
            {nil, state}
        end
    end
  end

  defp recheck_dependents(changed_path, changed_uri, state) do
    expanded = Path.expand(changed_path)
    canon = Muro.Manifest.canonical(expanded)

    Enum.reduce(state.docs, state, fn
      {uri, %{analysis: %{imported_files: imported}}} = _entry, acc
      when uri != changed_uri ->
        if MapSet.member?(imported, expanded) or MapSet.member?(imported, canon) do
          doc = Map.fetch!(acc.docs, uri)
          cancel_timer(doc.timer_ref)
          {seq, acc} = bump_generation(acc, uri)
          acc = put_in(acc, [:docs, uri], %{doc | seq: seq, timer_ref: nil})
          start_check(uri, acc, false)
        else
          acc
        end

      _, acc ->
        acc
    end)
  end

  defp open_sources(state) do
    Enum.reduce(state.docs, %{}, fn {_uri, doc}, acc ->
      acc
      |> Map.put(doc.path, doc.text)
      |> Map.put(Muro.Manifest.canonical(doc.path), doc.text)
    end)
  end

  # -- Transport & framing ---------------------------------------------------

  defp reader_loop(handle, server) do
    try do
      case Transport.read_message(handle) do
        {:ok, msg} ->
          GenServer.cast(server, {:message, msg})
          reader_loop(handle, server)

        :eof ->
          GenServer.cast(server, :reader_eof)

        {:error, {:parse_error, _} = err} ->
          GenServer.cast(server, {:reader_error, err})
          reader_loop(handle, server)

        {:error, reason} ->
          # Missing, invalid, or non-UTF-8 headers have no body boundary.
          # Stop instead of reading the rest of the stream as the next header.
          GenServer.cast(server, {:reader_error, reason})
      end
    rescue
      e ->
        GenServer.cast(server, {:reader_error, {:malformed_header, Exception.message(e)}})
    catch
      kind, reason ->
        GenServer.cast(
          server,
          {:reader_error, {:malformed_header, Exception.format(kind, reason, [])}}
        )
    end
  end

  defp send_result(state, id, result) do
    write(state, %{"jsonrpc" => "2.0", "id" => id, "result" => result})
  end

  defp send_error(state, id, code, message) do
    write(state, %{
      "jsonrpc" => "2.0",
      "id" => id,
      "error" => %{"code" => code, "message" => message}
    })
  end

  defp publish_diagnostics(state, uri, version, diagnostics) do
    params = %{"uri" => uri, "diagnostics" => diagnostics}
    params = if is_integer(version), do: Map.put(params, "version", version), else: params

    write(state, %{
      "jsonrpc" => "2.0",
      "method" => "textDocument/publishDiagnostics",
      "params" => params
    })
  end

  defp write(state, message) do
    try do
      Transport.write_message(state.transport, message)
    rescue
      _ -> :ok
    catch
      _, _ -> :ok
    end
  end

  # -- Helpers ---------------------------------------------------------------

  defp negotiate_encoding(%{"capabilities" => %{"general" => %{"positionEncodings" => encs}}})
       when is_list(encs) do
    cond do
      "utf-16" in encs -> :utf16
      "utf-8" in encs -> :utf8
      true -> :utf16
    end
  end

  defp negotiate_encoding(_), do: :utf16

  defp workspace_root(params, default) when is_map(params) do
    cond do
      is_binary(params["rootUri"]) and params["rootUri"] != "" ->
        Uri.uri_to_path(params["rootUri"], default)

      is_binary(params["rootPath"]) and params["rootPath"] != "" ->
        Path.expand(params["rootPath"])

      match?([%{"uri" => u} | _] when is_binary(u) and u != "", params["workspaceFolders"]) ->
        [%{"uri" => u} | _] = params["workspaceFolders"]
        Uri.uri_to_path(u, default)

      true ->
        default
    end
  end

  defp server_version do
    case Application.spec(:muro, :vsn) do
      vsn when is_list(vsn) -> List.to_string(vsn)
      _ -> "0.0.0"
    end
  end

  defp cancel_all_timers(state) do
    docs =
      Map.new(state.docs, fn {uri, doc} ->
        cancel_timer(doc.timer_ref)
        {uri, %{doc | timer_ref: nil}}
      end)

    %{state | docs: docs}
  end

  defp cancel_timer(nil), do: :ok
  defp cancel_timer(ref) when is_reference(ref), do: Process.cancel_timer(ref)

  defp analyzer_fun(opts) do
    case Keyword.get(opts, :analyzer) do
      fun when is_function(fun, 3) -> fun
      _ -> &Analyze.analyze/3
    end
  end

  defp bump_generation(state, uri) do
    gen = Map.get(state.generations, uri, 0) + 1
    {gen, %{state | generations: Map.put(state.generations, uri, gen)}}
  end

  defp bump_open_docs(state) do
    Enum.reduce(Map.keys(state.docs), state, fn uri, acc ->
      {seq, acc} = bump_generation(acc, uri)
      put_in(acc, [:docs, uri], %{Map.fetch!(acc.docs, uri) | seq: seq})
    end)
  end

  defp invalidate_tasks(state, uri) do
    tasks =
      Enum.reduce(state.tasks, %{}, fn
        {ref, {pid, ^uri, _seq}}, acc ->
          Process.demonitor(ref, [:flush])
          kill_quietly(pid)
          acc

        {ref, task}, acc ->
          Map.put(acc, ref, task)
      end)

    %{state | tasks: tasks}
  end

  defp invalidate_all_tasks(state) do
    Enum.each(state.tasks, fn {ref, {pid, _uri, _seq}} ->
      Process.demonitor(ref, [:flush])
      kill_quietly(pid)
    end)

    %{state | tasks: %{}}
  end

  defp kill_quietly(pid) when is_pid(pid) do
    if Process.alive?(pid), do: Process.exit(pid, :kill)
  end

  defp kill_quietly(_), do: :ok

  defp wait_stdio(server, server_ref, reader, reader_ref) do
    receive do
      {:lsp_exit, ^server, code} ->
        Process.demonitor(server_ref, [:flush])
        code

      {:DOWN, ^server_ref, :process, ^server, _reason} ->
        0

      {:DOWN, ^reader_ref, :process, ^reader, :normal} ->
        wait_server(server, server_ref)

      {:DOWN, ^reader_ref, :process, ^reader, _reason} ->
        stop_quietly(server)
        1
    end
  end

  defp wait_server(server, server_ref) do
    receive do
      {:lsp_exit, ^server, code} ->
        Process.demonitor(server_ref, [:flush])
        code

      {:DOWN, ^server_ref, :process, ^server, _reason} ->
        0
    end
  end

  defp stop_quietly(server) do
    if is_pid(server) and Process.alive?(server) do
      try do
        GenServer.stop(server, :normal, 1_000)
      catch
        :exit, _ ->
          if Process.alive?(server), do: Process.exit(server, :kill)
      end
    end
  end

  defp finish(state, code) do
    state = cancel_all_timers(state)
    state = invalidate_all_tasks(state)
    if is_pid(state.owner), do: send(state.owner, {:lsp_exit, self(), code})
    {:stop, :normal, state}
  end

  defp safe_call(fun, fallback) do
    try do
      fun.()
    rescue
      _ -> fallback
    catch
      _, _ -> fallback
    end
  end
end
