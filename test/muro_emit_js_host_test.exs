defmodule Muro.EmitJSHostTest do
  use ExUnit.Case, async: false

  @node System.find_executable("node")

  if System.get_env("CI") && is_nil(@node) do
    raise "node is required when CI is set and was not found on PATH"
  end

  @node_skip if(is_nil(@node), do: "node not on PATH", else: false)

  @fixture "test/fixtures/js-main"

  @smoke """
  session ping := recv Nat (send Nat end)

  place home := ambient
  place away := node a
  scheme local := fixed home
  move cross local : away

  def kept : run Nat := 0
  """

  test "a book with no cross matches the module main emitted" do
    dir = tmp()
    File.cp!("examples/half_ok.muro", Path.join(dir, "half_ok.muro"))
    assert {:ok, [mjs, dts, dmts]} = Muro.emit_js(Path.join(dir, "half_ok.muro"))

    assert File.read!(mjs) == File.read!(Path.join(@fixture, "half_ok.mjs"))
    assert File.read!(dts) == File.read!(Path.join(@fixture, "half_ok.d.ts"))
    assert File.read!(dmts) == File.read!(dts)
    assert File.read!(dmts) == File.read!(Path.join(@fixture, "half_ok.d.mts"))
  end

  test "place.muro exports kept and one cross, and a stay is not a call" do
    book = book!("examples/place.muro")
    {full, types} = render!(book, "place")
    {bare, bare_types} = render!(strip_host(book), "place")

    assert String.starts_with?(full, bare)
    rest = binary_part(full, byte_size(bare), byte_size(full) - byte_size(bare))
    assert String.starts_with?(rest, "\n\n// A cross is one host effect")
    assert full =~ "export function kept("
    assert full =~ "export function create(host)"
    assert full =~ "cross_local_at_away()"
    assert full =~ ~s|host.cross_local_at_away({ scheme: "local", place: "away", node: "a" })|
    refute full =~ "cross_local_at_home"
    refute full =~ "cross_poly_at_"
    assert types =~ "export type HostBoundary = {"
    assert types =~ "readonly node: string | null;"
    assert types =~ "export type HostEffects = {"
    assert types =~ "readonly cross_local_at_away: (boundary: HostBoundary) => unknown;"
    assert types =~ "export function create(host: HostEffects): {"
    assert types =~ "readonly cross_local_at_away: () => unknown;"
    assert bare_types == types |> String.replace(~r/\n\nexport type HostBoundary = \{.*\z/s, "")
    refute bare =~ "function create"
    refute bare_types =~ "HostEffects"

    assert {:ok, outline} = Muro.Emit.outline(:js, book, "place")
    assert "create" in outline.names
    assert "cross_local_at_away" in outline.names
    assert "export function create" in outline.clauses
  end

  test "a stay, a place, and a link do not export create" do
    stay =
      parse!("""
      place home := ambient
      place away := node a
      scheme local := fixed home
      move stay local : home
      def kept : run Nat := 0
      """)

    {full, types} = render!(stay, "stay")
    {bare, bare_types} = render!(strip_host(stay), "stay")
    assert full == bare
    assert types == bare_types
    refute full =~ "function create"

    seated = book!("examples/seated.muro")
    {seated_src, _} = render!(seated, "seated")
    {seated_bare, _} = render!(strip_host(seated), "seated")
    assert seated_src == seated_bare
    assert seated_src =~ "export function kept("
    refute seated_src =~ "function create"

    calls = book!("examples/session-calls.muro")
    {calls_src, calls_types} = render!(calls, "session-calls")
    {calls_bare, calls_bare_types} = render!(strip_host(calls), "session-calls")
    assert calls_src == calls_bare
    assert calls_types == calls_bare_types
    refute calls_src =~ "function create"
    assert calls_src =~ "export const nums ="
  end

  test "located.muro numbers the three crosses and still emits the stepper" do
    book = book!("examples/located.muro")
    {full, types} = render!(book, "located")
    {bare, _} = render!(strip_host(book), "located")

    assert String.starts_with?(full, bare)
    assert full =~ "export function kept("
    assert full =~ "export const ping ="
    assert full =~ "cross_local_at_away()"
    assert full =~ "cross_local_at_away_2()"
    assert full =~ "cross_local_at_away_3()"
    refute full =~ "cross_local_at_home"
    assert types =~ "export const ping: SessionStepper;"
    assert types =~ "readonly cross_local_at_away: (boundary: HostBoundary) => unknown;"
    assert types =~ "readonly cross_local_at_away_2: (boundary: HostBoundary) => unknown;"
    assert types =~ "readonly cross_local_at_away_3: (boundary: HostBoundary) => unknown;"

    missing = "missing host effect cross_local_at_away"
    assert full =~ missing
    assert full =~ "missing host effect cross_local_at_away_2"

    assert String.starts_with?(
             full |> String.split("missing host effect ", parts: 2) |> Enum.at(1),
             "cross_local_at_away\""
           )
  end

  test "a run that already took the name claims the next spelling" do
    book =
      parse!("""
      place home := ambient
      place away := node a
      scheme local := fixed home
      move cross local : away
      def create : run Nat := 0
      def cross_local_at_away : run Nat := 1
      """)

    {source, types} = render!(book, "clash")
    assert source =~ "export function create("
    assert source =~ "export function cross_local_at_away("
    assert source =~ "export function create_2(host)"
    assert source =~ "cross_local_at_away_2()"
    assert source =~ "host.cross_local_at_away_2("
    refute source =~ "export function create(host)"
    assert types =~ "export function create_2(host: HostEffects): {"
    assert types =~ "readonly cross_local_at_away_2: (boundary: HostBoundary) => unknown;"
    assert types =~ "export function create("
    assert types =~ "export function cross_local_at_away("
  end

  test "a hyphenated scheme uses the node spelling, not a folded join" do
    book =
      parse!("""
      place home := ambient
      place away := node a
      scheme local-read := fixed home
      move cross local-read : away
      def kept : run Nat := 0
      """)

    {source, types} = render!(book, "hyphen")
    ident = Muro.Emit.JS.source_id(Muro.Emit.Node.cross_base("local-read", "away"))
    assert ident =~ "muro__"
    refute ident =~ "cross_local"
    assert source =~ "host.#{ident}("
    assert source =~ ~s|scheme: "local-read"|
    assert types =~ "readonly #{ident}: (boundary: HostBoundary) => unknown;"
    refute source =~ "cross_local_read_at_away"
  end

  test "a book type that reuses an image alias is renamed, and every export is reserved" do
    image =
      Muro.Emit.JS.Host.exported_type_names() ++
        Muro.Emit.JS.Session.exported_type_names() ++
        Muro.Emit.JS.Repr.exported_type_names()

    assert image != []

    for name <- ~w(
          HostBoundary HostEffects
          SessionStep SessionType SessionExpected SessionState SessionError
          SessionInitError SessionTraceError SessionStepper
          ReprPath ReprReason ReprTable ReprDecode ReprEncode
        ) do
      assert name in image, "the image no longer exports #{name}"
    end

    decls =
      Enum.map_join(image, "\n\n", fn name ->
        ctor = String.downcase(name)

        """
        data #{name} : Type where
          #{ctor} : #{name}
        """
      end)

    dir = tmp()

    File.write!(Path.join(dir, "names.muro"), """
    #{decls}
    data Bool : Type where
      true : Bool
      false : Bool

    repr Bool := boolean

    session ping := recv Nat end

    place home := ambient
    place away := node a
    scheme local := fixed home
    move cross local : away

    def kept : run Nat := 0
    """)

    assert {:ok, [_mjs, dts, dmts]} = Muro.emit_js(Path.join(dir, "names.muro"))
    types = File.read!(dts)
    assert File.read!(dmts) == types

    reserved = Muro.Emit.JS.reserved_type_names()

    for name <- image do
      assert MapSet.member?(reserved, name), name
      assert types =~ "export type #{name}_k =", "missing #{name}_k"
      assert Regex.scan(~r/export type #{name}\b/, types) |> length() == 1, name
    end

    for name <- Muro.Emit.Name.type_alias_names(types) do
      assert MapSet.member?(reserved, name) or String.ends_with?(name, "_k") or name == "Bool",
             "export type #{name} is neither reserved nor a book type"
    end

    assert types =~ "export const ping: SessionStepper;"
    assert types =~ "kept(): Nat;"
  end

  test "the browser probe accepts chrome and skips when no browser is installed" do
    none = fn _ -> nil end
    assert Muro.EmitJSHostBrowserProbe.resolve(fn _ -> false end, none) == nil

    chrome = fn
      "google-chrome" -> "/usr/bin/google-chrome"
      _ -> nil
    end

    assert Muro.EmitJSHostBrowserProbe.resolve(fn _ -> false end, chrome) ==
             "/usr/bin/google-chrome"

    stable = fn
      "google-chrome-stable" -> "/opt/google/chrome"
      _ -> nil
    end

    assert Muro.EmitJSHostBrowserProbe.resolve(fn _ -> false end, stable) ==
             "/opt/google/chrome"

    just = fn
      "chrome" -> "/usr/bin/chrome"
      _ -> nil
    end

    assert Muro.EmitJSHostBrowserProbe.resolve(fn _ -> false end, just) == "/usr/bin/chrome"

    browser = fn
      "chromium-browser" -> "/usr/bin/chromium-browser"
      _ -> nil
    end

    assert Muro.EmitJSHostBrowserProbe.resolve(fn _ -> false end, browser) ==
             "/usr/bin/chromium-browser"

    both = fn
      "chromium" -> "/usr/bin/chromium-from-path"
      "chrome" -> "/usr/bin/chrome"
      _ -> nil
    end

    assert Muro.EmitJSHostBrowserProbe.resolve(fn _ -> false end, both) ==
             "/usr/bin/chromium-from-path"

    assert Muro.EmitJSHostBrowserProbe.resolve(fn path -> path == "/usr/bin/chromium" end, both) ==
             "/usr/bin/chromium"

    chrome_app = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
    chromium_app = "/Applications/Chromium.app/Contents/MacOS/Chromium"

    assert Muro.EmitJSHostBrowserProbe.resolve(fn path -> path == chrome_app end, none) ==
             chrome_app

    assert Muro.EmitJSHostBrowserProbe.resolve(fn path -> path == chromium_app end, none) ==
             chromium_app

    assert Muro.EmitJSHostBrowserProbe.resolve(fn path -> path == chrome_app end, just) ==
             "/usr/bin/chrome"

    assert Muro.EmitJSHostBrowserProbe.names() ==
             ~w(chromium chromium-browser google-chrome google-chrome-stable chrome)

    assert Muro.EmitJSHostBrowserProbe.apps() == [chrome_app, chromium_app]

    assert Muro.EmitJSHostBrowserProbe.skip_reason() ==
             "chromium/chrome is not installed; Node still runs the same module"
  end

  test "a cross that cannot name its binding is refused, and a bare place is not" do
    assert {:ok, place, _} = Muro.Emit.JS.render([%{kind: :place}], "x")
    assert {:ok, scheme, _} = Muro.Emit.JS.render([%{kind: :scheme}], "x")
    assert {:ok, move, _} = Muro.Emit.JS.render([%{kind: :move}], "x")
    refute place =~ "function create"
    refute scheme =~ "function create"
    refute move =~ "function create"

    assert {:error, "c:host (move): unknown scheme"} =
             Muro.Emit.JS.render([%{kind: :move, mark: :cross}], "x")

    assert {:error, "c:host (move): unknown place"} =
             Muro.Emit.JS.render(
               [%{kind: :move, mark: :cross, scheme: "local"}],
               "x"
             )

    assert {:error, "c:host in pong (read): unknown place"} =
             Muro.Emit.JS.render(
               [%{kind: :read, mark: :cross, name: "pong", endpoint: "ping-home"}],
               "x"
             )

    assert {:error, "c:host (read): unknown endpoint"} =
             Muro.Emit.JS.render([%{kind: :read, mark: :cross, place: "away"}], "x")

    assert {:error, "c:host in pong (read): unknown endpoint ping-home"} =
             Muro.Emit.JS.render(
               [
                 %{
                   kind: :read,
                   mark: :cross,
                   name: "pong",
                   endpoint: "ping-home",
                   place: "away"
                 }
               ],
               "x"
             )

    assert {:error, "c:host in pong (read): unknown scheme"} =
             Muro.Emit.JS.render(
               [
                 %{kind: :endpoint, name: "ping-home"},
                 %{
                   kind: :read,
                   mark: :cross,
                   name: "pong",
                   endpoint: "ping-home",
                   place: "away"
                 }
               ],
               "x"
             )

    assert {:ok, anon, _} =
             Muro.Emit.JS.render(
               [%{kind: :move, mark: :cross, scheme: "local", place: "away"}],
               "x"
             )

    assert anon =~ ~s|node: null|
    assert anon =~ "cross_local_at_away()"

    quoted = %{kind: :move, mark: :cross, scheme: "a\"b", place: "q\nr"}

    assert {:ok, escaped, _} = Muro.Emit.JS.render([quoted], "x")
    assert escaped =~ ~s|scheme: "a\\"b"|
    assert escaped =~ ~s|place: "q\\nr"|
    assert escaped =~ "node: null"

    read = [
      %{kind: :place, name: "away", place: {:node, "a"}},
      %{kind: :endpoint, name: "ping-home", scheme: "local"},
      %{kind: :read, mark: :cross, name: "pong", endpoint: "ping-home", place: "away"}
    ]

    assert {:ok, reading, _} = Muro.Emit.JS.render(read, "x")
    assert reading =~ "cross_local_at_away()"
    assert reading =~ ~s|node: "a"|

    pair = [
      %{kind: :move, mark: :cross, scheme: "local", place: "away"},
      %{kind: :move, mark: :cross, scheme: "local", place: "away"}
    ]

    assert {:ok, two, _} = Muro.Emit.JS.render(pair, "x")
    assert two =~ "cross_local_at_away()"
    assert two =~ "cross_local_at_away_2()"
    assert two =~ "missing host effect cross_local_at_away\""
    assert two =~ "missing host effect cross_local_at_away_2\""
  end

  @tag skip: @node_skip
  test "node supplies the host object, and a missing binding is refused at create" do
    dir = tmp()
    {mjs, _} = emit_example!(dir, "place")

    script = """
    import { create, kept } from "./#{Path.basename(mjs)}";
    function throws(fn) {
      try { fn(); return "no throw"; }
      catch (e) { return e.message; }
    }
    const box = { tag: "ok" };
    const a = create({
      cross_local_at_away(boundary) {
        if (boundary.scheme !== "local" || boundary.place !== "away" || boundary.node !== "a") {
          throw new Error("boundary");
        }
        return box;
      },
      extra() { return 9n; }
    });
    const b = create({
      cross_local_at_away() { return 2n; }
    });
    if (a.cross_local_at_away() !== box) throw new Error("passthrough");
    if (b.cross_local_at_away() !== 2n) throw new Error("second host");
    if (kept() !== 0n) throw new Error("kept");
    const lines = [
      "ok",
      throws(() => create({})),
      throws(() => create(null)),
      throws(() => create(undefined)),
      throws(() => create([])),
      throws(() => create(1)),
      throws(() => create(function () {}))
    ];
    console.log(lines.join("\\n"));
    """

    out = node!(write!(dir, "drive.mjs", script), dir)

    assert out ==
             """
             ok
             missing host effect cross_local_at_away
             missing host effects
             missing host effects
             missing host effects
             missing host effects
             missing host effects
             """
  end

  @tag skip: @node_skip
  test "node runs the smoke module: the cross, the session, and a missing host" do
    dir = tmp()
    write!(dir, "smoke.muro", @smoke)
    assert {:ok, [mjs, dts, dmts]} = Muro.emit_js(Path.join(dir, "smoke.muro"))
    assert File.read!(dts) == File.read!(dmts)
    assert File.read!(dts) =~ "export function create(host: HostEffects): {"
    assert File.read!(mjs) =~ "export const ping ="

    script = """
    import { create, kept, ping } from "./smoke.mjs";
    function throws(fn) {
      try { fn(); return "no throw"; }
      catch (e) { return e.message; }
    }
    const fx = create({
      cross_local_at_away(boundary) {
        if (boundary.scheme !== "local" || boundary.place !== "away" || boundary.node !== "a") {
          throw new Error("boundary");
        }
        return 7n;
      }
    });
    let state = ping.recv(ping.init(), 0n).ok;
    state = ping.send(state, 1n).ok;
    const line = fx.cross_local_at_away() + " " + kept() + " " + ping.done(state);
    console.log(line);
    console.log(throws(() => create({})));
    console.log(throws(() => create(null)));
    """

    assert node!(write!(dir, "drive.mjs", script), dir) ==
             """
             7 0 true
             missing host effect cross_local_at_away
             missing host effects
             """

    typecheck_smoke!(dir, mjs, dts)
  end

  @tag skip: @node_skip
  test "node runs the three located crosses and the ping stepper" do
    dir = tmp()
    emit_example!(dir, "located")

    script = """
    import { create, kept, ping } from "./located.mjs";
    const fx = create({
      cross_local_at_away() { return 1n; },
      cross_local_at_away_2() { return 2n; },
      cross_local_at_away_3() { return 3n; }
    });
    if (fx.cross_local_at_away() !== 1n) throw new Error("one");
    if (fx.cross_local_at_away_2() !== 2n) throw new Error("two");
    if (fx.cross_local_at_away_3() !== 3n) throw new Error("three");
    if (kept() !== 0n) throw new Error("kept");
    let state = ping.recv(ping.init(), 0n).ok;
    state = ping.send(state, 1n).ok;
    if (ping.done(state) !== true) throw new Error("done");
    let failed = false;
    try { create({}); }
    catch (e) {
      failed = e.message === "missing host effect cross_local_at_away";
    }
    if (!failed) throw new Error("missing");
    console.log("ok");
    """

    assert node!(write!(dir, "drive.mjs", script), dir) =~ "ok"
  end

  defp typecheck_smoke!(dir, mjs, dts) do
    tsc = tsc_bin()

    if is_binary(tsc) and File.regular?(tsc) do
      project = Path.join(dir, "ts")
      File.mkdir_p!(project)
      File.cp!(mjs, Path.join(project, "smoke.mjs"))
      File.cp!(dts, Path.join(project, "smoke.d.ts"))
      File.cp!(dts, Path.join(project, "smoke.d.mts"))

      File.write!(Path.join(project, "use.mts"), """
      import { create, kept, ping, type HostBoundary, type HostEffects } from "./smoke.mjs";

      const host: HostEffects = {
        cross_local_at_away(boundary: HostBoundary): unknown {
          return boundary.node === "a" ? 7n : 0n;
        }
      };

      const fx: { readonly cross_local_at_away: () => unknown } = create(host);
      const value: unknown = fx.cross_local_at_away();
      const n: bigint = kept();
      const started = ping.init();
      void value;
      void n;
      void started;
      """)

      assert tsc_status(project, tsc, ["use.mts"]) == 0

      File.write!(Path.join(project, "bad.mts"), """
      import { type HostEffects } from "./smoke.mjs";
      const host: HostEffects = {};
      void host;
      """)

      assert tsc_status(project, tsc, ["bad.mts"]) != 0
    end
  end

  defp tsc_status(dir, tsc, files) do
    listed = Enum.map_join(files, ", ", &~s("#{&1}"))

    File.write!(Path.join(dir, "tsconfig.json"), """
    {
      "compilerOptions": {
        "strict": true,
        "module": "nodenext",
        "moduleResolution": "nodenext",
        "target": "es2022",
        "noEmit": true,
        "skipLibCheck": true
      },
      "files": [#{listed}]
    }
    """)

    {_out, status} =
      System.cmd(tsc, ["--pretty", "false", "-p", "tsconfig.json"],
        cd: dir,
        stderr_to_stdout: true
      )

    status
  end

  # Lookup only, on purpose. This smoke check runs `tsc` if it is on `PATH` or
  # was installed under the shared temp directory by another test file, and
  # skips it otherwise. It does not install TypeScript itself, so this file
  # never waits on npm or on the install lock.
  defp tsc_bin do
    case System.find_executable("tsc") do
      path when is_binary(path) ->
        path

      nil ->
        path = Path.join(Muro.TestTmp.shared_dir(), "muro-tsc/node_modules/.bin/tsc")
        if File.regular?(path), do: path
    end
  end

  defp render!(book, stem) do
    assert {:ok, source, types} = Muro.Emit.JS.render(book, stem, path: stem <> ".muro")
    {source, types}
  end

  defp strip_host(book) do
    Enum.reject(book, fn entry ->
      Map.get(entry, :kind) in [:place, :scheme, :move, :endpoint, :read, :link, :seat]
    end)
  end

  defp book!(path) do
    assert {:ok, book} = Muro.Load.file(path)
    Muro.Prelude.for_emit(book)
  end

  defp parse!(src) do
    assert {:ok, book} = Muro.Parser.parse(src)
    Muro.Prelude.for_emit(book)
  end

  defp emit_example!(dir, name) do
    src = Path.join(dir, name <> ".muro")
    File.cp!(Path.join("examples", name <> ".muro"), src)
    assert {:ok, [mjs, dts, dmts]} = Muro.emit_js(src)
    assert File.read!(dts) == File.read!(dmts)
    {mjs, dts}
  end

  defp node!(script, dir) do
    {out, status} =
      System.cmd(@node, [script],
        cd: dir,
        stderr_to_stdout: true,
        env: [{"NO_COLOR", nil}, {"FORCE_COLOR", nil}]
      )

    assert status == 0, out
    out
  end

  defp write!(dir, name, src) do
    path = Path.join(dir, name)
    File.write!(path, src)
    path
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_js_host_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end

defmodule Muro.EmitJSHostBrowserProbe do
  @moduledoc false

  @names ~w(chromium chromium-browser google-chrome google-chrome-stable chrome)

  @apps [
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    "/Applications/Chromium.app/Contents/MacOS/Chromium"
  ]

  @skip "chromium/chrome is not installed; Node still runs the same module"

  def names, do: @names
  def apps, do: @apps
  def skip_reason, do: @skip

  def resolve(regular? \\ &File.regular?/1, find \\ &System.find_executable/1)
      when is_function(regular?, 1) and is_function(find, 1) do
    cond do
      regular?.("/usr/bin/chromium") -> "/usr/bin/chromium"
      path = Enum.find_value(@names, find) -> path
      path = Enum.find(@apps, regular?) -> path
      true -> nil
    end
  end
end

defmodule Muro.EmitJSHostBrowserTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 60_000

  # Resolved when this file is compiled. CI has Node and does not install
  # a browser. A missing browser skips this module. The Node run of the
  # same module is in Muro.EmitJSHostTest and still runs.
  @chromium Muro.EmitJSHostBrowserProbe.resolve()

  @chromium_skip if(is_nil(@chromium),
                   do: Muro.EmitJSHostBrowserProbe.skip_reason(),
                   else: false
                 )

  @moduletag skip: @chromium_skip

  @smoke """
  session ping := recv Nat (send Nat end)

  place home := ambient
  place away := node a
  scheme local := fixed home
  move cross local : away

  def kept : run Nat := 0
  """

  test "chromium loads the module and the page supplies the host effect" do
    dir = tmp()
    File.write!(Path.join(dir, "smoke.muro"), @smoke)
    assert {:ok, [mjs | _]} = Muro.emit_js(Path.join(dir, "smoke.muro"))
    assert Path.basename(mjs) == "smoke.mjs"

    html = Path.join(dir, "smoke.html")

    File.write!(html, """
    <!doctype html>
    <meta charset="utf-8">
    <pre id="out">pending</pre>
    <script type="module">
    window.addEventListener("error", (event) => {
      document.getElementById("out").textContent = "error " + event.message;
    });
    window.addEventListener("unhandledrejection", (event) => {
      document.getElementById("out").textContent = "error " + event.reason;
    });
    import { create, kept, ping } from "./smoke.mjs";
    const fx = create({
      cross_local_at_away(boundary) {
        const ok = boundary.scheme === "local" && boundary.place === "away" && boundary.node === "a";
        if (!ok) throw new Error("boundary");
        return 7n;
      }
    });
    let state = ping.recv(ping.init(), 0n).ok;
    state = ping.send(state, 1n).ok;
    document.getElementById("out").textContent =
      fx.cross_local_at_away() + " " + kept() + " " + ping.done(state);
    </script>
    """)

    profile = Path.join(dir, "chrome")
    File.mkdir_p!(profile)

    {out, status} =
      chromium!([
        "--headless=new",
        "--disable-gpu",
        "--no-first-run",
        "--no-default-browser-check",
        "--disable-extensions",
        "--disable-sync",
        "--user-data-dir=#{profile}",
        "--allow-file-access-from-files",
        "--virtual-time-budget=8000",
        "--dump-dom",
        html
      ])

    assert status == 0, out
    assert out =~ ~r/<pre id="out">\s*7 0 true\s*<\/pre>/
    refute out =~ ~r/<pre id="out">\s*(error|pending)/
  end

  # The module attribute is nil wherever Chromium was absent at compile
  # time, and System.cmd/3 rejects nil. This lookup runs only when the
  # skip tag did not fire.
  defp chromium!(args) do
    case browser() do
      bin when is_binary(bin) ->
        System.cmd(bin, args, stderr_to_stdout: true)

      nil ->
        flunk(Muro.EmitJSHostBrowserProbe.skip_reason())
    end
  end

  defp browser, do: Muro.EmitJSHostBrowserProbe.resolve()

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_js_browser_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
