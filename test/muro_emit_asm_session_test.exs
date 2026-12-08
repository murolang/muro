defmodule Muro.EmitAsmSessionTest do
  use ExUnit.Case, async: false

  import Bitwise
  import ExUnit.CaptureIO

  alias Muro.Emit.AsmSession

  @abi AsmSession.abi()
  @fixtures "test/fixtures/asm"
  @ws "test/fixtures/muro-http/ws"

  @linker """
  ENTRY(Reset_Handler)

  MEMORY
  {
    FLASH (rx) : ORIGIN = 0x00000000, LENGTH = 256K
    RAM (rwx)  : ORIGIN = 0x20000000, LENGTH = 16K
  }

  SECTIONS
  {
    .text : {
      KEEP(*(.vectors))
      *(.text*)
      *(.rodata*)
      . = ALIGN(4);
    } > FLASH

    .data : { *(.data*) } > RAM

    .bss : {
      . = ALIGN(4);
      __bss_start = .;
      *(.bss*)
      *(COMMON)
      . = ALIGN(4);
      __bss_end = .;
    } > RAM

    _stack_top = ORIGIN(RAM) + LENGTH(RAM);
  }
  """

  # -- traces against --backend fsm ------------------------------------------

  @trace_books [
    Path.join(@fixtures, "sessions.muro"),
    "examples/recursive.muro",
    "examples/ping.muro",
    "examples/indexed.muro",
    "examples/dual.muro",
    "examples/linear.muro",
    "examples/two-phase-commit.muro"
  ]

  test "every emitted session agrees with --backend fsm on seeded traces, refusals included" do
    for {src, n} <- Enum.with_index(@trace_books) do
      dir = tmp_dir()
      stem = Path.basename(src, ".muro")
      path = Path.join(dir, stem <> ".muro")
      File.cp!(src, path)
      source = File.read!(emit_asm!(dir, stem))

      # A book of Nat runs keeps the arena for those runs; the steppers
      # never touch it.
      checked = if source =~ "muro_suc", do: session_text(source), else: source
      assert_zero_heap(dir, stem, checked)

      sessions = emitted(source)
      assert sessions != [], "#{src}: no session emitted"

      mod = Module.concat(__MODULE__, "Fsm#{n}")
      {:ok, fsm} = Muro.emit_fsm(path, mod)
      Code.compile_string(fsm)
      reps = reps!(path)

      :rand.seed(:exsss, {7, 11, 13 + n})

      traces =
        for {name, _base} <- sessions, _ <- 1..16 do
          {name, gen_trace(mod, name, reps, 9)}
        end

      expected = Enum.map_join(Enum.with_index(traces), "", &ref_line(mod, reps, &1))
      out = run_c!(dir, stem, trace_host(sessions, traces))
      assert out == expected, "#{src}:\n#{diff_hint(out, expected)}"

      # Every refusal kind turns up in the traces.
      assert out =~ ~r/ 1:/ and out =~ ~r/ 2:/ and out =~ ~r/ 0:/
    end
  end

  test "a session outside the fragment is omitted with its reason; runs and the rest stay" do
    dir = tmp_dir()
    File.cp!("examples/value-protocols.muro", Path.join(dir, "vp.muro"))
    source = File.read!(emit_asm!(dir, "vp"))
    assert_zero_heap(dir, "vp", source)

    # The runs the book had before sessions were emitted.
    for run <- ~w(late as_bytes as_headers), do: assert(source =~ ".global #{run}\n")

    assert source =~ "@ session sized is not emitted: it takes parameters"
    assert source =~ "@ session counted is not emitted: esend is an evidence action"
    assert source =~ "@ session sized3 is not emitted: payload"

    for s <- ~w(server client gate gate_back loop spin srv),
        do: assert(source =~ ".global muro_sess_#{s}_step\n")

    refute source =~ "muro_sess_sized_"
    refute source =~ "muro_sess_counted_"

    {:ok, book} = Muro.Load.file(Path.join(dir, "vp.muro"), [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, {kept, omitted}} = Muro.Emit.Asm.session_layout(book, "vp")
    assert Enum.map(omitted, &elem(&1, 0)) == ~w(sized sized3 sized3-back counted counted-back)
    assert "gate" in Enum.map(kept, & &1.name)

    # The fixture's pair session too, and a Nat-fragment book with a session.
    File.write!(Path.join(dir, "nat.muro"), """
    def two : run Nat := 2
    session ping := recv Nat (send (Nat × Nat) end)
    session pong := recv Nat (send Nat end)
    """)

    nat = File.read!(emit_asm!(dir, "nat"))
    assert nat =~ ".global two\n"
    assert nat =~ "@ session ping is not emitted: payload"
    assert nat =~ ".global muro_sess_pong_step\n"
  end

  test "session labels never clash with a run of the same name" do
    dir = tmp_dir()

    File.write!(Path.join(dir, "clash.muro"), """
    data Frame : Type where
      bytes : Frame
      headers : Frame

    def muro_sess_s_init : run Frame := bytes

    session s := recv (f : Frame) (case f
      | bytes => send Nat end
      | headers => end)
    """)

    src = File.read!(emit_asm!(dir, "clash"))
    assert src =~ ".global muro_sess_s_init\n"
    assert src =~ ".global muro_sess_s_2_init\n"
    assert src =~ ".global muro_sess_s_2_step\n"
    assert_zero_heap(dir, "clash", src)
  end

  test "the run-case guard keeps a protocol-image run and omits it outside that image" do
    dir = tmp_dir()
    path = Path.join(dir, "run_case.muro")

    File.write!(path, """
    data Frame : Type where
      bytes : Frame
      headers : Frame

    data Bool : Type where
      true : Bool
      false : Bool

    def late : run Π (+ f : Frame) → Bool :=
      λ (+ f : Frame) →
        match f motive (λ _ → Bool)
          | bytes => true
          | headers => false

    session s :=
      recv (f : Frame) (case (late f)
        | true => send Nat end
        | false => end)
    """)

    {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book)
    names = Map.new(funs, fn f -> {f.name, String.replace(f.name, "-", "_")} end)
    used = MapSet.new(Map.values(names))

    # A Nat-image render can never reach a run-case scrutinee: a book
    # with a non-Nat run is the protocol image or `asm:scope`. So this
    # checks the guard directly, on both settings of `proto?`.
    kept = AsmSession.compile(book, path, funs, names, used, true) |> Enum.join("\n")
    assert kept =~ "@ session s: one state word"
    assert kept =~ ".global muro_sess_s_step\n"
    assert kept =~ "bl late\n"

    reason = "run late is not a protocol-image run from that data word to all-nullary data"

    assert AsmSession.compile(book, path, funs, names, used, false) == [
             "@ session s is not emitted: " <> reason
           ]
  end

  test "bit_tag maps b0 and b1 and throws an omit for any other Bit arm" do
    assert AsmSession.bit_tag("b0") == 0
    assert AsmSession.bit_tag("b1") == 1
    assert catch_throw(AsmSession.bit_tag("b2")) == {:omit, "unknown arm b2"}
  end

  test "the state is one word, the expect table is dir | kind << 8 | count << 16, and the labels are global" do
    dir = tmp_dir()
    File.cp!(Path.join(@fixtures, "sessions.muro"), Path.join(dir, "sessions.muro"))
    src = File.read!(emit_asm!(dir, "sessions"))

    assert src =~ "@ session server: one state word"
    # server: recv Frame (3 ctors); then send Ctl (1), send Ctl, recv Body (1).
    table = Regex.run(~r/muro_sess_server_table:\n((?:  \.word \d+\n)+)/, src) |> Enum.at(1)
    words = Regex.scan(~r/\d+/, table) |> Enum.map(fn [w] -> String.to_integer(w) end)

    assert words == [
             0,
             @abi.recv ||| @abi.data <<< 8 ||| 3 <<< 16,
             @abi.send ||| @abi.data <<< 8 ||| 1 <<< 16,
             @abi.send ||| @abi.data <<< 8 ||| 1 <<< 16,
             @abi.recv ||| @abi.data <<< 8 ||| 1 <<< 16
           ]

    for s <- ~w(server menu flip), f <- ~w(init step expect) do
      assert src =~ ".global muro_sess_#{s}_#{f}\n"
    end

    refute src =~ ".global muro_sess_server_table"
  end

  test "session step text matches under both lowerings, and ping.s is unchanged" do
    books = [
      "examples/ping.muro",
      Path.join(@fixtures, "sessions.muro"),
      "examples/indexed.muro",
      "examples/value-protocols.muro"
    ]

    for src <- books do
      slots = rendered(src, :slots)
      alloc = rendered(src, :alloc)
      assert session_text(slots) == session_text(alloc), src
    end

    ping = rendered("examples/ping.muro", :alloc)
    assert ping == rendered("examples/ping.muro", :slots)
    assert ping == File.read!("test/fixtures/native-main/ping/ping.s")
  end

  defp rendered(path, mode) do
    stem = Path.basename(path, ".muro")
    {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, source} = Muro.Emit.Asm.render(book, stem, lowering: mode)
    source
  end

  # -- the WebSocket server on QEMU -------------------------------------------

  @request_ok "GET /chat HTTP/1.1\r\nHost: server.example.com\r\nUpgrade: websocket\r\n" <>
                "Connection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n" <>
                "Sec-WebSocket-Version: 13\r\n\r\n"

  @request_426 "GET /chat HTTP/1.1\r\nHost: h\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" <>
                 "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 8\r\n\r\n"

  test "a C host drives the WebSocket handshake and frames through the generated session on QEMU" do
    dir = tmp_dir()
    prepare_ws!(dir)
    source = File.read!(emit_asm!(dir, "ws_server"))
    assert_zero_heap(dir, "ws_server", source)
    assert source =~ "@ session ws-server: one state word"

    path = Path.join(dir, "ws_server.muro")
    {funs, reps} = image!(path)
    mod = Module.concat(__MODULE__, "WsFsm")
    {:ok, fsm} = Muro.emit_fsm(path, mod)
    Code.compile_string(fsm)

    frames =
      mask("\x81", "Hello", <<0x37, 0xFA, 0x21, 0x3D>>) <>
        mask("\x89", "hi", <<1, 2, 3, 4>>) <>
        mask("\x8a", "", <<9, 9, 9, 9>>) <>
        mask("\x82", <<0, 255, 16>>, <<0xA0, 0xB0, 0xC0, 0xD0>>) <>
        mask("\x88", <<3, 232, ?b, ?y, ?e>>, <<5, 6, 7, 8>>) <>
        mask("\x81", "late", <<1, 1, 1, 1>>)

    # An unmasked client frame fails the connection (1002).
    bad = "\x81\x02hi"

    expected =
      ws_reference(mod, funs, reps, @request_ok, frames) <>
        ws_reference(mod, funs, reps, @request_ok, bad) <>
        ws_reference(mod, funs, reps, @request_426, frames)

    out =
      run_c!(
        dir,
        "ws_server",
        ws_host([{@request_ok, frames}, {@request_ok, bad}, {@request_426, frames}])
      )

    assert out == expected, diff_hint(out, expected)

    accept =
      :crypto.hash(:sha, "dGhlIHNhbXBsZSBub25jZQ==" <> "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")

    assert Base.encode64(accept) == "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="
    assert out =~ hex("Sec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=")
    assert out =~ "unexpected"
  end

  # The transcript the host must print: runs by Muro.IR.Eval, session
  # steps by the fsm machine.
  defp ws_reference(m, funs, reps, request, frames) do
    key = "ws-server"
    f = fields(request)

    u =
      call!(funs, "upgradeCheck", [
        {:bytes, f.method},
        {:bytes, f.version},
        {:bytes, f.upgrade},
        {:bytes, f.connection},
        {:bytes, f.host},
        {:bytes, f.ws_version},
        {:word, :u64, f.n_version},
        {:bytes, f.key},
        {:word, :u64, f.n_key}
      ])

    {:word, :u64, status} = call!(funs, "upgradeStatus", [u])
    ut = tag(reps, u)
    st = m.muro_fsm_init(key, [])
    out = "upgrade #{h32(ut)} status #{h32(status)}\n"

    # A wrong direction and an out-of-range word are refused first.
    out = out <> "probe #{1} #{2}\n"
    {:ok, st} = m.muro_fsm_step(key, :recv, st, con_atom(u))
    exp = expect_word(m.muro_fsm_expected(key, st), reps)
    out = out <> "step 0 expect #{h32(exp)}\n"

    {resp, sent} =
      case con_name(u) do
        "upOk" ->
          acc =
            Base.encode64(
              :crypto.hash(:sha, String.trim(f.key) <> "258EAFA5-E914-47DA-95CA-C5AB0DC85B11")
            )

          {"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" <>
             "Sec-WebSocket-Accept: " <> acc <> "\r\n\r\n", :hello}

        _ ->
          {"HTTP/1.1 #{status} Refused\r\nSec-WebSocket-Version: 13\r\n\r\n", :refusal}
      end

    {:ok, st} = m.muro_fsm_step(key, :send, st, sent)
    exp = expect_word(m.muro_fsm_expected(key, st), reps)
    out = out <> "out #{hex(resp)}\nstep 0 expect #{h32(exp)}\n"
    ws_frames(funs, reps, m, key, st, frames, out)
  end

  defp ws_frames(_funs, _reps, _m, _key, _st, "", out), do: out <> "end\n"

  defp ws_frames(funs, reps, m, key, st, buf, out) do
    head =
      call!(funs, "parseHead", [
        {:bytes, buf},
        {:con, "Role", "roleServer", []},
        {:word, :u64, 1 <<< 20}
      ])

    {:con, "Head", "frame", fields} = head
    [kind, code, _fin, op, len, hlen, masked] = Enum.map(fields, fn {:word, :u64, v} -> v end)
    ev = call!(funs, "frameEvent", [head])
    out = out <> "head #{h32(kind)} #{h32(op)} #{h32(len)} #{h32(hlen)}\n"

    case m.muro_fsm_step(key, :recv, st, con_atom(ev)) do
      {:error, _} ->
        out <> "event #{h32(tag(reps, ev))} step 1 unexpected\nend\n"

      {:ok, st} ->
        exp = expect_word(m.muro_fsm_expected(key, st), reps)
        out = out <> "event #{h32(tag(reps, ev))} step 0 expect #{h32(exp)}\n"

        payload =
          if kind == 0 do
            raw = binary_part(buf, hlen, len)

            if masked == 1,
              do: unmask(raw, binary_part(buf, hlen - 4, 4)),
              else: raw
          else
            ""
          end

        {reply, value} =
          case con_name(ev) do
            "evData" -> {frame(0x80 ||| op, payload), :echo}
            "evPing" -> {frame(0x8A, payload), :pong}
            "evClose" -> {frame(0x88, payload), :shut}
            "evFail" -> {frame(0x88, <<code::16>>), :shut}
            "evPong" -> {nil, nil}
          end

        if reply do
          {:ok, st} = m.muro_fsm_step(key, :send, st, value)
          exp = expect_word(m.muro_fsm_expected(key, st), reps)
          out = out <> "out #{hex(reply)}\nstep 0 expect #{h32(exp)}\n"

          rest =
            if kind == 0, do: binary_part(buf, hlen + len, byte_size(buf) - hlen - len), else: ""

          ws_frames(funs, reps, m, key, st, rest, out)
        else
          rest = binary_part(buf, hlen + len, byte_size(buf) - hlen - len)
          ws_frames(funs, reps, m, key, st, rest, out)
        end
    end
  end

  defp frame(b0, payload) when byte_size(payload) < 126, do: <<b0, byte_size(payload)>> <> payload

  defp mask(b0, payload, key),
    do: b0 <> <<0x80 ||| byte_size(payload)>> <> key <> unmask(payload, key)

  defp unmask(data, key) do
    k = :binary.bin_to_list(key)

    data
    |> :binary.bin_to_list()
    |> Enum.with_index()
    |> Enum.map(fn {b, i} -> bxor(b, Enum.at(k, rem(i, 4))) end)
    |> :binary.list_to_bin()
  end

  # The host's framing of the request: the request line, then each field
  # by name, ASCII case-insensitive. A missing field is empty.
  defp fields(request) do
    [line | rest] = String.split(request, "\r\n")
    [method, _target, version] = String.split(line, " ")

    pairs =
      for l <- rest, l != "", [n, v] = String.split(l, ":", parts: 2), do: {String.downcase(n), v}

    get = fn n -> pairs |> Enum.filter(&(elem(&1, 0) == n)) |> Enum.map(&elem(&1, 1)) end
    one = fn n -> List.first(get.(n)) || "" end

    %{
      method: method,
      version: version,
      upgrade: one.("upgrade"),
      connection: one.("connection"),
      host: one.("host"),
      ws_version: one.("sec-websocket-version"),
      n_version: length(get.("sec-websocket-version")),
      key: one.("sec-websocket-key"),
      n_key: length(get.("sec-websocket-key"))
    }
  end

  defp ws_host(scenarios) do
    data =
      scenarios
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {{req, frames}, i} ->
        "static const uint8_t REQ#{i}[] = {#{c_bytes(req)}};\n" <>
          "static const uint8_t FR#{i}[] = {#{c_bytes(frames)}};"
      end)

    calls =
      scenarios
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {{req, frames}, i} ->
        "  connection(REQ#{i}, #{byte_size(req)}, FR#{i}, #{byte_size(frames)});"
      end)

    File.read!(Path.join(@fixtures, "ws_host.c")) <>
      "\n" <> data <> "\n\nint main(void) {\n" <> calls <> "\n  return 0;\n}\n"
  end

  # -- trace generation and the reference ---------------------------------

  defp gen_trace(mod, name, reps, max) do
    len = :rand.uniform(max)
    st = mod.muro_fsm_init(name, [])

    {events, _} =
      Enum.map_reduce(1..len, st, fn _, st ->
        ev =
          case mod.muro_fsm_expected(name, st) do
            :done ->
              random_event()

            exp ->
              if :rand.uniform(4) == 1, do: random_event(), else: valid_event(exp, reps)
          end

        {_status, st} = ref_step(mod, name, reps, st, ev)
        {ev, st}
      end)

    events
  end

  defp random_event do
    {Enum.random([1, 2, 3]), Enum.random([1, 2, 3, 4, 5, 8]), Enum.random([0, 1, 2, 3, 7, 200])}
  end

  defp valid_event(exp, reps) do
    w = expect_word(exp, reps)
    dir = w &&& 255
    kind = w >>> 8 &&& 255
    count = w >>> 16

    word =
      cond do
        kind == @abi.nat -> :rand.uniform(5000) - 1
        kind == @abi.unit -> 0
        true -> :rand.uniform(count) - 1
      end

    {dir, kind, word}
  end

  defp ref_line(mod, reps, {{name, events}, i}) do
    st = mod.muro_fsm_init(name, [])
    first = h32(expect_word(mod.muro_fsm_expected(name, st), reps))

    {parts, _} =
      Enum.map_reduce(events, st, fn ev, st ->
        {status, st2} = ref_step(mod, name, reps, st, ev)
        {" #{status}:" <> h32(expect_word(mod.muro_fsm_expected(name, st2), reps)), st2}
      end)

    "T#{h32(i)} #{first}#{Enum.join(parts)}\n"
  end

  # The documented status of one event, with the fsm machine deciding
  # every event the word rules leave to the protocol.
  defp ref_step(mod, name, reps, st, {dir, kind, word}) do
    exp = mod.muro_fsm_expected(name, st)
    w = expect_word(exp, reps)

    cond do
      kind not in [1, 2, 3, 4, 8] or (kind in [2, 4] and word > 1) ->
        {2, st}

      exp == :done ->
        {1, st}

      dir != (w &&& 255) or kind != (w >>> 8 &&& 255) ->
        if dir in [1, 2],
          do: refute(match?({:ok, _}, fsm_step(mod, name, st, dir, kind, word, exp)))

        {1, st}

      kind == @abi.data and word >= w >>> 16 ->
        {2, st}

      true ->
        case fsm_step(mod, name, st, dir, kind, word, exp) do
          {:ok, st2} -> {0, st2}
          {:error, _} -> {1, st}
        end
    end
  end

  defp fsm_step(mod, name, st, dir, kind, word, exp) do
    value =
      cond do
        kind == @abi.nat -> word
        kind == @abi.bit -> if word == 0, do: :b0, else: :b1
        kind == @abi.unit -> :tt
        kind == @abi.pick -> {:pick, if(word == 0, do: :b0, else: :b1)}
        true -> data_value(exp, word)
      end

    mod.muro_fsm_step(name, if(dir == 1, do: :send, else: :recv), st, value)
  end

  defp data_value({_dir, {:data, d, []}}, word) do
    {:enum, ctors} = Map.fetch!(Process.get(:reps), d)

    case Enum.at(ctors, word) do
      nil -> :not_a_constructor
      ctor -> String.to_atom(ctor)
    end
  end

  defp data_value(_exp, _word), do: :not_a_constructor

  defp expect_word(:done, _reps), do: 0

  defp expect_word({:send_pick, _}, _reps), do: @abi.send ||| @abi.pick <<< 8 ||| 2 <<< 16
  defp expect_word({:recv_pick, _}, _reps), do: @abi.recv ||| @abi.pick <<< 8 ||| 2 <<< 16

  defp expect_word({dir, desc}, reps) do
    d = if dir == :send, do: @abi.send, else: @abi.recv

    case desc do
      :nat ->
        d ||| @abi.nat <<< 8

      :bit ->
        d ||| @abi.bit <<< 8 ||| 2 <<< 16

      :unit ->
        d ||| @abi.unit <<< 8

      {:data, name, []} ->
        d ||| @abi.data <<< 8 ||| length(elem(Map.fetch!(reps, name), 1)) <<< 16
    end
  end

  defp trace_host(sessions, traces) do
    index = sessions |> Enum.with_index() |> Map.new(fn {{name, _}, i} -> {name, i} end)

    externs =
      Enum.map_join(sessions, "\n", fn {_name, b} ->
        "uint32_t #{b}_init(uint32_t *st);\n" <>
          "uint32_t #{b}_step(uint32_t *st, uint32_t dir, uint32_t kind, uint32_t word);\n" <>
          "uint32_t #{b}_expect(const uint32_t *st);"
      end)

    table =
      Enum.map_join(sessions, ",\n", fn {_, b} -> "  {#{b}_init, #{b}_step, #{b}_expect}" end)

    {evs, trs, _} =
      Enum.reduce(traces, {[], [], 0}, fn {name, events}, {evs, trs, at} ->
        flat = Enum.flat_map(events, fn {d, k, w} -> [d, k, w] end)
        {evs ++ flat, trs ++ [Map.fetch!(index, name), at, length(events)], at + length(events)}
      end)

    """
    #include <stdint.h>
    void sh_puts(const char *s);
    #{externs}
    typedef uint32_t (*init_fn)(uint32_t *);
    typedef uint32_t (*step_fn)(uint32_t *, uint32_t, uint32_t, uint32_t);
    typedef uint32_t (*expect_fn)(const uint32_t *);
    struct sess { init_fn init; step_fn step; expect_fn expect; };
    static const struct sess S[] = {
    #{table}
    };
    static const uint32_t EV[] = {#{Enum.join(evs ++ [0], ", ")}};
    static const uint32_t TR[] = {#{Enum.join(trs, ", ")}};
    static char line[1024];

    static char *put_hex(char *o, uint32_t v) {
      for (int s = 28; s >= 0; s -= 4) {
        uint32_t d = (v >> s) & 15u;
        *o++ = (char)(d < 10 ? '0' + d : 'a' + d - 10);
      }
      return o;
    }

    int main(void) {
      for (uint32_t t = 0; t < #{length(traces)}u; t++) {
        const struct sess *s = &S[TR[3 * t]];
        const uint32_t *e = &EV[3 * TR[3 * t + 1]];
        uint32_t st[2];
        st[1] = 0xa5a5a5a5u;
        char *o = line;
        *o++ = 'T';
        o = put_hex(o, t);
        *o++ = ' ';
        s->init(st);
        o = put_hex(o, s->expect(st));
        for (uint32_t i = 0; i < TR[3 * t + 2]; i++) {
          uint32_t before = st[0];
          uint32_t r = s->step(st, e[3 * i], e[3 * i + 1], e[3 * i + 2]);
          *o++ = ' ';
          *o++ = (char)('0' + r);
          if (r != 0 && st[0] != before) *o++ = 'X';
          *o++ = ':';
          o = put_hex(o, s->expect(st));
        }
        if (st[1] != 0xa5a5a5a5u) *o++ = '!';
        *o++ = '\\n';
        *o = 0;
        sh_puts(line);
      }
      return 0;
    }
    """
  end

  # -- helpers ----------------------------------------------------------------

  defp emitted(source) do
    Regex.scan(
      ~r/@ session (.+): one state word\n\.text\n\.align 1\n\.global (\S+)_init\n/,
      source
    )
    |> Enum.map(fn [_, name, base] -> {name, base} end)
  end

  defp reps!(path) do
    {:ok, book} = Muro.Load.file(path, [])
    reps = book |> Muro.Prelude.for_emit() |> Muro.IR.Rep.of_book()
    Process.put(:reps, reps)
    reps
  end

  defp image!(path) do
    {:ok, book} = Muro.Load.file(path, [])
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, funs} = Muro.IR.elaborate(book)
    reps = Muro.IR.Rep.of_book(book)
    Process.put(:reps, reps)
    {funs, reps}
  end

  defp call!(funs, name, args) do
    {:ok, v} = Muro.IR.Eval.call(funs, name, args)
    v
  end

  defp tag(reps, {:con, d, c, []}) do
    {:enum, cs} = Map.fetch!(reps, d)
    Enum.find_index(cs, &(&1 == c))
  end

  defp con_name({:con, _d, c, []}), do: c
  defp con_atom(v), do: String.to_atom(con_name(v))

  defp h32(n),
    do:
      n
      |> band(0xFFFFFFFF)
      |> Integer.to_string(16)
      |> String.downcase()
      |> String.pad_leading(8, "0")

  defp hex(bin), do: Base.encode16(bin, case: :lower)
  defp c_bytes(""), do: "0"
  defp c_bytes(b), do: b |> :binary.bin_to_list() |> Enum.join(", ")

  defp diff_hint(out, expected) do
    o = String.split(out, "\n")
    e = String.split(expected, "\n")
    i = Enum.find_index(Enum.zip(o, e), fn {a, b} -> a != b end) || min(length(o), length(e))
    "first difference at line #{i}:\n got:      #{Enum.at(o, i)}\n expected: #{Enum.at(e, i)}"
  end

  defp prepare_ws!(dir) do
    File.write!(
      Path.join(dir, "ws_frame.muro"),
      drop_defs(File.read!(Path.join(@ws, "frame.muro")), ~w(headKindAt headLen headSize codeOk))
    )

    File.write!(
      Path.join(dir, "ws_upgrade.muro"),
      drop_defs(File.read!(Path.join(@ws, "upgrade.muro")), ~w(upgradeOf))
    )

    File.cp!(Path.join(@fixtures, "ws_server.muro.in"), Path.join(dir, "ws_server.muro"))
  end

  # Drop each top-level def named in `names`, and each def whose text
  # calls one of them.
  defp drop_defs(text, names) do
    word = ~r/(?<![A-Za-z0-9_'-])(#{Enum.join(names, "|")})(?![A-Za-z0-9_'-])/

    text
    |> String.split("\n")
    |> Enum.chunk_while(
      [],
      fn line, acc ->
        if String.starts_with?(line, "def ") and acc != [],
          do: {:cont, Enum.reverse(acc), [line]},
          else: {:cont, [line | acc]}
      end,
      fn acc -> {:cont, Enum.reverse(acc), []} end
    )
    |> Enum.reject(fn [first | rest] ->
      body = [first | Enum.take_while(rest, &(String.starts_with?(&1, " ") or &1 == ""))]
      String.starts_with?(first, "def ") and Regex.match?(word, Enum.join(body, "\n"))
    end)
    |> List.flatten()
    |> Enum.join("\n")
  end

  defp session_text(source) do
    [_runs, sess] = String.split(source, ~r/\n@ session /, parts: 2)
    sess
  end

  # No arena, no Nat runtime, no semihosting, and nothing undefined.
  # `source` is the text that must be zero-heap: the whole file, or the
  # session part of a Nat-image file.
  defp assert_zero_heap(dir, stem, source) do
    for word <- ~w(arena muro_suc muro_zero_obj muro_reset bkpt svc) do
      refute source =~ word, "#{stem}.s mentions #{word}"
    end

    assemble!(dir, "#{stem}.s")

    {out, 0} =
      System.cmd(tool!("arm-none-eabi-nm"), ["-u", "#{stem}.o"], cd: dir, stderr_to_stdout: true)

    assert out == "", "undefined symbols in #{stem}.o:\n#{out}"
  end

  defp emit_asm!(dir, name) do
    path = Path.join(dir, "#{name}.muro")
    out = capture_io(fn -> Mix.Tasks.Muro.Emit.run([path, "--backend", "asm"]) end)
    s = Path.join(dir, "#{name}.s")
    assert out =~ s
    s
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_asm_sess_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end

  defp run_c!(dir, stem, host) do
    File.write!(Path.join(dir, "link.ld"), @linker)
    File.write!(Path.join(dir, "harness.s"), harness())
    File.write!(Path.join(dir, "host.c"), host)
    assemble!(dir, "harness.s")
    assemble!(dir, "#{stem}.s")
    cc!(dir, "host.c")

    {out, status} =
      System.cmd(
        tool!("arm-none-eabi-ld"),
        ["-T", "link.ld", "--nmagic", "-o", "prog.elf", "harness.o", "host.o", "#{stem}.o"],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    {out, status} = qemu!(dir)
    assert status == 0, out
    out
  end

  # A freestanding C compiler for Cortex-M0: the GNU cross compiler, or
  # clang's thumbv6m target.
  defp cc!(dir, src) do
    flags =
      ~w(-mcpu=cortex-m0 -mthumb -O1 -std=c11 -ffreestanding -fno-builtin -nostdlib -Wall -Wextra -Werror -c) ++
        [src, "-o", "host.o"]

    {cc, args} =
      cond do
        gcc = find("arm-none-eabi-gcc") -> {gcc, ["-fno-tree-loop-distribute-patterns" | flags]}
        clang = find("clang") -> {clang, ["--target=thumbv6m-none-eabi" | flags]}
        true -> flunk("no C compiler for Cortex-M0 (arm-none-eabi-gcc or clang)")
      end

    {out, status} = System.cmd(cc, args, cd: dir, stderr_to_stdout: true)
    assert status == 0, out
  end

  defp assemble!(dir, src) do
    obj = Path.basename(src, ".s") <> ".o"

    {out, status} =
      System.cmd(tool!("arm-none-eabi-as"), ["-mcpu=cortex-m0", "-mthumb", "-o", obj, src],
        cd: dir,
        stderr_to_stdout: true
      )

    assert status == 0, out
    assert out == "", out
  end

  defp qemu!(dir) do
    port =
      Port.open({:spawn_executable, tool!("qemu-system-arm")}, [
        :binary,
        :exit_status,
        :stderr_to_stdout,
        {:cd, dir},
        {:args,
         ~w(-M microbit -nographic -monitor none -semihosting-config enable=on,target=native -kernel prog.elf)}
      ])

    collect(port, "")
  end

  defp collect(port, acc) do
    receive do
      {^port, {:data, data}} ->
        collect(port, acc <> data)

      {^port, {:exit_status, status}} ->
        {acc, status}
    after
      30_000 ->
        case Port.info(port, :os_pid) do
          {:os_pid, pid} -> System.cmd("kill", ["-9", Integer.to_string(pid)])
          _ -> :ok
        end

        Port.close(port)
        flunk("qemu hung\n#{acc}")
    end
  end

  defp find(name) do
    System.find_executable(name) ||
      Enum.find_value(["/opt/homebrew/bin", "/usr/local/bin"], fn dir ->
        candidate = Path.join(dir, name)
        if File.regular?(candidate), do: candidate
      end)
  end

  defp tool!(name) do
    path = find(name)
    assert is_binary(path), "#{name} not found"
    path
  end

  # Vectors, reset, semihosting print and exit. The generated file has
  # none of these.
  defp harness do
    """
    .syntax unified
    .arch armv6-m
    .cpu cortex-m0
    .thumb

    .section .vectors, "a"
    .align 2
    .word _stack_top
    .word Reset_Handler

    .text
    .align 2
    .global Reset_Handler
    .type Reset_Handler, %function
    .thumb_func
    Reset_Handler:
      ldr r0, =_stack_top
      mov sp, r0
      ldr r0, =__bss_start
      ldr r1, =__bss_end
      movs r2, #0
    .Lzero:
      cmp r0, r1
      bhs .Lzero_done
      str r2, [r0]
      adds r0, #4
      b .Lzero
    .Lzero_done:
      bl main
      movs r0, #0x18
      ldr r1, =0x20026
      bkpt #0xAB
      b .
      .ltorg

    .align 2
    .global sh_puts
    .type sh_puts, %function
    .thumb_func
    sh_puts:
      movs r1, r0
      movs r0, #4
      bkpt #0xAB
      bx lr
    """
  end
end
