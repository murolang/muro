defmodule Muro.EmitGoPureLiveTest do
  use ExUnit.Case, async: false

  @moduletag timeout: 300_000

  # Resolved when this file is compiled. Skipped when `go` is not on
  # PATH, including in CI. Adding Go to a runner is a workflow change.
  @go System.find_executable("go")

  @go_line (case @go do
              exe when is_binary(exe) ->
                try do
                  task =
                    Task.async(fn -> System.cmd(exe, ["version"], stderr_to_stdout: true) end)

                  case Task.yield(task, 5_000) || Task.shutdown(task, :brutal_kill) do
                    {:ok, {out, 0}} ->
                      if String.contains?(out, "go version"), do: out, else: ""

                    _ ->
                      ""
                  end
                rescue
                  _ -> ""
                end

              _ ->
                ""
            end)

  @have_go @go_line != ""
  @go_skip if(@have_go, do: false, else: "go is not available")
  @have_race System.find_executable("gcc") != nil or System.find_executable("cc") != nil

  @go_mod (case Regex.run(~r/go(\d+\.\d+)/, @go_line) do
             [_, ver] -> "go #{ver}"
             _ -> "go 1.22"
           end)

  @cache Path.join(Muro.TestTmp.shared_dir(), "muro-go-live-cache")
  @gopath Path.join(Muro.TestTmp.shared_dir(), "muro-go-live-gopath")

  @moduletag skip: @go_skip

  test "half, tree, either, pair, and an internal run agree with the evaluator" do
    agree(
      "examples/half_ok.muro",
      [
        {"Half(big.NewInt(0))", "half", [{:nat, 0}]},
        {"Half(big.NewInt(1))", "half", [{:nat, 1}]},
        {"Half(big.NewInt(4))", "half", [{:nat, 4}]},
        {"Plus(big.NewInt(2), big.NewInt(3))", "plus", [{:nat, 2}, {:nat, 3}]}
      ],
      """
      if _, err := Half(nil); err == nil || !errors.Is(err, ErrRun) {
      \tt.Fatalf("nil nat: %v", err)
      }
      if _, err := Half(big.NewInt(-1)); err == nil || !errors.Is(err, ErrRun) {
      \tt.Fatalf("negative: %v", err)
      }
      """
    )

    leaf = {:con, "Tree", "leaf", []}
    node = {:con, "Tree", "node", [leaf, {:con, "Tree", "node", [leaf, leaf]}]}

    agree(
      "examples/tree.muro",
      [
        {"Size(Node(Leaf(), Node(Leaf(), Leaf())))", "size", [node]},
        {"func() (MuroNat, error) { t2, err := T2(); if err != nil { return nil, err }; return Size(t2) }()",
         "size", [node]}
      ],
      """
      if _, err := Size(nil); err == nil || !errors.Is(err, ErrRun) {
      \tt.Fatalf("nil tree: %v", err)
      }
      """
    )

    agree("examples/either_run.muro", [
      {"FromLeft(Left[MuroNat, MuroUnit](big.NewInt(3)))", "fromLeft",
       [{:con, "Either", "left", [{:nat, 3}]}]},
      {"FromLeft(Right[MuroNat, MuroUnit](MuroUnit{}))", "fromLeft",
       [{:con, "Either", "right", [:tt]}]}
    ])

    agree("examples/pair.muro", [
      {"AddPair(MuroPair[MuroNat, MuroNat]{Fst: big.NewInt(1), Snd: big.NewInt(2)})", "addPair",
       [{:pair, {:nat, 1}, {:nat, 2}}]},
      {"Swap(MuroPair[MuroNat, MuroNat]{Fst: big.NewInt(1), Snd: big.NewInt(2)})", "swap",
       [{:pair, {:nat, 1}, {:nat, 2}}]},
      {"Three()", "three", []}
    ])

    agree("examples/internal_ok.muro", [
      {"Inc(big.NewInt(4))", "inc", [{:nat, 4}]}
    ])
  end

  test "words, bytes, strings, and slice folds agree with the evaluator" do
    agree("examples/word_match.muro", [
      {"Pick(true)", "pick", [true]},
      {"Pick(false)", "pick", [false]},
      {"Unwrap(MuroOpt[uint64]{Ok: true, Val: 9})", "unwrap", [{:some, {:word, :u64, 9}}]},
      {"Unwrap(MuroOpt[uint64]{})", "unwrap", [:none]},
      {"EqByte(1, 1)", "eqByte", [{:word, :u8, 1}, {:word, :u8, 1}]},
      {"EqByte(1, 2)", "eqByte", [{:word, :u8, 1}, {:word, :u8, 2}]},
      {"HeadByte(nil)", "headByte", [{:bytes, ""}]},
      {"HeadByte([]byte{'a', 'b'})", "headByte", [{:bytes, "ab"}]},
      {"EqBytes([]byte{'a'}, []byte{'a'})", "eqBytes", [{:bytes, "a"}, {:bytes, "a"}]},
      {"EqView([]byte{'a'})", "eqView", [{:bytes, "a"}]},
      {"EqView([]byte{'b'})", "eqView", [{:bytes, "b"}]},
      {"DropCR([]byte{'a', 'b'}, Empty())", "dropCR",
       [{:bytes, "ab"}, {:con, "Flag", "empty", []}]},
      {"DropCR([]byte{'a', 'b'}, Kept())", "dropCR",
       [{:bytes, "ab"}, {:con, "Flag", "kept", []}]},
      {"OneField(Rec_2(big.NewInt(3), big.NewInt(4)))", "oneField",
       [{:con, "Rec", "rec", [{:nat, 3}, {:nat, 4}]}]},
      {"Ignore(big.NewInt(4))", "ignore", [{:nat, 4}]},
      {"SeeOk(Ok())", "seeOk", [{:con, "Status", "ok", []}]}
    ])

    agree("examples/word_kind.muro", [
      {"NestedOne()", "nestedOne", []},
      {"Mask()", "mask", []},
      {"Masked(255)", "masked", [{:word, :u64, 255}]},
      {"Nested([]byte{'a', 'b'}, []byte{})", "nested", [{:bytes, "ab"}, {:bytes, ""}]}
    ])

    agree("examples/bytes.muro", [
      {"Hello()", "hello", []},
      {"Ff()", "ff", []},
      {"Nul()", "nul", []},
      {"Parts()", "parts", []},
      {"FromStr()", "from_str", []},
      {"NHello()", "n_hello", []},
      {"NAccent()", "n_accent", []},
      {"Yes()", "yes", []},
      {"No()", "no", []},
      {"Mid()", "mid", []},
      {"Past()", "past", []},
      {"Over()", "over", []},
      {"At0()", "at0", []},
      {"At1()", "at1", []},
      {"Miss()", "miss", []},
      {"Method()", "method", []},
      {"Whole()", "whole", []},
      {"Path()", "path", []},
      {"NoPath()", "no_path", []},
      {"Sum2()", "sum2", []}
    ])

    agree("examples/string.muro", [
      {"Hello()", "hello", []},
      {"Wave()", "wave", []},
      {"Accent()", "accent", []},
      {"Empty()", "empty", []},
      {"EmptyN()", "empty_n", []},
      {"Parts()", "parts", []},
      {"Nl()", "nl", []},
      {"Quoted()", "quoted", []},
      {"Slash()", "slash", []},
      {"Nul()", "nul", []},
      {"N()", "n", []},
      {"Two()", "two", []},
      {"WaveN()", "wave_n", []},
      {"NulN()", "nul_n", []},
      {"Yes()", "yes", []},
      {"No()", "no", []},
      {"Id(\"ab\")", "id", [{:str, "ab"}]},
      {"Twice(\"ab\")", "twice", [{:str, "ab"}]},
      {"Tag()", "tag", []}
    ])

    agree("examples/bytes-uncons.muro", [
      {"One()", "one", []}
    ])

    scan = fn bin, go, muro ->
      bytes = go_bytes(bin)

      {"func() (#{go}, error) { st, err := Scan(#{bytes}); if err != nil { return #{zero_go(go)}, err }; return #{muro}(st) }()",
       muro_name(muro), [eval_scan(bin)]}
    end

    agree("examples/unboxed.muro", [
      scan.("abcd", "uint64", "NOf"),
      scan.("abcd", "uint64", "MarksOf"),
      scan.("abcd", "[]byte", "ViewOf"),
      scan.("ab\ncd", "uint64", "NOf"),
      scan.("ab\ncd", "uint64", "MarksOf"),
      scan.("ab\ncd", "[]byte", "ViewOf"),
      {"Bump(3)", "bump", [{:word, :u64, 3}]}
    ])
  end

  test "FNV, a large nat, and checked I64 agree with the evaluator" do
    agree("examples/fnv.muro", [
      {"Bit(big.NewInt(0))", "bit", [{:nat, 0}]},
      {"Bit(big.NewInt(31))", "bit", [{:nat, 31}]},
      {"Bit(big.NewInt(32))", "bit", [{:nat, 32}]},
      {"HashEmpty()", "hashEmpty", []},
      {"HashA()", "hashA", []}
    ])

    agree("examples/fnv_slice.muro", [
      {"HashEmpty()", "hashEmpty", []},
      {"HashA()", "hashA", []},
      {"Hash([]byte{'a', 'b'})", "hash", [{:bytes, "ab"}]}
    ])

    agree_text("wide.muro", wide_book(), [
      {"Big()", "big", []},
      {"Add(3, 4)", "add", [{:word, :i64, 3}, {:word, :i64, 4}]},
      {"Sub(0, 1)", "sub", [{:word, :i64, 0}, {:word, :i64, 1}]},
      {"Quot(6, 2)", "quot", [{:word, :i64, 6}, {:word, :i64, 2}]},
      {"Quot(1, 0)", "quot", [{:word, :i64, 1}, {:word, :i64, 0}]},
      {"Quot(mustI64(t, Minw), mustI64(t, Neg1))", "quot",
       [eval_call_text("minw"), eval_call_text("neg1")]},
      {"Sh(1, big.NewInt(3))", "sh", [{:word, :u32, 1}, {:nat, 3}]},
      {"Sh(1, big.NewInt(32))", "sh", [{:word, :u32, 1}, {:nat, 32}]},
      {"Shr(8, big.NewInt(1))", "shr", [{:word, :i64, 8}, {:nat, 1}]},
      {"Shr(mustI64(t, Neg1), big.NewInt(80))", "shr", [eval_call_text("neg1"), {:nat, 80}]},
      {"Sat()", "sat", []},
      {"Fit(200, 100)", "fit", [{:word, :u8, 200}, {:word, :u8, 100}]},
      {"Fit(2, 3)", "fit", [{:word, :u8, 2}, {:word, :u8, 3}]}
    ])
  end

  test "streams agree with the evaluator" do
    Enum.each(
      ~w(examples/zeros.muro examples/nats.muro examples/always.muro examples/bisim.muro examples/dominance.muro),
      fn path ->
        {src, funs, outline} = open_outline!(path)
        go_check(src, stream_test(funs, outline, ""))
      end
    )

    text = """
    nu Stream (A : Type) : Type where
      uncons : Stream A → A × Stream A

    def natsFrom : run Π (n : Nat) → Stream Nat :=
      λ (n : Nat) →
        unfold n (λ (+ k : Nat) → (k, suc k))

    def bump : run Π (n : Nat) → Stream Nat :=
      λ (n : Nat) → unfold 0 (λ (+ k : Nat) → (plus n k, suc k))

    def third : run Π (n : Nat) → Nat :=
      λ (n : Nat) → head (tail (tail (natsFrom n)))
    """

    {src, funs, outline} = open_outline_text!("caps.muro", text)

    extra = """
    got, err := Third(mustNat(t, "3"))
    if err != nil {
    \tt.Fatal(err)
    }
    if got == nil || got.Cmp(mustNat(t, "5")) != 0 {
    \tt.Fatalf("third %s", got)
    }
    """

    go_check(src, stream_test(funs, outline, extra))
  end

  @tag timeout: 300_000
  test "websocket frames, utf-8, and request bytes agree with the evaluator" do
    utf8 = [
      slice_row("Utf8Check", "utf8Check", ""),
      slice_row("Utf8Check", "utf8Check", "Hello-\x7f"),
      slice_row("Utf8Check", "utf8Check", <<0xCE, 0xBA, 0xE1, 0xBD, 0xB9>>),
      slice_row("Utf8Check", "utf8Check", <<0xF0, 0x9F, 0x98, 0x80>>),
      slice_row("Utf8Check", "utf8Check", <<0xC0, 0xAF>>),
      slice_row("Utf8Check", "utf8Check", <<0xED, 0xA0, 0x80>>),
      slice_row("Utf8Check", "utf8Check", <<0xFF>>),
      slice_row("Utf8Check", "utf8Check", "a" <> <<0x80>> <> "b"),
      slice_row("Utf8Check", "utf8Check", <<0xC3>>),
      slice_row("Utf8Check", "utf8Check", <<0xF4, 0x90, 0x80, 0x80>>),
      {"Utf8Split(#{go_bytes(<<0xE2>>)}, #{go_bytes(<<0x82, 0xAC>>)})", "utf8Split",
       [{:bytes, <<0xE2>>}, {:bytes, <<0x82, 0xAC>>}]},
      {"Utf8Split(#{go_bytes(<<0xED>>)}, #{go_bytes(<<0xA0, 0x80>>)})", "utf8Split",
       [{:bytes, <<0xED>>}, {:bytes, <<0xA0, 0x80>>}]}
    ]

    agree("test/fixtures/muro-http/ws/utf8.muro", utf8)

    hello = <<0x81, 0x05, 0x48, 0x65, 0x6C, 0x6C, 0x6F>>
    masked = <<0x81, 0x85, 0x37, 0xFA, 0x21, 0x3D, 0x7F, 0x9F, 0x4D, 0x51, 0x58>>
    len64 = <<0x82, 0x7F, 0, 0, 0, 0, 0, 1, 0, 0>>
    ping125 = <<0x89, 0xFD, 0, 0, 0, 0>>
    ping126 = <<0x89, 0xFE, 0, 0x7E, 0, 0, 0, 0>>
    too_big = <<0x82, 0xFF, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0>>
    close_frag = <<0x08, 0x80, 0, 0, 0, 0>>

    frame =
      [
        {"headKind", hello, "roleClient"},
        {"headOp", hello, "roleClient"},
        {"headLen", hello, "roleClient"},
        {"headSize", hello, "roleClient"},
        {"headKind", masked, "roleServer"},
        {"headKind", hello, "roleServer"},
        {"headOp", <<0x89, 0x05, "Hello">>, "roleClient"},
        {"headKind", ping125, "roleServer"},
        {"headKind", ping126, "roleServer"},
        {"headKind", close_frag, "roleServer"},
        {"headLen", <<0x82, 0x7E, 0x01, 0x00>>, "roleClient"},
        {"headLen", len64, "roleClient"},
        {"headSize", len64, "roleClient"},
        {"headKind", too_big, "roleServer"}
      ]
      |> Enum.map(fn {name, bin, role} ->
        go = Muro.Emit.Go.camel(name)
        role_go = Muro.Emit.Go.camel(role) <> "()"

        {"#{go}(#{go_bytes(bin)}, #{role_go})", name, [{:bytes, bin}, {:con, "Role", role, []}]}
      end)

    agree("test/fixtures/muro-http/ws/frame.muro", frame)

    # The same buffers as test/muro_ir_http_diff_test.exs.
    requests = [
      "",
      "GET / HT",
      "GET / HTTP/1.1\r\nHost: h\r\n",
      "GET /index.html HTTP/1.1\r\nHost: example.com\r\nUser-Agent: t\r\n\r\n",
      "GET / HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n",
      "GET / HTTP/1.0\r\n\r\n",
      "HEAD / HTTP/1.1\r\nHost: h\r\n\r\n",
      "TRACE / HTTP/1.1\r\nHost: h\r\n\r\n",
      "POST /x HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\n\r\nhello",
      "POST /x HTTP/1.1\r\nHost: h\r\nContent-Length: 50\r\n\r\nshort",
      "POST /x HTTP/1.1\r\nHost: h\r\nContent-Length: 4\r\nExpect: 100-continue\r\n\r\n",
      "POST /c HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n",
      "POST /c HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\n",
      "GET / HTTP/1.1\r\nHost: h\r\n\r\nGET /2 HTTP/1.1\r\nHost: h\r\n\r\n",
      "BREW / HTTP/1.1\r\n\r\n",
      "\r\n\r\n",
      "GET / HTTP/1.1\nHost: h\n\n"
    ]

    http =
      for bin <- requests,
          name <- ~w(statusOf methodCode contentLength headersOk) do
        go = Muro.Emit.Go.camel(name)
        {"#{go}(#{go_bytes(bin)})", name, [{:bytes, bin}]}
      end

    # request.muro already emitted on main. Two subtractions sit deep
    # enough that gofmt would drop the spaces around `-`. The image stays
    # as it was; the copy gofmt writes is what this comparison runs.
    agree("test/http_step/request.muro", http, "", format: :apply)
  end

  test "a session and a run compile as one package" do
    agree_text(
      "both.muro",
      """
      session ping := recv Nat end

      def half : run Π (n : Nat) → Nat :=
        λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => 0
            | suc n1 =>
              match n1 motive (λ _ → Nat)
                | 0 => 0
                | suc p => suc(half p)
      """,
      [
        {"Half(big.NewInt(4))", "half", [{:nat, 4}]}
      ],
      """
      _ = NewPing()
      """
    )
  end

  test "a nil or negative nat nested in data, a pair, an opt, or a list is RunError" do
    agree_text(
      "nested.muro",
      nested_book(),
      [
        {"Bump(Hold(big.NewInt(3)))", "bump", [{:con, "Wrap", "hold", [{:nat, 3}]}]},
        {"SumPair(MuroPair[MuroNat, MuroNat]{Fst: big.NewInt(2), Snd: big.NewInt(9)})", "sumPair",
         [{:pair, {:nat, 2}, {:nat, 9}}]},
        {"FromSome(MuroOpt[MuroNat]{Ok: true, Val: big.NewInt(4)})", "fromSome",
         [{:some, {:nat, 4}}]},
        {"FromSome(MuroOpt[MuroNat]{})", "fromSome", [:none]},
        {"Second(End())", "second", [{:con, "Chain", "end", []}]},
        {"Second(Link(big.NewInt(1), End()))", "second",
         [{:con, "Chain", "link", [{:nat, 1}, {:con, "Chain", "end", []}]}]},
        {"Second(Link(big.NewInt(1), Link(big.NewInt(4), End())))", "second",
         [
           {:con, "Chain", "link",
            [{:nat, 1}, {:con, "Chain", "link", [{:nat, 4}, {:con, "Chain", "end", []}]}]}
         ]}
      ],
      """
      natErr := func(err error) {
      \tif err == nil || !errors.Is(err, ErrRun) {
      \t\tt.Fatalf("want run error, got %v", err)
      \t}
      \tre, ok := err.(*RunError)
      \tif !ok || re.Reason != "nat" {
      \t\tt.Fatalf("reason %v", err)
      \t}
      }
      _, err := Bump(nil)
      if err == nil || !errors.Is(err, ErrRun) {
      \tt.Fatalf("nil wrap: %v", err)
      }
      if re, ok := err.(*RunError); !ok || re.Reason != "tag" {
      \tt.Fatalf("nil wrap reason: %v", err)
      }
      _, err = Bump(Hold(nil))
      natErr(err)
      _, err = Bump(Hold(big.NewInt(-1)))
      natErr(err)
      _, err = SumPair(MuroPair[MuroNat, MuroNat]{Fst: nil, Snd: big.NewInt(1)})
      natErr(err)
      _, err = SumPair(MuroPair[MuroNat, MuroNat]{Fst: big.NewInt(1), Snd: big.NewInt(-1)})
      natErr(err)
      _, err = FromSome(MuroOpt[MuroNat]{Ok: true, Val: nil})
      natErr(err)
      _, err = FromSome(MuroOpt[MuroNat]{Ok: true, Val: big.NewInt(-1)})
      natErr(err)
      _, err = Second(Link(nil, End()))
      natErr(err)
      _, err = Second(Link(big.NewInt(1), Link(nil, End())))
      natErr(err)
      _, err = Second(Link(big.NewInt(1), Link(big.NewInt(-1), End())))
      natErr(err)
      """
    )
  end

  defp nested_book do
    """
    data Wrap : Type where
      hold : Nat → Wrap

    data Chain : Type where
      end : Chain
      link : Nat → Chain → Chain

    def bump : run Π (b : Wrap) → Nat :=
      λ (b : Wrap) →
        match b motive (λ _ → Nat)
          | hold n => suc n

    def sumPair : run Π (p : Nat × Nat) → Nat :=
      λ (p : Nat × Nat) → let (a, b) = p in suc a

    def fromSome : run Π (o : Opt Nat) → Nat :=
      λ (o : Opt Nat) →
        match o motive (λ _ → Nat)
          | wsome n => suc n
          | wnone => 0

    def second : run Π (xs : Chain) → Nat :=
      λ (xs : Chain) →
        match xs motive (λ _ → Nat)
          | end => 0
          | link _ ys =>
              (match ys motive (λ _ → Nat)
                | end => 0
                | link n _ => suc n)
    """
  end

  defp muro_name("NOf"), do: "nOf"
  defp muro_name("MarksOf"), do: "marksOf"
  defp muro_name("ViewOf"), do: "viewOf"

  defp zero_go("uint64"), do: "0"
  defp zero_go("[]byte"), do: "nil"

  defp eval_scan(bin) do
    # Placeholder replaced once the book is open. The unboxed cases call
    # this only as a marker; agree/3 evaluates "scan" itself when the
    # argument is this tuple.
    {:scan, bin}
  end

  defp eval_call_text(name), do: {:call, name}

  defp wide_book do
    """
    def big : run Nat := 9223372036854775808

    def add : run Π (x : I64) → Π (y : I64) → I64 :=
      λ (x : I64) → λ (y : I64) → addi x y

    def sub : run Π (x : I64) → Π (y : I64) → I64 :=
      λ (x : I64) → λ (y : I64) → subi x y

    def quot : run Π (x : I64) → Π (y : I64) → Opt I64 :=
      λ (x : I64) → λ (y : I64) → divi x y

    def sh : run Π (x : U32) → Π (k : Nat) → U32 :=
      λ (x : U32) → λ (k : Nat) → shli x k

    def shr : run Π (x : I64) → Π (k : Nat) → I64 :=
      λ (x : I64) → λ (k : Nat) → shri x k

    def sat : run U8 := shli (toU8 1) 8

    def fit : run Π (x : U8) → Π (y : U8) → Opt U8 :=
      λ (x : U8) → λ (y : U8) → mulc x y

    def minw : run I64 := toI64 9223372036854775808

    def neg1 : run I64 := subi (toI64 0) (toI64 1)
    """
  end

  defp agree(path, rows, extra \\ "", opts \\ []) do
    {src, funs} = open_path!(path)
    go_check(src, rows_test(funs, rows, extra), opts)
  end

  defp agree_text(name, text, rows, extra \\ "") do
    {src, funs} = open_text!(name, text)
    go_check(src, rows_test(funs, rows, extra))
  end

  defp rows_test(funs, rows, extra) do
    body =
      Enum.map_join(rows, "\n", fn {call, name, args} ->
        value = eval!(funs, name, resolve(funs, args))
        block(call, value)
      end)

    test_src(body <> "\n" <> extra)
  end

  defp resolve(funs, args) do
    Enum.map(args, fn
      {:scan, bin} -> eval!(funs, "scan", [{:bytes, bin}])
      {:call, name} -> eval!(funs, name, [])
      other -> other
    end)
  end

  defp eval!(funs, name, args) do
    case Muro.IR.Eval.call(funs, name, args) do
      {:ok, value} -> value
      {:error, reason} -> flunk("eval #{name} #{inspect(args)}: #{inspect(reason)}")
    end
  end

  defp block(call, value) do
    """
    t.Run(#{inspect(call)}, func(t *testing.T) {
    \tgot, err := #{call}
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \t#{cmp("got", value)}
    })
    """
  end

  defp cmp(got, {:nat, n}) when is_integer(n) and n >= 0 do
    """
    if #{got} == nil || #{got}.Cmp(mustNat(t, "#{n}")) != 0 {
    \tt.Fatalf("%s", #{got})
    }
    """
  end

  defp cmp(got, true), do: "if #{got} != true { t.Fatalf(\"%v\", #{got}) }"
  defp cmp(got, false), do: "if #{got} != false { t.Fatalf(\"%v\", #{got}) }"
  defp cmp(got, :tt), do: "_ = #{got}"

  defp cmp(got, {:word, :u8, n}), do: "if #{got} != uint8(#{n}) { t.Fatalf(\"%v\", #{got}) }"
  defp cmp(got, {:word, :u32, n}), do: "if #{got} != uint32(#{n}) { t.Fatalf(\"%v\", #{got}) }"
  defp cmp(got, {:word, :u64, n}), do: "if #{got} != uint64(#{n}) { t.Fatalf(\"%v\", #{got}) }"

  defp cmp(got, {:word, :i64, n}) when is_integer(n) and n >= 0 do
    "if uint64(#{got}) != uint64(#{n}) { t.Fatalf(\"%v\", #{got}) }"
  end

  defp cmp(got, {:str, bin}) when is_binary(bin) do
    "if #{got} != #{Muro.Emit.Go.Session.string_lit(bin)} { t.Fatalf(\"%q\", #{got}) }"
  end

  defp cmp(got, {:bytes, bin}) when is_binary(bin) do
    "if !bytes.Equal(#{got}, #{go_bytes(bin)}) { t.Fatalf(\"%v\", #{got}) }"
  end

  defp cmp(got, {:some, v}) do
    """
    if !#{got}.Ok { t.Fatal("none") }
    #{cmp(got <> ".Val", v)}
    """
  end

  defp cmp(got, :none), do: "if #{got}.Ok { t.Fatalf(\"some %v\", #{got}.Val) }"

  defp cmp(got, {:pair, a, b}) do
    cmp(got <> ".Fst", a) <> "\n" <> cmp(got <> ".Snd", b)
  end

  defp cmp(got, {:con, "Atom", name, []}) do
    struct = "Atom" <> Muro.Emit.Go.camel(name)
    "if _, ok := #{got}.(#{struct}); !ok { t.Fatalf(\"%T\", #{got}) }"
  end

  defp cmp(got, {:con, "Cell", "cell", [{:word, :u64, n}]}) do
    """
    cell, ok := #{got}.(CellCell)
    if !ok || cell.N != uint64(#{n}) {
    \tt.Fatalf("%T %v", #{got}, #{got})
    }
    """
  end

  defp cmp(got, {:con, dname, ctor, []}) do
    struct = Muro.Emit.Go.camel(dname) <> Muro.Emit.Go.camel(ctor)
    "if _, ok := #{got}.(#{struct}); !ok { t.Fatalf(\"%T want #{struct}\", #{got}) }"
  end

  defp cmp(got, {:con, "Maybe", "just", [inner]}) do
    """
    just, ok := #{got}.(MaybeJust[MuroPair[uint8, []byte]])
    if !ok {
    \tt.Fatalf("%T", #{got})
    }
    #{cmp("just.F0", inner)}
    """
  end

  defp cmp(got, other), do: "t.Fatalf(\"uncompared #{inspect(other)} from %v\", #{got})"

  defp slice_row(go, muro, bin) do
    {"#{go}(#{go_bytes(bin)})", muro, [{:bytes, bin}]}
  end

  defp go_bytes(bin) do
    bytes = for <<b <- bin>>, do: Integer.to_string(b)
    "[]byte{#{Enum.join(bytes, ", ")}}"
  end

  defp test_src(body) do
    """
    package placeholder

    import (
    \t"bytes"
    \t"errors"
    \t"math/big"
    \t"testing"
    )

    func mustNat(t *testing.T, dec string) *big.Int {
    \tn, ok := new(big.Int).SetString(dec, 10)
    \tif !ok || n.Sign() < 0 {
    \t\tt.Fatalf("nat %s", dec)
    \t}
    \treturn n
    }

    func mustI64(t *testing.T, f func() (int64, error)) int64 {
    \tt.Helper()
    \tv, err := f()
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \treturn v
    }

    func TestPure(t *testing.T) {
    \t_ = bytes.Equal
    \t_ = errors.New
    \t_ = big.NewInt(0)
    #{body}
    }
    """
  end

  defp open_outline!(path) do
    {:ok, book} = Muro.Load.file(path)
    open_outline_book!(book, path)
  end

  defp open_outline_text!(name, text) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.write!(path, text)
    open_outline!(path)
  end

  defp open_outline_book!(book, path) do
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, src} = Muro.Emit.Go.render(book, path, [])
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    {:ok, outline} = Muro.Emit.Go.Pure.outline(book)
    {src, funs, outline}
  end

  # First heads of each exported stream, including a seed past int64.
  # The oracle is Muro.IR.Eval.take on the closure image.
  defp stream_test(funs, outline, extra) do
    rows =
      for %{export: true, ret: {:stream, _}, go: go, name: name, params: params} <- outline do
        stream_rows(funs, name, go, params)
      end
      |> List.flatten()

    body = Enum.map_join(rows, "\n", &stream_block/1)

    guards =
      outline
      |> Enum.filter(&(&1.export and &1.params == [:nat] and match?({:stream, _}, &1.ret)))
      |> Enum.map_join("\n", fn %{go: go} ->
        """
        if _, err := #{go}(nil); err == nil || !errors.Is(err, ErrRun) {
        \tt.Fatalf("nil nat %v", err)
        }
        if _, err := #{go}(big.NewInt(-1)); err == nil || !errors.Is(err, ErrRun) {
        \tt.Fatalf("negative %v", err)
        }
        """
      end)

    nil_step = """
    var bare MuroStream[MuroNat]
    if _, err := bare.Uncons(); err == nil || !errors.Is(err, ErrRun) {
    \tt.Fatalf("nil step %v", err)
    }
    """

    test_src(nil_step <> "\n" <> guards <> "\n" <> body <> "\n" <> extra)
  end

  defp stream_rows(funs, name, go, []) do
    [%{call: "#{go}()", heads: take!(funs, name, [], 10)}]
  end

  defp stream_rows(funs, name, go, [:nat]) do
    rows = [
      %{call: "#{go}(mustNat(t, \"0\"))", heads: take!(funs, name, [{:nat, 0}], 10)},
      %{call: "#{go}(mustNat(t, \"3\"))", heads: take!(funs, name, [{:nat, 3}], 10)}
    ]

    # `natsFrom` is one successor per step, so a seed past int64 stays cheap
    # for the evaluator. A stream that adds through `plus` is not.
    if name == "natsFrom" do
      big = 9_223_372_036_854_775_808

      rows ++
        [%{call: "#{go}(mustNat(t, \"#{big}\"))", heads: take!(funs, name, [{:nat, big}], 4)}]
    else
      rows
    end
  end

  defp stream_rows(_funs, _name, _go, _params), do: []

  defp take!(funs, name, args, n) do
    {:ok, stream} = Muro.IR.Eval.call(funs, name, args)
    {:ok, heads} = Muro.IR.Eval.take(funs, stream, n)
    Enum.map(heads, fn {:nat, k} -> k end)
  end

  defp stream_block(%{call: call, heads: heads}) do
    wants = Enum.map_join(heads, ", ", &"\"#{&1}\"")

    """
    t.Run(#{inspect(call)}, func(t *testing.T) {
    \ts, err := #{call}
    \tif err != nil {
    \t\tt.Fatal(err)
    \t}
    \tfor _, want := range []string{#{wants}} {
    \t\tp, err := s.Uncons()
    \t\tif err != nil {
    \t\t\tt.Fatal(err)
    \t\t}
    \t\tif p.Fst == nil || p.Fst.Cmp(mustNat(t, want)) != 0 {
    \t\t\tt.Fatalf("%s", p.Fst)
    \t\t}
    \t\ts = p.Snd
    \t}
    })
    """
  end

  defp open_path!(path) do
    {:ok, book} = Muro.Load.file(path)
    open_book!(book, path)
  end

  defp open_text!(name, text) do
    dir = fresh!()
    path = Path.join(dir, name)
    File.write!(path, text)
    open_path!(path)
  end

  defp open_book!(book, path) do
    book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
    {:ok, src} = Muro.Emit.Go.render(book, path, [])
    {:ok, funs} = Muro.IR.elaborate(book, closures: true)
    {src, funs}
  end

  defp go_check(src, test, opts \\ []) do
    File.mkdir_p!(@cache)
    File.mkdir_p!(@gopath)
    dir = fresh!()
    book = Path.join(dir, "book.go")
    File.write!(book, src)
    test = align_package(src, test)
    test_path = Path.join(dir, "book_test.go")
    File.write!(test_path, test)
    File.write!(Path.join(dir, "go.mod"), "module muro_test\n\n#{@go_mod}\n")
    assert {_, 0} = go_cmd(["gofmt", "-w", test_path])

    if Keyword.get(opts, :format) == :apply do
      {diff, _} = go_cmd(["gofmt", "-d", book])
      assert diff =~ "(uint64(len(s))-v_2)"
      assert diff =~ "(v_13-mark)"
      assert {_, 0} = go_cmd(["gofmt", "-w", book])
    end

    {listed, 0} = go_cmd(["gofmt", "-l", book])

    if String.trim(listed) != "" do
      {diff, _} = go_cmd(["gofmt", "-d", book])
      flunk(diff)
    end

    {vet, vet_code} = go_cmd(["go", "vet", "./..."], dir)
    assert vet_code == 0, vet

    if @have_race do
      {out, code} = go_cmd(["go", "test", "-race", "-count=1", "./..."], dir)
      assert code == 0, out
    else
      {out, code} = go_cmd(["go", "test", "-count=1", "./..."], dir)
      assert code == 0, out
    end
  end

  defp align_package(src, test) do
    [_, pkg] = Regex.run(~r/^package ([A-Za-z0-9_]+)/m, src)
    Regex.replace(~r/^package [A-Za-z0-9_]+/m, test, "package #{pkg}", global: false)
  end

  defp go_cmd([bin | args], dir \\ nil) do
    env =
      System.get_env()
      |> Map.merge(%{
        "GOFLAGS" => "-mod=mod",
        "GOPROXY" => "off",
        "GOTOOLCHAIN" => "local",
        "GOCACHE" => @cache,
        "GOPATH" => @gopath,
        "GO111MODULE" => "on",
        "CGO_ENABLED" => "1"
      })
      |> Enum.to_list()

    opts = [env: env, stderr_to_stdout: true]
    opts = if dir, do: Keyword.put(opts, :cd, dir), else: opts
    System.cmd(bin, args, opts)
  end

  defp fresh! do
    dir = Path.join(System.tmp_dir!(), "muro-go-pure-live-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end
end
