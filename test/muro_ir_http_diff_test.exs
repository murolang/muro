defmodule Muro.IRHttpDiffTest do
  # The HTTP step book of doctorcorral/muro-http (priv/muro/http, commit
  # 1050ea3), pinned under test/http_step with its evidence
  # removed. Every run and data declaration is verbatim. It sits outside
  # test/fixtures so the corpus walks of other tests do not Share it. The book is
  # checked once; its runs are compared on HTTP request bytes:
  #
  #     normalize == Eval(elaborate) == Eval(Share(elaborate))
  #                == Eval(elaborate(closures: true))
  #
  # and each image in A-normal form (`Muro.IR.Anf`).
  #
  # Share takes most of this module's time on a book this size, so the
  # module runs async beside the rest of the suite.
  use ExUnit.Case, async: true

  Code.require_file("ir_diff_helper.exs", __DIR__)

  alias Muro.IRDiff

  @moduletag timeout: 600_000
  @path "test/http_step/step.muro"
  @request ~w(methodView targetView headerEnd endKnown)

  # Names the worst-path walk sums, so the chosen arm matches the
  # measured request path and not a lighter sibling.
  @walk ~w(methodView targetView versionView headerEnd endKnown crlfFold headerEndAt rememberEnd lineOk methodCode spanEq scan)

  @requests [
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

  setup_all do
    {:ok, book} = Muro.Load.file(@path)
    # A closed run reads up to 16 KiB of request bytes, one call per octet.
    # Its checker depth bound is raised the way the book's own check is.
    ctx = IRDiff.prepare_whole(@path, book)
    {:ok, ctx: Map.merge(ctx, %{eval_fuel: 10_000_000, ref_fuel: 100_000})}
  end

  defp u(n), do: {:word, :u64, n}

  defp st(phase, code, left, keep),
    do: {:con, "St", "st", Enum.map([phase, code, left, keep, 0, 0, 0, 0], &u/1)}

  defp agree!(cases) do
    bad = for {:mismatch, d} <- cases, do: d
    assert bad == []
    skipped = for {:skip, r} <- cases, do: r
    assert skipped == []
    assert Enum.all?(cases, fn {:agree, ks} -> ks == IRDiff.image_keys() end)
    length(cases)
  end

  defp run_all(ctx, calls) do
    calls
    |> Task.async_stream(fn {name, args} -> IRDiff.compare(ctx, name, args) end,
      timeout: :infinity,
      ordered: false
    )
    |> Enum.map(fn {:ok, r} -> r end)
  end

  defp args(ctx, vals), do: Enum.map(vals, &{IRDiff.term!(ctx, &1), &1})

  test "step0 on every request and fact from a fresh read", %{ctx: ctx} do
    calls =
      for req <- @requests, fact <- [1, 2, 3, 4, 6, 9], max <- [16_384, 10] do
        {"step0", args(ctx, [st(0, 0, 0, 0), u(fact), {:bytes, req}, u(max), u(0), u(0)])}
      end

    assert agree!(run_all(ctx, calls)) == length(@requests) * 12
  end

  test "stepFact from every phase", %{ctx: ctx} do
    states =
      [st(1, 400, 0, 1), st(2, 0, 0, 0), st(3, 0, 7, 0), st(4, 0, 0, 0), st(5, 0, 0, 0)] ++
        [st(6, 0, 0, 0), st(7, 0, 0, 0), st(8, 0, 0, 0)]

    calls =
      for s <- states,
          fact <- [1, 2, 3, 4, 5, 6],
          req <- Enum.take_every(@requests, 3),
          {n, owed} <- [{0, 0}, {3, 7}] do
        {"stepFact",
         args(ctx, [s, u(fact), {:bytes, req}, u(16_384), u(n), u(owed), u(1000), u(0), u(60_000)])}
      end

    assert agree!(run_all(ctx, calls)) == length(calls)
  end

  # Closed runs that read a buffer of 16 KiB or more. The checker takes
  # well over ten seconds on each, so they compare the three images
  # with one another and not with normalize.
  @big ~w(sawCapLine sawCapHdr capLineShort sawHdrDone)

  test "every closed run of the book", %{ctx: ctx} do
    closed = for f <- ctx.plain, not Map.get(f, :generated, false), f.params == [], do: f.name
    assert length(closed) > 50
    assert Enum.all?(@big, &(&1 in closed))
    small = closed -- @big
    assert agree!(run_all(ctx, Enum.map(small, &{&1, []}))) == length(small)

    for name <- @big do
      [p | rest] =
        for k <- IRDiff.image_keys(),
            do: IRDiff.observe(Map.fetch!(ctx, k), name, [], ctx.eval_fuel)

      assert {:ok, {:con, "Out", "out", _}} = p
      assert Enum.all?(rest, &(&1 == p))
    end
  end

  # `methodView` and `targetView` only scan a slice. Sharing counts that
  # walk, so a request path computes each once. `headerEnd` on the
  # unknown-end arm of `headerEndAt` stays in that arm.
  test "a request path shares its slice walks and leaves a cold header end", %{ctx: ctx} do
    plain = ctx.plain
    shared = ctx.shared

    assert calls(body(plain, "methodCode"), "methodView") == 3
    assert calls(body(shared, "methodCode"), "methodView") == 1
    assert calls(body(shared, "methodCode"), "targetView") == 1

    assert calls(body(plain, "lineOk"), "targetView") == 1
    assert calls(body(plain, "lineOk"), "missingSpace") == 1
    assert calls(body(shared, "lineOk"), "missingSpace") == 0
    assert calls(body(shared, "lineOk"), "methodView") == 1
    assert calls(body(shared, "lineOk"), "targetView") == 1

    assert calls(body(plain, "statusOfAt"), "lineOk") == 1
    assert calls(body(plain, "statusOfAt"), "methodView") == 0
    assert calls(body(shared, "statusOfAt"), "lineOk") == 0
    assert calls(body(shared, "statusOfAt"), "methodView") == 1
    assert calls(body(shared, "statusOfAt"), "targetView") == 1

    assert calls(body(shared, "headerEndAt"), "headerEnd") == 1
    assert calls(body(shared, "headerEndAt"), "endKnown") == 1
    refute lifted?(body(shared, "headerEndAt"), "headerEnd")

    plain_read = worst(plain, "readFact")
    shared_read = worst(shared, "readFact")

    assert Map.take(plain_read, @request) == %{
             "methodView" => 10,
             "targetView" => 5,
             "headerEnd" => 15,
             "endKnown" => 18
           }

    assert Map.take(shared_read, @request) == %{
             "methodView" => 3,
             "targetView" => 2,
             "headerEnd" => 1,
             "endKnown" => 9
           }

    {:ok, {_, plain_c}} = Muro.Emit.C.render(ctx.book, "step", share: false)
    {:ok, {_, shared_c}} = Muro.Emit.C.render(ctx.book, "step")

    assert c_count(plain_c, "headerEnd") == 14
    assert c_count(shared_c, "headerEnd") == 9
    assert c_count(c_fun(plain_c, "methodCode"), "methodView") == 3
    assert c_count(c_fun(shared_c, "methodCode"), "methodView") == 1
    assert c_count(c_fun(plain_c, "lineOk"), "missingSpace") == 1
    assert c_count(c_fun(shared_c, "lineOk"), "missingSpace") == 0
    assert c_count(c_fun(shared_c, "lineOk"), "targetView") == 1
    assert c_count(c_fun(shared_c, "statusOfAt"), "methodView") == 1
    assert c_count(c_fun(shared_c, "statusOfAt"), "targetView") == 1
    assert c_count(c_fun(shared_c, "headerEndAt"), "headerEnd") == 1
  end

  defp body(funs, name) do
    funs
    |> Enum.find(&(&1.name == name and not Map.get(&1, :generated, false)))
    |> Map.fetch!(:body)
  end

  defp calls(t, name) do
    own = if match?({:call, ^name, _}, t), do: 1, else: 0

    sub =
      cond do
        is_tuple(t) -> t |> Tuple.to_list() |> Enum.map(&calls(&1, name)) |> Enum.sum()
        is_list(t) -> t |> Enum.map(&calls(&1, name)) |> Enum.sum()
        true -> 0
      end

    own + sub
  end

  # True when `name` is evaluated outside a match arm: a hoist above
  # the branch, or a scrutinee. An arm-local call is false.
  defp lifted?(term, name), do: lifted?(term, name, false)

  defp lifted?({:call, n, args}, name, in_arm) do
    (n == name and not in_arm) or Enum.any?(args, &lifted?(&1, name, in_arm))
  end

  defp lifted?({:match, scrut, arms}, name, in_arm) do
    lifted?(scrut, name, in_arm) or
      Enum.any?(arms, fn {:arm, _, _, tm} -> lifted?(tm, name, true) end)
  end

  defp lifted?({:match, scrut, _lay, arms}, name, in_arm),
    do: lifted?({:match, scrut, arms}, name, in_arm)

  defp lifted?(t, name, in_arm) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&lifted?(&1, name, in_arm))

  defp lifted?(t, name, in_arm) when is_list(t),
    do: Enum.any?(t, &lifted?(&1, name, in_arm))

  defp lifted?(_, _, _), do: false

  defp worst(funs, name) do
    by = Map.new(funs, &{&1.name, &1})
    {counts, _} = walk(body(funs, name), by, MapSet.new())
    counts
  end

  defp walk({:call, name, args}, by, stack) do
    base = if name in @walk, do: %{name => 1}, else: %{}

    {counts, stack} =
      Enum.reduce(args, {base, stack}, fn arg, {counts, stack} ->
        {more, stack} = walk(arg, by, stack)
        {add(counts, more), stack}
      end)

    if is_map_key(by, name) and name not in stack do
      {more, _} = walk(by[name].body, by, MapSet.put(stack, name))
      {add(counts, more), stack}
    else
      {counts, stack}
    end
  end

  defp walk({:match, scrut, arms}, by, stack) do
    {scrut_counts, stack} = walk(scrut, by, stack)

    {worst, stack} =
      Enum.reduce(arms, {%{}, stack}, fn {:arm, _, _, tm}, {best, stack} ->
        {counts, stack} = walk(tm, by, stack)
        if sum(counts) > sum(best), do: {counts, stack}, else: {best, stack}
      end)

    {add(scrut_counts, worst), stack}
  end

  defp walk({:match, scrut, _lay, arms}, by, stack),
    do: walk({:match, scrut, arms}, by, stack)

  defp walk(t, by, stack) when is_tuple(t) do
    t
    |> Tuple.to_list()
    |> Enum.reduce({%{}, stack}, fn arg, {counts, stack} ->
      {more, stack} = walk(arg, by, stack)
      {add(counts, more), stack}
    end)
  end

  defp walk(t, by, stack) when is_list(t) do
    Enum.reduce(t, {%{}, stack}, fn arg, {counts, stack} ->
      {more, stack} = walk(arg, by, stack)
      {add(counts, more), stack}
    end)
  end

  defp walk(_, _, stack), do: {%{}, stack}

  defp add(a, b), do: Map.merge(a, b, fn _, x, y -> x + y end)
  defp sum(counts), do: counts |> Map.values() |> Enum.sum()

  defp c_count(src, name), do: length(Regex.scan(~r/\b#{name}\(/, src))

  defp c_fun(src, name) do
    [_, rest] = String.split(src, ~r/\n[^\n;]*\b#{name}\([^;\n]*\)\s*\{/, parts: 2)
    [text | _] = String.split(rest, "\n}\n", parts: 2)
    text
  end
end
