defmodule Muro.Emit.Helpers.Scan do
  @moduledoc false

  @deny MapSet.new(~w(
    moduledoc doc impl on_load callback behaviour behavior spec type
    derive optional_callbacks compile dialyzer after_compile before_compile
    deprecated vsn external_resource typedoc opaque enforce_keys
  ))

  @def_re ~r/^[ \t]*def(?:p|macro|macrop)?[ \t]+(?:unquote\([ \t]*:)?([A-Za-z_][A-Za-z0-9_]*[?!]?)/m
  @callback_re ~r/^[ \t]*@callback[ \t]+([A-Za-z_][A-Za-z0-9_]*[?!]?)/m
  @onload_re ~r/@on_load[ \t]+:([A-Za-z_][A-Za-z0-9_]*[?!]?)/
  @attr_re ~r/^[ \t]*@([A-Za-z_][A-Za-z0-9_]*[?!]?)(?![A-Za-z0-9_?!])/m

  @doc false
  def names_in(source) when is_binary(source) do
    defs = captures(@def_re, source)
    callbacks = captures(@callback_re, source)
    loads = captures(@onload_re, source)

    attrs =
      @attr_re
      |> captures(source)
      |> Enum.reject(&MapSet.member?(@deny, &1))

    numbered = numbered_helpers(source)

    MapSet.new(defs ++ callbacks ++ loads ++ attrs ++ numbered)
  end

  # `defp muro_cls_pat_#{id}` stops the name regex at `#`, which
  # reserves the prefix and not the helper the emitter writes.
  # The first generated name is the prefix plus `0`. Later numbers
  # are the same family; `Muro.Emit.Helpers.class_span?/1` claims them.
  defp numbered_helpers(source) do
    defs =
      Regex.scan(
        ~r/^[ \t]*def(?:p|macro|macrop)?[ \t]+(?:unquote\([ \t]*:)?([A-Za-z_][A-Za-z0-9_]*)#\{/m,
        source
      )

    attrs = Regex.scan(~r/^[ \t]*@([A-Za-z_][A-Za-z0-9_]*)#\{/m, source)

    Enum.map(defs ++ attrs, fn [_, prefix] -> prefix <> "0" end)
  end

  @doc false
  def load(mod) when is_atom(mod) do
    # Templates live beside this file. The Elixir emitter and the repr
    # helpers live in lib/muro.
    dir = __DIR__

    otp = scan(mod, Path.join(dir, "otp.ex"))
    exunit = scan(mod, Path.join(dir, "exunit.ex"))
    nif = scan(mod, Path.join(dir, "nif.ex"))
    node = scan(mod, Path.join(dir, "node.ex"))
    elixir = scan(mod, Path.expand("../emit.ex", dir))
    repr = scan(mod, Path.expand("../repr.ex", dir))
    {fsm_child, fsm} = fsm(mod, Path.join(dir, "fsm.ex"))
    order = order_helpers(fsm)

    runs =
      fsm
      |> MapSet.union(order)
      |> MapSet.union(nif)
      |> MapSet.union(elixir)
      |> MapSet.union(repr)

    %{
      otp: otp,
      fsm: fsm,
      fsm_child: fsm_child,
      order: order,
      exunit: exunit,
      nif: nif,
      node: node,
      elixir: elixir,
      repr: repr,
      runs: runs
    }
  end

  defp scan(mod, path) do
    Module.put_attribute(mod, :external_resource, path)

    path
    |> File.read!()
    |> heredocs()
    |> Enum.reduce(MapSet.new(), fn body, acc -> MapSet.union(acc, names_in(body)) end)
  end

  # The child endpoint is a nested module. Its heredocs name `init` /
  # `send` / `recv` and do not define `muro_fsm_*`.
  defp fsm(mod, path) do
    Module.put_attribute(mod, :external_resource, path)

    {child, parent} =
      path
      |> File.read!()
      |> heredocs()
      |> Enum.split_with(&child_heredoc?/1)

    {bodies(child), bodies(parent)}
  end

  @order_public MapSet.new(~w(
    init step down done? expected trace
    g_init g_step g_done? g_expected g_trace
    cf_init cf_shared cf_step cf_expected_shared cf_expected cf_done? cf_keys cf_trace
    host
  ))

  defp order_helpers(fsm) do
    fsm
    |> Enum.flat_map(fn
      "muro_fsm_" <> rest ->
        if MapSet.member?(@order_public, rest), do: [], else: ["muro_order_" <> rest]

      _other ->
        []
    end)
    |> MapSet.new()
  end

  defp bodies(chunks) do
    Enum.reduce(chunks, MapSet.new(), fn body, acc -> MapSet.union(acc, names_in(body)) end)
  end

  defp child_heredoc?(body) do
    not Regex.match?(~r/^[ \t]*defp? muro_fsm_/m, body) and
      (String.contains?(body, "defmodule \#{camel}") or
         String.contains?(body, "def unquote(:send)") or
         Regex.match?(~r/^[ \t]*def (init|recv|expected|check_trace|done\?|finish)\b/m, body))
  end

  defp heredocs(src) do
    src
    |> String.split(~s("""))
    |> Enum.drop(1)
    |> Enum.take_every(2)
  end

  defp captures(re, source) do
    Regex.scan(re, source)
    |> Enum.map(fn [_, name] -> name end)
  end
end

defmodule Muro.Emit.Helpers do
  @moduledoc false

  # Names an Elixir-facing template defines itself: `def`, `defp`,
  # `defmacro`, a callback, `@on_load`, or a module attribute. The set is
  # read from the template text, so a new helper is reserved when the
  # template starts defining it.
  #
  # A run shares a module with the FSM interpreter, the NIF loader, and
  # the repr helpers. It does not
  # share a module with an OTP meeting, a node call, an ExUnit suite, or
  # the FSM child endpoint (`init`, `send`, `recv`). Those stay out of
  # `runs/0`, so a run named `step` or `send` keeps that name.

  @sets Muro.Emit.Helpers.Scan.load(__MODULE__)

  def otp, do: @sets.otp
  def fsm, do: @sets.fsm
  def fsm_child, do: @sets.fsm_child
  def order, do: @sets.order
  def exunit, do: @sets.exunit
  def nif, do: @sets.nif
  def node, do: @sets.node
  def runs, do: @sets.runs

  # `muro_cls_pat_0`, `muro_cls_12`, `muro_hot_pat_0`, `muro_needle_pat_0`,
  # and `muro_fold_3`: helpers `class_attr_block/1` and the module extras
  # of `Muro.Emit` write. A run of that spelling takes the `_2` form.
  def class_span?(name) when is_binary(name) do
    String.match?(name, ~r/\Amuro_(?:cls(?:_pat)?|hot_pat|needle_pat|fold)_[0-9]+\z/)
  end
end
