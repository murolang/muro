defmodule Muro.Emit.Lean do
  @moduledoc """
  Lean 4 image of a book: one `.lean` file that needs Lean 4 core only.

  The `data` types and closed `run` functions come from
  `Muro.Emit.Lean.Pure`. A session is one finite state machine: an
  inductive of states, an inductive of labels, and a `step` that returns
  `Except`. A choreography is that same monitor, and a family of a
  choreography keeps one copy of it per key. A keyed family is a
  dispatcher over rows, a departed set, and a tick. Every definition is
  total: no `sorry`, no `partial`, no `unsafe`.

  A finite session or monitor emits one `decide` theorem when the
  state×label space is small enough to elaborate quickly. A larger finite
  machine emits one `rfl` example per accepted step and names the size.
  A keyed family has an unbounded key set, so it emits no `decide`
  theorem over keys. A temporal declaration in a book that has a session
  or a choreography is a comment, for the same reason: the key set is
  unbounded, so the formula is not a `decide` theorem. A temporal
  declaration, or a family, with no session and no choreography to drive
  it is refused.

  A closed `evidence` equation `{f a ≡ b : T}` that `Muro.Emit.Equations`
  collects is a `theorem … := rfl`. An equation the collector skips is a
  comment naming the reason. A stream is refused (`lean: stream in f`).
  A session whose next state carries an argument is refused
  (`lean: unsupported session <name>`): the step is the label, and that
  argument is a value the finite machine does not store. A session or
  choreography of more than 256 states is refused with the count.
  """

  alias Muro.Emit.Equations
  alias Muro.Emit.Fsm
  alias Muro.Emit.Go.Choreo, as: GoChoreo
  alias Muro.Emit.Go.Family, as: GoFamily
  alias Muro.Emit.Go.Match
  alias Muro.Emit.Go.Session, as: GoSession
  alias Muro.Emit.Lean.Choreo, as: LeanChoreo
  alias Muro.Emit.Lean.Family, as: LeanFamily
  alias Muro.Emit.Lean.Session, as: LeanSession
  alias Muro.Emit.Lean.{Name, Pure, Runtime}

  @doc false
  def render(book, path, opts \\ []) when is_list(book) and is_binary(path) do
    case assemble(book, path, opts) do
      {:ok, %{src: src}} -> {:ok, src}
      {:error, _} = err -> err
    end
  end

  @doc false
  # Names the emitted file claimed, so a test can build a trace without
  # guessing a collision suffix.
  def outline(book, path, opts \\ []) when is_list(book) and is_binary(path) do
    case assemble(book, path, opts) do
      {:ok, %{outline: outline}} -> {:ok, outline}
      {:error, _} = err -> err
    end
  end

  @doc false
  def check_namespace(nil), do: :ok

  def check_namespace(ns) do
    if Name.namespace?(ns), do: :ok, else: {:error, "lean: namespace #{inspect(ns)}"}
  end

  defp assemble(book, path, opts) do
    case Muro.Emit.BufRefuse.prepare(book, :lean) do
      {:error, msg} ->
        {:error, msg}

      :ok ->
        assemble_f32(book, path, opts)
    end
  end

  defp assemble_f32(book, path, opts) do
    case Muro.Emit.F32Refuse.prepare(book, :lean) do
      {:error, msg} ->
        {:error, msg}

      {:ok, book, notes} ->
        case assemble_book(book, path, opts) do
          {:ok, %{src: src} = image} ->
            {:ok, %{image | src: Muro.Emit.F32Refuse.banner(:lean, notes) <> src}}

          other ->
            other
        end
    end
  end

  defp assemble_book(book, path, opts) do
    ns = Keyword.get(opts, :namespace) || Name.camel(Path.basename(path, ".muro"))

    with :ok <- check_namespace(ns) do
      case Fsm.prepare(book, path, Keyword.take(opts, [:root, :fuel])) do
        {:ok, plan} ->
          machines(book, path, opts, ns, plan)

        {:error, msg} ->
          if no_session?(msg), do: plain(book, path, opts, ns), else: {:error, msg}
      end
    end
  end

  defp no_session?(msg) when is_binary(msg), do: String.ends_with?(msg, "has no session to emit")
  defp no_session?(_), do: false

  # Equation collection refuses a meeting that may fail. The session
  # image still emits: `down` is the failure arm. The flag is cleared
  # only for that collection.
  defp unmark(book) do
    Enum.map(book, fn
      %{kind: :meet} = meet -> Map.put(meet, :may_fail, %{})
      other -> other
    end)
  end

  # A book prepare will not drive. A temporal declaration is refused
  # before a family. Anything else is the data and run image, byte for
  # byte the file a book with no machine declarations produces.
  defp plain(book, path, opts, ns) do
    temporal = Enum.find(book, &(Map.get(&1, :kind) == :temporal))
    family = Enum.find(book, &(Map.get(&1, :kind) == :family))

    cond do
      temporal != nil -> {:error, "lean: temporal #{temporal.name} is not emitted"}
      family != nil -> {:error, "lean: family #{family.name} is not emitted"}
      true -> render_pure(book, path, opts, ns)
    end
  end

  defp render_pure(book, path, opts, ns) do
    emit_book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()

    case Pure.compile(emit_book, MapSet.new()) do
      :skip ->
        {:error, "#{path} has no run to emit"}

      {:error, msg} ->
        {:error, msg}

      {:ok, image} ->
        with {:ok, theorems} <- theorems(path, book, image, opts) do
          body = Enum.reject([image.data, image.runs, theorems], &(&1 == ""))
          text = Enum.join(body, "\n")
          helpers = Runtime.source(text <> repr_need(image))
          {:ok, %{src: wrap(ns, helpers, text), outline: empty_outline(ns)}}
        end
    end
  end

  defp machines(book, path, opts, ns, plan) do
    marked = Enum.any?(book, &Muro.Fail.marked?/1)

    ctx = %{
      decls: book |> Muro.Emit.QuotientRaw.prune(funs: []) |> Muro.Session.payload_decls(),
      reprs: for(%{kind: :repr, name: name} <- book, do: name),
      match: Match.empty(),
      marked: marked,
      fails: if(marked, do: Fsm.failure_table(book, plan), else: %{})
    }

    with {:ok, sessions, ctx} <- compile_sessions(plan, ctx),
         {:ok, families} <- compile_families(plan, book),
         {:ok, globals, _ctx} <- compile_globals(plan, ctx),
         {:ok, cfams} <- compile_cfams(plan, globals) do
      emit_book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      reserved = if(families == [], do: MapSet.new(), else: LeanFamily.engine_names())

      case Pure.compile(emit_book, reserved) do
        {:error, msg} ->
          {:error, msg}

        pure ->
          image = pure_image(pure, reserved)
          seed = seed_used(image)
          ctor_seed = ctor_seed(image)

          case claim_all(sessions, families, globals, cfams, plan, seed, ctor_seed) do
            {:error, _} = err ->
              err

            {:ok, parts, used} ->
              with {:ok, proved} <- theorems(path, unmark(book), image, opts, used) do
                temporals = temporal_comments(book)

                outline = %{
                  namespace: ns,
                  sessions: outlines(parts.sessions),
                  families: outlines(parts.families),
                  monitors: outlines(parts.monitors),
                  cfams: outlines(parts.cfams),
                  temporals: for(%{kind: :temporal, name: name} <- book, do: name)
                }

                {:ok, %{src: stitch(ns, image, parts, proved, temporals), outline: outline}}
              end
          end
      end
    end
  end

  defp pure_image({:ok, image}, _reserved), do: image

  defp pure_image(:skip, reserved) do
    %{data: "", runs: "", used: reserved, names: %{}, ctor_names: %{}, type_names: %{}, funs: []}
  end

  defp seed_used(image) do
    MapSet.union(
      image.used,
      MapSet.union(
        Pure.reserved(),
        MapSet.new(Name.keywords() ++ Name.inductive_aux())
      )
    )
  end

  # Constructor short names of one inductive may be reused by another
  # (`Tree.leaf` and `PingState.leaf`, or `Send1` on two sessions).
  # The seed for those claims is the reserved and top-level names, with
  # data constructor shorts removed so they can be reused too.
  defp ctor_seed(image) do
    shorts =
      image.ctor_names
      |> Map.values()
      |> Enum.map(&Name.raw/1)
      |> MapSet.new()

    MapSet.difference(seed_used(image), shorts)
  end

  defp compile_sessions(plan, ctx) do
    pairs = Enum.map(plan.sessions, fn sess -> {sess, Map.fetch!(plan.opened, sess.name)} end)

    Enum.reduce_while(pairs, {:ok, [], ctx}, fn {sess, entry}, {:ok, acc, ctx} ->
      # The Lean step has no payload, so a case on a run cannot be
      # emitted faithfully. Do not retry that lowering.
      case GoSession.compile(sess, entry, ctx, nil, run_case: false) do
        {:error, msg} -> {:halt, lean_err({:error, msg})}
        {:ok, image} -> {:cont, {:ok, acc ++ [image], %{ctx | match: image.match}}}
      end
    end)
  end

  defp compile_families(plan, book) do
    Enum.reduce_while(plan.families, {:ok, []}, fn family, {:ok, acc} ->
      case GoFamily.compile(family, book) do
        {:error, msg} -> {:halt, lean_err({:error, msg})}
        {:ok, image} -> {:cont, {:ok, acc ++ [image]}}
      end
    end)
  end

  defp compile_globals(plan, ctx) do
    Enum.reduce_while(plan.globals, {:ok, [], ctx}, fn global, {:ok, acc, ctx} ->
      case GoChoreo.compile(global, ctx.match, ctx.decls, ctx.reprs) do
        {:error, msg} ->
          {:halt, lean_err({:error, msg})}

        {:ok, image, match} ->
          {:cont, {:ok, acc ++ [image], %{ctx | match: match}}}
      end
    end)
  end

  defp compile_cfams(plan, globals) do
    by_name = Map.new(globals, &{&1.name, &1})

    Enum.reduce_while(plan.cfams, {:ok, []}, fn cfam, {:ok, acc} ->
      case Map.fetch(by_name, cfam.plan) do
        :error -> {:halt, {:error, "lean: unsupported protocol"}}
        {:ok, _image} -> {:cont, {:ok, acc ++ [cfam]}}
      end
    end)
  end

  defp lean_err({:error, "go:" <> rest}), do: {:error, "lean:" <> rest}
  defp lean_err(other), do: other

  defp claim_all(sessions, families, globals, cfams, plan, used, ctor_seed) do
    preambles = Map.new(plan.cfams, &{&1.plan, &1.preamble})

    with {:ok, sessions, used, ctor_seed} <-
           render_each(sessions, used, ctor_seed, &LeanSession.render/3),
         {:ok, families, used, ctor_seed} <-
           render_each(families, used, ctor_seed, &LeanFamily.render/3),
         {:ok, monitors, used, ctor_seed} <- render_monitors(globals, preambles, used, ctor_seed),
         {:ok, cfams, used, _ctor_seed} <- render_cfams(cfams, monitors, used, ctor_seed) do
      {:ok, %{sessions: sessions, families: families, monitors: monitors, cfams: cfams}, used}
    end
  end

  defp render_each(items, used, ctor_seed, fun) do
    Enum.reduce_while(items, {:ok, [], used, ctor_seed}, fn item, {:ok, acc, used, ctor_seed} ->
      case fun.(item, used, ctor_seed) do
        {:ok, src, outline, used, ctor_seed} ->
          {:cont, {:ok, acc ++ [{src, outline}], used, ctor_seed}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
  end

  defp render_monitors(globals, preambles, used, ctor_seed) do
    Enum.reduce_while(globals, {:ok, [], used, ctor_seed}, fn image,
                                                              {:ok, acc, used, ctor_seed} ->
      case LeanChoreo.render(image, Map.get(preambles, image.name), used, ctor_seed) do
        {:ok, src, outline, used, ctor_seed} ->
          {:cont, {:ok, acc ++ [{src, outline}], used, ctor_seed}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
  end

  defp render_cfams(cfams, monitors, used, ctor_seed) do
    by_name = Map.new(monitors, fn {_src, outline} -> {outline.name, outline} end)

    Enum.reduce_while(cfams, {:ok, [], used, ctor_seed}, fn cfam, {:ok, acc, used, ctor_seed} ->
      {:ok, src, outline, used, ctor_seed} =
        LeanChoreo.render_family(cfam, Map.fetch!(by_name, cfam.plan), used, ctor_seed)

      {:cont, {:ok, acc ++ [{src, outline}], used, ctor_seed}}
    end)
  end

  defp outlines(rows), do: Enum.map(rows, fn {_src, outline} -> outline end)

  defp stitch(ns, image, parts, theorems, temporals) do
    engine = if(parts.families == [], do: "", else: LeanFamily.engine())

    body =
      Enum.reject(
        [
          engine,
          image.data,
          image.runs,
          join_src(parts.sessions),
          join_src(parts.monitors),
          join_src(parts.families),
          join_src(parts.cfams),
          temporals,
          theorems
        ],
        &(&1 == "")
      )

    text = Enum.join(body, "\n")
    wrap(ns, Runtime.source(text <> repr_need(image)), text)
  end

  defp join_src(rows), do: Enum.map_join(rows, "\n", fn {src, _} -> src end)

  defp temporal_comments(book) do
    book
    |> Enum.filter(&(Map.get(&1, :kind) == :temporal))
    |> Enum.map_join("\n", fn %{name: name} ->
      """
      -- temporal #{name}: not emitted
      -- The key set is unbounded, so #{name} is not a decide theorem.
      """
      |> String.trim_trailing()
    end)
  end

  defp empty_outline(ns) do
    %{namespace: ns, sessions: [], families: [], monitors: [], cfams: [], temporals: []}
  end

  defp wrap(ns, helpers, text) do
    version = Application.spec(:muro, :vsn) |> to_string()

    [
      "-- Generated by muro #{version}. Do not edit.\n",
      "-- Lean 4 core only. Spec and evidence proofs are not emitted; a closed\n-- evidence equation is a theorem the kernel checks by rfl.\n",
      "set_option linter.unusedVariables false\n",
      "namespace #{ns}\n",
      helpers,
      text,
      "end #{ns}\n"
    ]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
    |> tighten()
  end

  defp repr_need(image) do
    if String.contains?(image.data, "ByteArray"), do: " instReprByteArrayMuro", else: ""
  end

  defp theorems(path, book, image, opts, extra \\ MapSet.new()) do
    # Types, constructors, runs, Lean core names, and runtime helpers
    # are already claimed into `image.used`. Session, monitor, and
    # family names claimed after that are in `extra`.
    taken = MapSet.union(image.used, extra)

    with {:ok, %{items: items}} <-
           Equations.collect(path, book,
             fuel: Keyword.get(opts, :fuel, Muro.Check.default_fuel()),
             print: fn term, scope -> print_value(term, scope, image) end,
             names: fn _ -> image.names end
           ) do
      {rows, _} =
        Enum.map_reduce(items, taken, fn
          {:test, t}, used ->
            {raw, used} = Name.claim(t.name, used)

            {"/-- `evidence #{t.name}` -/
theorem #{Name.ident(raw)} : #{side(t.lhs)} = #{side(t.rhs)} := rfl\n", used}

          {:skip, s}, used ->
            {"-- evidence #{s.name}: skipped, #{String.replace(s.reason, "\n", " ")}\n", used}
        end)

      {:ok, Enum.join(rows, "\n")}
    end
  end

  defp side({:call, f, []}), do: f
  defp side({:call, f, args}), do: f <> " " <> Enum.map_join(args, " ", &paren/1)
  defp side({:value, src}), do: src

  defp paren(s), do: if(String.contains?(s, " "), do: "(" <> s <> ")", else: s)

  @doc false
  # One closed normal form as a Lean term.
  def print_value(term, book, image) do
    {:ok, pv(term, book, image)}
  catch
    {:lean_print, reason} -> {:error, reason}
  end

  defp pv(:ze, _, _), do: "0"
  defp pv({:nat, n}, _, _) when is_integer(n), do: Integer.to_string(n)

  defp pv({:su, _} = t, _, _) do
    case Muro.Word.nat_closed(t) do
      {:ok, n} -> Integer.to_string(n)
      :error -> throw({:lean_print, :shape})
    end
  end

  defp pv(:one, _, _), do: "()"
  defp pv({:pair, a, b}, bk, im), do: "(" <> pv(a, bk, im) <> ", " <> pv(b, bk, im) <> ")"
  defp pv({:ann, t, _}, bk, im), do: pv(t, bk, im)
  defp pv({:rwt, _, _, t}, bk, im), do: pv(t, bk, im)
  defp pv({:word, {:lit, k, n}, []}, _, _), do: Pure.word_lit(k, Muro.Word.residue(k, n))

  defp pv({:word, {:of, k}, [t]}, _, _) do
    case Muro.Word.nat_closed(t) do
      {:ok, n} -> Pure.word_lit(k, Muro.Word.of(k, n))
      :error -> throw({:lean_print, :shape})
    end
  end

  defp pv({:word, true, []}, _, _), do: "true"
  defp pv({:word, false, []}, _, _), do: "false"
  defp pv({:word, :none, []}, _, _), do: "none"
  defp pv({:word, :some, [p]}, bk, im), do: "some " <> paren(pv(p, bk, im))

  defp pv({:slit, bin}, _, _) when is_binary(bin) do
    if String.valid?(bin), do: Name.string_lit(bin), else: throw({:lean_print, :shape})
  end

  defp pv({:blit, bin}, _, _) when is_binary(bin) do
    "muroBytes [" <> Enum.map_join(:binary.bin_to_list(bin), ", ", &Integer.to_string/1) <> "]"
  end

  defp pv({:atom, name}, _, im) do
    case Map.fetch(im.ctor_names, {"Atom", name}) do
      {:ok, c} -> Map.fetch!(im.type_names, "Atom") <> "." <> c
      :error -> throw({:lean_print, :shape})
    end
  end

  defp pv({:def, name}, bk, im), do: ctor(name, [], bk, im)

  defp pv({:app, _, _} = t, bk, im) do
    case spine(t, []) do
      {{:def, name}, args} -> ctor(name, args, bk, im)
      _ -> throw({:lean_print, :shape})
    end
  end

  defp pv({:lam, _, _, _, _}, _, _), do: throw({:lean_print, :function})
  defp pv({:var, _}, _, _), do: throw({:lean_print, :open})
  defp pv(_, _, _), do: throw({:lean_print, :shape})

  defp spine({:app, f, a}, acc), do: spine(f, [a | acc])
  defp spine(h, acc), do: {h, acc}

  defp ctor(name, args, book, im) do
    found =
      Enum.find_value(book, fn
        %{kind: :data, name: dname, ctors: ctors} = d ->
          case Enum.find(ctors, &(&1.name == name)) do
            nil -> nil
            c -> {dname, d, c}
          end

        _ ->
          nil
      end)

    case found do
      nil ->
        throw({:lean_print, :open})

      {dname, d, c} ->
        tele = telescope(c.type, [])
        nparams = length(Map.get(d, :params, []))

        args =
          cond do
            length(args) == length(tele) -> args
            length(args) == length(tele) + nparams -> Enum.drop(args, nparams)
            true -> throw({:lean_print, :shape})
          end

        live =
          Enum.zip(tele, args)
          |> Enum.reject(fn {{q, _, _}, _} -> q == :erased or Muro.IR.erased_qty?(q) end)
          |> Enum.map(fn {_, a} -> paren(pv(a, book, im)) end)

        head =
          Map.fetch!(im.type_names, dname) <> "." <> Map.fetch!(im.ctor_names, {dname, name})

        Enum.join([head | live], " ")
    end
  end

  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(_, acc), do: Enum.reverse(acc)

  defp tighten(src) do
    src
    |> String.replace(~r/[ \t]+\n/, "\n")
    |> String.replace(~r/\n{3,}/, "\n\n")
    |> String.trim_trailing()
    |> Kernel.<>("\n")
  end
end
