defmodule Muro.Agree do
  @moduledoc false

  # Elaborate a book to the signature `checkSig` reads, and compare that
  # procedure's accept or refuse verdict with `Muro.Check.check_sig/2`.
  # A book outside that term language is reported and not compared.

  alias Muro.{Ast, Check, Load, Prelude}

  @nat_cap 4096
  @fuel_cap 2_000_000
  @fuel_mid 200_000
  @default_jobs 2

  # Fixtures for `muro check --json`. slow.muro is built to run out of fuel,
  # and raising the fuel only makes it slower, so these are not compared.
  @not_books ["test/fixtures/check-json/"]

  @outside %{
    session: "session",
    conform: "conform",
    place: "place",
    scheme: "scheme",
    move: "move",
    endpoint: "endpoint",
    read: "read",
    meet: "meet",
    temporal: "temporal",
    family: "family",
    contract: "contract",
    talk: "talk",
    choreography: "choreography",
    repr: "repr",
    seat: "seat",
    link: "link",
    relay: "relay",
    prefix: "prefix",
    import: "import",
    param: "param",
    axiom: "axiom"
  }

  @doc false
  def coverage(book) when is_list(book) do
    Enum.reduce_while(book, :ok, fn entry, :ok ->
      case cover_entry(entry) do
        :ok -> {:cont, :ok}
        {:not_covered, _} = reason -> {:halt, reason}
      end
    end)
  end

  @doc false
  def signature(book, opts \\ []) when is_list(book) and is_list(opts) do
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())

    case Ast.book_to_db(book) do
      {:error, msg} ->
        {:not_covered, db_reason(msg)}

      {:ok, db} ->
        case coverage(db) do
          {:not_covered, reason} ->
            {:not_covered, reason}

          :ok ->
            case Check.dress_book(db, fuel) do
              {:ok, dressed} ->
                case encode_db(dressed, fuel) do
                  {:ok, text} -> {:ok, text}
                  {:error, msg} -> {:bad, one_line(msg)}
                end

              {:error, msg} ->
                if Check.out_of_fuel?(msg), do: {:fuel, msg}, else: {:dress, one_line(msg)}
            end
        end
    end
  end

  @doc false
  def parse_allow(text) when is_binary(text) do
    text
    |> String.split("\n")
    |> Enum.with_index(1)
    |> Enum.reduce_while({:ok, [], MapSet.new()}, fn {line, n}, {:ok, acc, seen} ->
      raw = String.trim_trailing(line, "\r")
      trimmed = String.trim_leading(raw)

      cond do
        trimmed == "" or String.starts_with?(trimmed, "#") ->
          {:cont, {:ok, acc, seen}}

        true ->
          case String.split(raw, "\t", parts: 2) do
            [path, reason] when path != "" and reason != "" ->
              cond do
                String.contains?(path, "\\") or MapSet.member?(seen, path) ->
                  {:halt, {:error, "allow list line #{n}"}}

                true ->
                  {:cont, {:ok, acc ++ [{path, reason}], MapSet.put(seen, path)}}
              end

            _ ->
              {:halt, {:error, "allow list line #{n}"}}
          end
      end
    end)
    |> case do
      {:ok, acc, _} -> {:ok, acc}
      {:error, _} = err -> err
    end
  end

  @doc false
  def gate(rows, allow) when is_list(rows) and is_list(allow) do
    listed = Map.new(allow)
    mismatches = for {:mismatch, path, _, _} <- rows, do: path
    mismatch_set = MapSet.new(mismatches)

    unlisted =
      Enum.any?(mismatches, fn path -> not Map.has_key?(listed, path) end)

    stale = Enum.filter(allow, fn {path, _} -> not MapSet.member?(mismatch_set, path) end)
    bad? = Enum.any?(rows, &match?({:bad, _, _}, &1))
    text = report(rows, stale)

    if unlisted or stale != [] or bad? do
      {:error, text}
    else
      {:ok, text}
    end
  end

  @doc false
  def default_books(root) when is_binary(root) do
    ["examples/**/*.muro", "lib/muro/std/**/*.muro", "test/**/*.muro"]
    |> Enum.flat_map(fn glob -> Path.wildcard(Path.join(root, glob)) end)
    |> Enum.map(&normalize_path(root, &1))
    |> Enum.reject(&String.starts_with?(&1, @not_books))
    |> Enum.uniq()
    |> Enum.sort()
  end

  @doc false
  def run(opts \\ []) when is_list(opts) do
    root = Keyword.get(opts, :root, File.cwd!())
    fuel = Keyword.get(opts, :fuel, Check.default_fuel())
    checker = expand_opt(root, opts, :checker, Path.join(root, "agda/_build/agree/Main"))
    allow_path = expand_opt(root, opts, :allow, Path.join(root, "scripts/agda-agree/allow.txt"))

    paths =
      opts
      |> Keyword.get(:paths, default_books(root))
      |> Enum.map(&normalize_path(root, &1))
      |> Enum.uniq()
      |> Enum.sort()

    with {:ok, jobs} <- jobs_of(opts),
         {:ok, allow_text} <- read_allow(allow_path),
         {:ok, allow} <- parse_allow(allow_text) do
      prepared = Enum.map(paths, &prepare(root, &1))
      needs_checker? = Enum.any?(prepared, &match?({:ready, _, _, _}, &1))

      cond do
        needs_checker? and not File.regular?(checker) ->
          {:error, "compile the checker with make agda-agree\n"}

        true ->
          rows = judge_all(prepared, fuel, checker, jobs)
          gate(rows, allow)
      end
    else
      {:error, msg} -> {:error, ensure_nl(msg)}
    end
  end

  defp jobs_of(opts) do
    case Keyword.get(opts, :jobs, @default_jobs) do
      n when is_integer(n) and n >= 1 -> {:ok, n}
      _ -> {:error, "jobs must be a positive integer\n"}
    end
  end

  # One worker keeps today's order and runs in this process. More workers
  # judge the larger books first, then the rows go back to path order.
  # A worker that exits is a bad row. It does not drop the rest of the report.
  defp judge_all(prepared, fuel, checker, 1) do
    Enum.map(prepared, &judge_safe(&1, fuel, checker))
  end

  defp judge_all(prepared, fuel, checker, jobs) do
    indexed =
      prepared
      |> Enum.with_index()
      |> Enum.sort_by(fn {item, _index} -> -weight(item) end)

    {:ok, sup} = Task.Supervisor.start_link()

    try do
      sup
      |> Task.Supervisor.async_stream_nolink(
        indexed,
        fn {item, index} -> {index, judge_safe(item, fuel, checker)} end,
        max_concurrency: jobs,
        ordered: false,
        timeout: :infinity,
        zip_input_on_exit: true
      )
      |> Enum.map(&stream_row/1)
      |> Enum.sort_by(&elem(&1, 0))
      |> Enum.map(&elem(&1, 1))
    after
      Supervisor.stop(sup)
    end
  end

  @doc false
  def stream_row({:ok, {index, row}}) when is_integer(index), do: {index, row}

  def stream_row({:exit, {{item, index}, reason}}) when is_integer(index) do
    {index, {:bad, item_path(item), "worker exited: " <> failure_text(reason)}}
  end

  defp weight({:ready, _path, named, db}) do
    :erlang.external_size(named) + :erlang.external_size(db)
  end

  defp weight(_), do: 0

  defp judge_safe(item, fuel, checker) do
    try do
      judge(item, fuel, checker)
    rescue
      e -> {:bad, item_path(item), failure_text(e)}
    catch
      kind, reason ->
        {:bad, item_path(item), failure_text({kind, reason})}
    end
  end

  defp item_path({:not_covered, path, _}), do: path
  defp item_path({:ready, path, _, _}), do: path
  defp item_path(_), do: "unknown"

  defp failure_text(reason) do
    text =
      try do
        if is_exception(reason),
          do: Exception.message(reason),
          else: Exception.format_exit(reason)
      rescue
        _ -> inspect(reason)
      end

    one_line(text)
  end

  defp expand_opt(root, opts, key, default) do
    Path.expand(Keyword.get(opts, key, default), root)
  end

  defp read_allow(path) do
    case File.read(path) do
      {:ok, text} -> {:ok, text}
      {:error, _} -> {:error, "could not read the allow list\n"}
    end
  end

  defp prepare(root, rel) do
    case Load.open(Path.expand(rel, root), check: false) do
      {:error, msg} ->
        {:not_covered, rel, load_reason(msg)}

      {:ok, flat, _lines} ->
        named = Prelude.for_check(flat)

        case Ast.book_to_db(named) do
          {:error, msg} ->
            {:not_covered, rel, db_reason(msg)}

          {:ok, db} ->
            case coverage(db) do
              :ok -> {:ready, rel, named, db}
              {:not_covered, reason} -> {:not_covered, rel, reason}
            end
        end
    end
  end

  defp judge({:not_covered, path, reason}, _fuel, _checker) do
    {:not_covered, path, reason}
  end

  defp judge({:ready, path, named, db}, fuel, checker) do
    climb(path, named, db, fuels(fuel), checker)
  end

  defp fuels(fuel) when is_integer(fuel) do
    [fuel, min(fuel * 10, @fuel_mid), min(fuel * 100, @fuel_cap)]
    |> Enum.map(&max(&1, fuel))
    |> Enum.uniq()
  end

  defp climb(path, named, db, [fuel | rest], checker) do
    IO.puts(:stderr, "agree: #{path} #{fuel}")
    ev = elixir_at(named, path, fuel)

    case Check.dress_book(db, fuel) do
      {:ok, dressed} ->
        case encode_db(dressed, fuel) do
          {:ok, text} ->
            case run_checker(checker, text) do
              {:bad, msg} -> {:bad, path, msg}
              agda -> step(path, named, db, ev, agda, rest, checker)
            end

          {:error, msg} ->
            {:bad, path, one_line(msg)}
        end

      {:error, msg} ->
        dress_failed(path, named, db, ev, msg, rest, checker, fuel)
    end
  end

  defp dress_failed(path, named, db, ev, msg, rest, checker, fuel) do
    cond do
      Check.out_of_fuel?(msg) and rest != [] ->
        climb(path, named, db, rest, checker)

      Check.out_of_fuel?(msg) and accept?(ev) ->
        {:bad, path, "dress ran out of fuel"}

      Check.out_of_fuel?(msg) ->
        compare_undressed(path, db, ev, rest, checker, fuel, named)

      accept?(ev) ->
        {:bad, path, "dress: " <> one_line(msg)}

      refuse?(ev) ->
        compare_undressed(path, db, ev, rest, checker, fuel, named)

      rest != [] ->
        climb(path, named, db, rest, checker)

      true ->
        compare_undressed(path, db, ev, rest, checker, fuel, named)
    end
  end

  defp compare_undressed(path, db, ev, rest, checker, fuel, named) do
    case encode_db(db, fuel) do
      {:ok, text} ->
        case run_checker(checker, text) do
          {:bad, msg} -> {:bad, path, msg}
          agda -> step(path, named, db, ev, agda, rest, checker)
        end

      {:error, msg} ->
        {:bad, path, one_line(msg)}
    end
  end

  defp step(path, named, db, ev, agda, rest, checker) do
    case pair(ev, agda) do
      :same_accept ->
        {:accept, path}

      :same_refuse ->
        {:refuse, path}

      :same_fuel ->
        if rest == [], do: {:refuse, path}, else: climb(path, named, db, rest, checker)

      {:diff, e, a} ->
        if (fuel?(ev) or fuel?(agda)) and rest != [] do
          climb(path, named, db, rest, checker)
        else
          {:mismatch, path, e, a}
        end
    end
  end

  defp elixir_at(named, path, fuel) do
    case Check.check_sig(named, fuel: fuel, entry: path) do
      :ok ->
        {:accept, nil}

      {:error, msg} ->
        if Check.out_of_fuel?(msg), do: {:fuel, msg}, else: {:refuse, msg}
    end
  end

  defp pair({:accept, _}, {:accept, _}), do: :same_accept
  defp pair({:refuse, _}, {:refuse, _}), do: :same_refuse
  defp pair({:fuel, _}, {:fuel, _}), do: :same_fuel
  defp pair(ev, agda), do: {:diff, side(ev), side(agda)}

  defp side({:accept, _}), do: "accept"
  defp side({:refuse, _}), do: "refuse"
  defp side({:fuel, _}), do: "fuel"

  defp accept?({:accept, _}), do: true
  defp accept?(_), do: false

  defp refuse?({:refuse, _}), do: true
  defp refuse?(_), do: false

  defp fuel?({:fuel, _}), do: true
  defp fuel?(_), do: false

  defp run_checker(bin, text) do
    path = sig_path()
    File.write!(path, text)

    try do
      {out, status} = System.cmd(bin, [path], stderr_to_stdout: false)
      classify_agda(status, out)
    rescue
      e -> {:bad, one_line(Exception.message(e))}
    after
      File.rm(path)
    end
  end

  # unique_integer is unique in this VM. The OS pid keeps a second
  # process from writing the same temporary name.
  defp sig_path do
    name = "muro-agree-#{System.pid()}-#{System.unique_integer([:positive])}.sig"
    Path.join(System.tmp_dir!(), name)
  end

  defp classify_agda(status, out) when status != 0 do
    msg = one_line(out)
    {:bad, if(msg == "", do: "checker failed", else: msg)}
  end

  defp classify_agda(0, out) do
    lines =
      out
      |> String.trim()
      |> String.split("\n")
      |> then(fn xs -> if List.last(xs) == "", do: Enum.drop(xs, -1), else: xs end)

    case lines do
      ["accept"] ->
        {:accept, nil}

      ["refuse"] ->
        {:refuse, nil}

      ["refuse" | rest] ->
        msg = Enum.join(rest, "\n")
        if Check.out_of_fuel?(msg), do: {:fuel, msg}, else: {:refuse, msg}

      ["bad"] ->
        {:bad, "bad"}

      ["bad" | rest] ->
        {:bad, one_line(Enum.join(rest, "\n"))}

      _ ->
        {:bad, one_line(out)}
    end
  end

  defp report(rows, stale) do
    lines = Enum.map(rows, &row_line/1) ++ Enum.map(stale, &stale_line/1) ++ [summary(rows)]
    Enum.join(lines, "\n") <> "\n"
  end

  defp row_line({:accept, path}), do: "accept #{path}"
  defp row_line({:refuse, path}), do: "refuse #{path}"
  defp row_line({:not_covered, path, reason}), do: "not-covered #{path} #{reason}"

  defp row_line({:mismatch, path, elixir, agda}),
    do: "mismatch #{path} elixir=#{elixir} agda=#{agda}"

  defp row_line({:bad, path, reason}), do: "bad #{path} #{reason}"

  defp stale_line({path, reason}), do: "stale #{path} #{reason}"

  defp summary(rows) do
    n = length(rows)
    a = count(rows, :accept)
    r = count(rows, :refuse)
    c = count(rows, :not_covered)
    m = count(rows, :mismatch)
    b = count(rows, :bad)
    "#{n} books: #{a} accept, #{r} refuse, #{c} not-covered, #{m} mismatch, #{b} bad"
  end

  defp count(rows, kind) do
    Enum.count(rows, fn row -> elem(row, 0) == kind end)
  end

  defp load_reason(msg) do
    cond do
      String.contains?(msg, "import cycle") -> "import cycle"
      String.contains?(msg, "muro.lock") -> "muro.lock"
      String.contains?(msg, "duplicate name") -> "duplicate name"
      true -> "does not load"
    end
  end

  defp db_reason(msg) do
    cond do
      String.contains?(msg, "duplicate name") -> "duplicate name"
      String.contains?(msg, "param ") and String.contains?(msg, "is supplied") -> "param"
      String.contains?(msg, "import is resolved") -> "import"
      true -> "does not elaborate"
    end
  end

  defp ensure_nl(msg) do
    if String.ends_with?(msg, "\n"), do: msg, else: msg <> "\n"
  end

  defp one_line(msg) when is_binary(msg) do
    msg
    |> String.replace("\r\n", " ")
    |> String.replace("\n", " ")
    |> String.replace("\r", " ")
    |> String.replace("\t", " ")
    |> String.trim()
  end

  defp normalize_path(root, path) do
    root = Path.expand(root)
    expanded = Path.expand(path, root)

    rel =
      case Path.relative_to(expanded, root) do
        ^expanded -> expanded
        inner -> inner
      end

    rel
    |> Path.split()
    |> Enum.reject(&(&1 == "/"))
    |> Enum.join("/")
  end

  defp cover_entry(%{kind: kind}) when is_map_key(@outside, kind) do
    {:not_covered, Map.fetch!(@outside, kind)}
  end

  defp cover_entry(%{kind: :data} = d), do: cover_data(d)

  defp cover_entry(%{mode: mode} = d) when mode in [:run, :spec, :evidence], do: cover_def(d)

  defp cover_entry(%{kind: kind}) when is_atom(kind), do: {:not_covered, Atom.to_string(kind)}

  defp cover_entry(_), do: {:not_covered, "unsupported term"}

  defp cover_data(d) do
    if Map.get(d, :unboxed) == true do
      {:not_covered, "unboxed data"}
    else
      cover_all([
        cover_qtys(Map.get(d, :params, [])),
        cover_binders(Map.get(d, :indices, [])),
        cover_ctors(Map.get(d, :ctors, []))
      ])
    end
  end

  defp cover_def(%{type: ty, body: body}), do: cover_all([cover_term(ty), cover_term(body)])

  defp cover_qtys(params), do: cover_all(Enum.map(params, &cover_qty_of/1))

  defp cover_qty_of({q, _, _}), do: cover_qty(q)
  defp cover_qty_of(_), do: {:not_covered, "unsupported term"}

  defp cover_binders(binders) do
    cover_all(Enum.map(binders, &cover_binder/1))
  end

  defp cover_binder({q, _, a}), do: cover_all([cover_qty(q), cover_term(a)])
  defp cover_binder(_), do: {:not_covered, "unsupported term"}

  defp cover_ctors(ctors), do: cover_all(Enum.map(ctors, &cover_ctor/1))

  defp cover_ctor(%{type: ty}), do: cover_term(ty)
  defp cover_ctor(_), do: {:not_covered, "unsupported term"}

  defp cover_qty(:affine), do: :ok
  defp cover_qty(:reuse), do: :ok
  defp cover_qty(:erased), do: :ok
  defp cover_qty(:linear), do: {:not_covered, "linear mark"}
  defp cover_qty({:grade, _, _}), do: {:not_covered, "grade"}
  defp cover_qty(_), do: {:not_covered, "unsupported term"}

  defp cover_terms(ts), do: cover_all(Enum.map(ts, &cover_term/1))

  defp cover_all(results) do
    results
    |> List.flatten()
    |> Enum.find(:ok, fn
      {:not_covered, _} -> true
      _ -> false
    end)
  end

  defp cover_term(t) when t in [:typ, :nat, :ze, :unit, :one, :empty, :rfl, :i64, :f32ty], do: :ok
  defp cover_term(:atom), do: {:not_covered, "atom"}
  defp cover_term(:string), do: {:not_covered, "string"}
  defp cover_term(:bytes), do: {:not_covered, "bytes"}
  defp cover_term(:slice), do: {:not_covered, "slice"}

  defp cover_term({:nat, n}) when is_integer(n) and n > @nat_cap,
    do: {:not_covered, "numeral above 4096"}

  defp cover_term({:nat, n}) when is_integer(n) and n >= 0, do: :ok
  defp cover_term({:var, i}) when is_integer(i), do: :ok
  defp cover_term({:var, name}) when is_binary(name), do: :ok
  defp cover_term({:def, name}) when is_binary(name), do: :ok
  defp cover_term({:su, t}), do: cover_term(t)
  defp cover_term({:pi, q, a, _, b}), do: cover_all([cover_qty(q), cover_term(a), cover_term(b)])
  defp cover_term({:lam, q, a, _, t}), do: cover_all([cover_qty(q), cover_term(a), cover_term(t)])
  defp cover_term({:app, f, a}), do: cover_terms([f, a])

  defp cover_term({:mdata, e, x, p, bs}) when is_binary(x) and is_list(bs) do
    cover_all([cover_term(e), cover_term(p) | Enum.map(bs, &cover_named_branch/1)])
  end

  defp cover_term({:mdata, e, p, bs}) when is_list(bs) do
    cover_all([cover_term(e), cover_term(p) | Enum.map(bs, &cover_db_branch/1)])
  end

  defp cover_term({:mnat, e, x, p, z, y, s}) when is_binary(x) and is_binary(y) do
    cover_terms([e, p, z, s])
  end

  defp cover_term({:mnat, e, p, z, s}), do: cover_terms([e, p, z, s])
  defp cover_term({:memp, e, x, p}) when is_binary(x), do: cover_terms([e, p])
  defp cover_term({:memp, e, p}), do: cover_terms([e, p])
  defp cover_term({:munit, e, x, p, u}) when is_binary(x), do: cover_terms([e, p, u])
  defp cover_term({:munit, e, p, u}), do: cover_terms([e, p, u])
  defp cover_term({:idt, a, x, y}), do: cover_terms([a, x, y])
  defp cover_term(:ivl), do: :ok
  defp cover_term(:i0), do: :ok
  defp cover_term(:i1), do: :ok
  defp cover_term({:pathp, _, a, x, y}), do: cover_terms([a, x, y])
  defp cover_term({:plam, _, t}), do: cover_term(t)
  defp cover_term({:papp, p, r}), do: cover_terms([p, r])
  defp cover_term({:coe, r, s, _, a, e}), do: cover_terms([r, s, a, e])

  defp cover_term({:hcom, r, s, _, a, x, _, u0, _, u1, _, c}),
    do: cover_terms([r, s, a, x, u0, u1, c])

  defp cover_term({:trunc, a}), do: cover_term(a)
  defp cover_term({:tinc, a}), do: cover_term(a)
  defp cover_term({:tsquash, x, y, r}), do: cover_terms([x, y, r])
  defp cover_term({:trec, a, b, h, f, e}), do: cover_terms([a, b, h, f, e])
  defp cover_term({:quot, a, r}), do: cover_terms([a, r])
  defp cover_term({:qcls, a}), do: cover_term(a)
  defp cover_term({:qeq, a, b, rel, r}), do: cover_terms([a, b, rel, r])
  defp cover_term({:qsquash, p, q, r}), do: cover_terms([p, q, r])
  defp cover_term({:qind, a, r, b, h, f, resp, e}), do: cover_terms([a, r, b, h, f, resp, e])
  defp cover_term({:pdiscr, b, p}), do: cover_terms([b, p])

  defp cover_term({:rwt, eq, x, p, t}) when is_binary(x), do: cover_terms([eq, p, t])
  defp cover_term({:rwt, eq, p, t}), do: cover_terms([eq, p, t])
  defp cover_term({:ann, e, a}), do: cover_terms([e, a])
  defp cover_term({:prod, a, b}), do: cover_terms([a, b])
  defp cover_term({:pair, a, b}), do: cover_terms([a, b])
  defp cover_term({:letp, e, a, b, t}) when is_binary(a) and is_binary(b), do: cover_terms([e, t])
  defp cover_term({:letp, e, t}), do: cover_terms([e, t])
  defp cover_term({:stream, a}), do: cover_term(a)
  defp cover_term({:always, a, p, s}), do: cover_terms([a, p, s])
  defp cover_term({:nu, x, f}) when is_binary(x), do: cover_term(f)
  defp cover_term({:nu, f}), do: cover_term(f)
  defp cover_term({:unf, s, f}), do: cover_terms([s, f])
  defp cover_term({:ucons, s}), do: cover_term(s)
  defp cover_term({:tensor, a, b}), do: cover_terms([a, b])
  defp cover_term({:addi, a, b}), do: cover_terms([a, b])
  defp cover_term({:muli, a, b}), do: cover_terms([a, b])
  defp cover_term({:addt, a, b}), do: cover_terms([a, b])
  defp cover_term({:toi64, t}), do: cover_term(t)
  defp cover_term({:packi, a, b}), do: cover_terms([a, b])
  defp cover_term({:word, _op, args}) when is_list(args), do: cover_terms(args)
  defp cover_term({:f32, _op, args}) when is_list(args), do: cover_terms(args)

  defp cover_term({:bisim, _, _}), do: {:not_covered, "bisim"}
  defp cover_term({:mwbool, _, _, _}), do: {:not_covered, "match on WBool"}
  defp cover_term({:mwbool, _, _, _, _}), do: {:not_covered, "match on WBool"}
  defp cover_term({:mopt, _, _, _}), do: {:not_covered, "match on Opt"}
  defp cover_term({:mopt, _, _, _, _}), do: {:not_covered, "match on Opt"}
  defp cover_term({:atom, _}), do: {:not_covered, "atom"}
  defp cover_term({:matom, _, _, _, _}), do: {:not_covered, "atom"}
  defp cover_term({:matom, _, _, _}), do: {:not_covered, "atom"}
  defp cover_term({:slit, _}), do: {:not_covered, "string"}
  defp cover_term({:scat, _, _}), do: {:not_covered, "string"}
  defp cover_term({:slen, _}), do: {:not_covered, "string"}
  defp cover_term({:seq, _, _}), do: {:not_covered, "string"}
  defp cover_term({:sbytes, _}), do: {:not_covered, "string"}
  defp cover_term({:blit, _}), do: {:not_covered, "bytes"}
  defp cover_term({:bcat, _, _}), do: {:not_covered, "bytes"}
  defp cover_term({:blen, _}), do: {:not_covered, "bytes"}
  defp cover_term({:beq, _, _}), do: {:not_covered, "bytes"}
  defp cover_term({:bsub, _, _, _}), do: {:not_covered, "bytes"}
  defp cover_term({:bget, _, _}), do: {:not_covered, "bytes"}
  defp cover_term({:bunc, _}), do: {:not_covered, "bytes"}
  defp cover_term({:bfold, _, _, _, _}), do: {:not_covered, "bytes"}
  defp cover_term({:baft, _, _}), do: {:not_covered, "bytes"}
  defp cover_term({:btil, _, _}), do: {:not_covered, "bytes"}
  defp cover_term({:xlen, _}), do: {:not_covered, "slice"}
  defp cover_term({:xeq, _, _}), do: {:not_covered, "slice"}
  defp cover_term({:aget, _, _}), do: {:not_covered, "slice"}
  defp cover_term({:afold, _, _, _, _}), do: {:not_covered, "slice"}
  defp cover_term({:bufty, _}), do: {:not_covered, "buf"}
  defp cover_term({:buflit, _, _}), do: {:not_covered, "buf"}
  defp cover_term({:withbuf, _, _, _, _, _}), do: {:not_covered, "buf"}
  defp cover_term({:buflen, _}), do: {:not_covered, "buf"}
  defp cover_term({:bufget, _, _}), do: {:not_covered, "buf"}
  defp cover_term({:bufset, _, _, _}), do: {:not_covered, "buf"}
  defp cover_term({:bufswap, _, _, _}), do: {:not_covered, "buf"}
  defp cover_term(:blaw), do: {:not_covered, "buf"}
  defp cover_term({:hole, _}), do: {:not_covered, "hole"}
  defp cover_term(:linear), do: {:not_covered, "linear mark"}
  defp cover_term({:grade, _, _}), do: {:not_covered, "grade"}
  defp cover_term(_), do: {:not_covered, "unsupported term"}

  defp cover_named_branch({_name, binders, body}) when is_list(binders), do: cover_term(body)
  defp cover_named_branch(_), do: {:not_covered, "unsupported term"}

  defp cover_db_branch({_name, ar, body}) when is_integer(ar), do: cover_term(body)
  defp cover_db_branch(_), do: {:not_covered, "unsupported term"}

  defp encode_db(book, fuel) do
    ctx = build_index(book)

    with {:ok, datas} <- map_ok(data_entries(book), &enc_data(&1, ctx)),
         {:ok, defs} <- map_ok(def_entries(book), &enc_def(&1, ctx)) do
      {:ok,
       Integer.to_string(fuel) <>
         "\n" <> paren("sig", [paren("datas", datas), paren("defs", defs)])}
    end
  end

  defp data_entries(book), do: Enum.filter(book, &match?(%{kind: :data}, &1))

  defp def_entries(book) do
    Enum.filter(book, fn
      %{mode: mode} when mode in [:run, :spec, :evidence] -> true
      _ -> false
    end)
  end

  defp build_index(book) do
    Enum.reduce(book, %{defs: %{}, datas: %{}, ctors: %{}, ndefs: 0, ndatas: 0}, fn
      %{kind: :data, name: name, ctors: ctors}, ctx ->
        di = ctx.ndatas

        ctx = %{
          ctx
          | datas: Map.put_new(ctx.datas, name, di),
            ndatas: di + 1
        }

        Enum.reduce(Enum.with_index(ctors), ctx, fn {ctor, ci}, ctx ->
          %{ctx | ctors: Map.put_new(ctx.ctors, ctor.name, {di, ci})}
        end)

      %{mode: mode, name: name}, ctx when mode in [:run, :spec, :evidence] ->
        fi = ctx.ndefs
        %{ctx | defs: Map.put_new(ctx.defs, name, fi), ndefs: fi + 1}

      _, ctx ->
        ctx
    end)
  end

  defp enc_data(d, ctx) do
    with {:ok, qs} <- map_ok(Enum.map(Map.get(d, :params, []), &elem(&1, 0)), &enc_qty/1),
         {:ok, ixs} <- map_ok(Map.get(d, :indices, []), &enc_ix(&1, ctx)),
         {:ok, ctors} <- map_ok(d.ctors, &enc_ctor(&1, ctx)) do
      {:ok,
       paren("data", [
         quote_atom(d.name),
         paren("qs", qs),
         paren("ixs", ixs),
         paren("ctors", ctors)
       ])}
    end
  end

  defp enc_ix({q, _, t}, ctx) do
    with {:ok, q} <- enc_qty(q),
         {:ok, t} <- enc_term(t, ctx) do
      {:ok, "(" <> q <> " " <> t <> ")"}
    end
  end

  defp enc_ix(_, _), do: {:error, "does not elaborate"}

  defp enc_ctor(%{name: name, type: ty}, ctx) do
    with {:ok, ty} <- enc_term(ty, ctx) do
      {:ok, paren("ctor", [quote_atom(name), ty])}
    end
  end

  defp enc_def(%{name: name, mode: mode, type: ty, body: body}, ctx) do
    with {:ok, mode} <- enc_mode(mode),
         {:ok, ty} <- enc_term(ty, ctx),
         {:ok, body} <- enc_term(body, ctx) do
      {:ok, paren("def", [quote_atom(name), mode, ty, body])}
    end
  end

  defp enc_mode(:run), do: {:ok, "run"}
  defp enc_mode(:spec), do: {:ok, "spec"}
  defp enc_mode(:evidence), do: {:ok, "evid"}
  defp enc_mode(_), do: {:error, "does not elaborate"}

  defp enc_qty(:affine), do: {:ok, "affine"}
  defp enc_qty(:reuse), do: {:ok, "reuse"}
  defp enc_qty(:erased), do: {:ok, "erased"}
  defp enc_qty(_), do: {:error, "does not elaborate"}

  defp enc_term(t, ctx) do
    case t do
      :typ -> {:ok, "typ"}
      :nat -> {:ok, "nat"}
      :ze -> {:ok, "ze"}
      :unit -> {:ok, "unit"}
      :one -> {:ok, "one"}
      :empty -> {:ok, "empty"}
      :rfl -> {:ok, "rfl"}
      :ivl -> {:ok, "ivl"}
      :i0 -> {:ok, "i0"}
      :i1 -> {:ok, "i1"}
      :i64 -> {:ok, "i64"}
      :f32ty -> {:ok, "f32ty"}
      {:nat, n} -> enc_nat(n)
      {:var, i} when is_integer(i) and i >= 0 -> {:ok, paren("var", [Integer.to_string(i)])}
      {:def, name} when is_binary(name) -> resolve(name, ctx)
      {:su, t} -> enc_one("su", t, ctx)
      {:pi, q, a, _, b} -> enc_bind("pi", q, a, b, ctx)
      {:lam, q, a, _, t} -> enc_bind("lam", q, a, t, ctx)
      {:app, f, a} -> enc_two("app", f, a, ctx)
      {:mdata, e, p, bs} when is_list(bs) -> enc_mdata(e, p, bs, ctx)
      {:mnat, e, p, z, s} -> enc_four("mnat", e, p, z, s, ctx)
      {:memp, e, p} -> enc_two("memp", e, p, ctx)
      {:munit, e, p, u} -> enc_three("munit", e, p, u, ctx)
      {:idt, a, x, y} -> enc_three("idt", a, x, y, ctx)
      {:rwt, eq, p, t} -> enc_three("rwt", eq, p, t, ctx)
      {:pathp, _, a, x, y} -> enc_three("pathp", a, x, y, ctx)
      {:plam, _, t} -> enc_one("plam", t, ctx)
      {:papp, p, r} -> enc_two("papp", p, r, ctx)
      {:coe, r, s, _, a, e} -> enc_four("coe", r, s, a, e, ctx)
      {:hcom, r, s, _, a, x, _, u0, _, u1, _, c} -> enc_many("hcom", [r, s, a, x, u0, u1, c], ctx)
      {:trunc, a} -> enc_one("trunc", a, ctx)
      {:tinc, a} -> enc_one("tinc", a, ctx)
      {:tsquash, x, y, r} -> enc_three("tsquash", x, y, r, ctx)
      {:trec, a, b, h, f, e} -> enc_many("trec", [a, b, h, f, e], ctx)
      {:quot, a, r} -> enc_two("quot", a, r, ctx)
      {:qcls, a} -> enc_one("qcls", a, ctx)
      {:qeq, a, b, rel, r} -> enc_four("qeq", a, b, rel, r, ctx)
      {:qsquash, p, q, r} -> enc_three("qsquash", p, q, r, ctx)
      {:qind, a, r, b, h, f, resp, e} -> enc_many("qind", [a, r, b, h, f, resp, e], ctx)
      {:pdiscr, b, p} -> enc_two("pdiscr", b, p, ctx)
      {:ann, e, a} -> enc_two("ann", e, a, ctx)
      {:prod, a, b} -> enc_two("prod", a, b, ctx)
      {:pair, a, b} -> enc_two("pair", a, b, ctx)
      {:letp, e, t} -> enc_two("letp", e, t, ctx)
      {:nu, f} -> enc_one("nu", f, ctx)
      {:unf, s, f} -> enc_two("unf", s, f, ctx)
      {:ucons, s} -> enc_one("ucons", s, ctx)
      {:tensor, a, b} -> enc_two("tensor", a, b, ctx)
      {:addi, a, b} -> enc_two("addi", a, b, ctx)
      {:muli, a, b} -> enc_two("muli", a, b, ctx)
      {:addt, a, b} -> enc_two("addt", a, b, ctx)
      {:toi64, t} -> enc_one("toi64", t, ctx)
      {:packi, a, b} -> enc_two("packi", a, b, ctx)
      {:word, op, args} when is_list(args) -> enc_word(op, args, ctx)
      {:f32, op, args} when is_list(args) -> enc_f32(op, args, ctx)
      _ -> {:error, "does not elaborate"}
    end
  end

  defp enc_nat(n) when is_integer(n) and n >= 0 and n <= @nat_cap, do: {:ok, peano(n)}
  defp enc_nat(n) when is_integer(n) and n > @nat_cap, do: {:error, "numeral above 4096"}
  defp enc_nat(_), do: {:error, "does not elaborate"}

  defp peano(0), do: "ze"

  defp peano(n) when is_integer(n) and n > 0 do
    Enum.reduce(1..n, "ze", fn _, acc -> "(su " <> acc <> ")" end)
  end

  defp enc_one(tag, t, ctx) do
    with {:ok, t} <- enc_term(t, ctx), do: {:ok, paren(tag, [t])}
  end

  defp enc_two(tag, a, b, ctx) do
    with {:ok, a} <- enc_term(a, ctx),
         {:ok, b} <- enc_term(b, ctx),
         do: {:ok, paren(tag, [a, b])}
  end

  defp enc_three(tag, a, b, c, ctx) do
    with {:ok, a} <- enc_term(a, ctx),
         {:ok, b} <- enc_term(b, ctx),
         {:ok, c} <- enc_term(c, ctx),
         do: {:ok, paren(tag, [a, b, c])}
  end

  defp enc_four(tag, a, b, c, d, ctx) do
    with {:ok, a} <- enc_term(a, ctx),
         {:ok, b} <- enc_term(b, ctx),
         {:ok, c} <- enc_term(c, ctx),
         {:ok, d} <- enc_term(d, ctx),
         do: {:ok, paren(tag, [a, b, c, d])}
  end

  defp enc_many(tag, ts, ctx) do
    with {:ok, args} <- map_ok(ts, &enc_term(&1, ctx)), do: {:ok, paren(tag, args)}
  end

  defp enc_bind(tag, q, a, b, ctx) do
    with {:ok, q} <- enc_qty(q),
         {:ok, a} <- enc_term(a, ctx),
         {:ok, b} <- enc_term(b, ctx),
         do: {:ok, paren(tag, [q, a, b])}
  end

  defp enc_mdata(e, p, bs, ctx) do
    with {:ok, e} <- enc_term(e, ctx),
         {:ok, p} <- enc_term(p, ctx),
         {:ok, {ars, bodies}} <- enc_branches(bs, ctx) do
      {:ok, paren("mdata", [e, p, paren("ars", ars), paren("bs", bodies)])}
    end
  end

  defp enc_branches(bs, ctx) do
    Enum.reduce_while(bs, {:ok, {[], []}}, fn
      {_name, ar, body}, {:ok, {ars, bodies}} when is_integer(ar) and ar >= 0 ->
        case enc_term(body, ctx) do
          {:ok, body} ->
            {:cont, {:ok, {ars ++ [Integer.to_string(ar)], bodies ++ [body]}}}

          {:error, _} = err ->
            {:halt, err}
        end

      _, _ ->
        {:halt, {:error, "does not elaborate"}}
    end)
  end

  defp enc_word(op, args, ctx) do
    with {:ok, op} <- enc_wop(op),
         {:ok, args} <- map_ok(args, &enc_term(&1, ctx)) do
      {:ok, paren("word", [op | args])}
    end
  end

  defp enc_f32(op, args, ctx) do
    with {:ok, op} <- enc_fop(op),
         {:ok, args} <- map_ok(args, &enc_term(&1, ctx)) do
      {:ok, paren("f32", [op | args])}
    end
  end

  defp enc_wop({:ty, k}) do
    with {:ok, k} <- enc_kind(k), do: {:ok, paren("wty", [k])}
  end

  defp enc_wop({:lit, k, n}) when is_integer(n) and n >= 0 do
    with {:ok, k} <- enc_kind(k), do: {:ok, "(wlit " <> k <> " " <> Integer.to_string(n) <> ")"}
  end

  defp enc_wop({:of, k}) do
    with {:ok, k} <- enc_kind(k), do: {:ok, paren("wof", [k])}
  end

  defp enc_wop(:ton), do: {:ok, "wton"}
  defp enc_wop(:add), do: {:ok, "wadd"}
  defp enc_wop(:sub), do: {:ok, "wsub"}
  defp enc_wop(:mul), do: {:ok, "wmul"}
  defp enc_wop(:cadd), do: {:ok, "wcadd"}
  defp enc_wop(:csub), do: {:ok, "wcsub"}
  defp enc_wop(:cmul), do: {:ok, "wcmul"}
  defp enc_wop(:div), do: {:ok, "wdiv"}
  defp enc_wop(:rem), do: {:ok, "wrem"}
  defp enc_wop(:eq), do: {:ok, "weq"}
  defp enc_wop(:lt), do: {:ok, "wlt"}
  defp enc_wop(:le), do: {:ok, "wle"}
  defp enc_wop(:and), do: {:ok, "wand"}
  defp enc_wop(:or), do: {:ok, "wor"}
  defp enc_wop(:xor), do: {:ok, "wxor"}
  defp enc_wop(:not), do: {:ok, "wnot"}
  defp enc_wop(:shl), do: {:ok, "wshl"}
  defp enc_wop(:shr), do: {:ok, "wshr"}

  defp enc_wop({:cast, k}) do
    with {:ok, k} <- enc_kind(k), do: {:ok, paren("wcast", [k])}
  end

  defp enc_wop(:bool), do: {:ok, "wbool"}
  defp enc_wop(true), do: {:ok, "wtrue"}
  defp enc_wop(false), do: {:ok, "wfalse"}
  defp enc_wop(:opt), do: {:ok, "wopt"}

  defp enc_wop({:optk, k}) do
    with {:ok, k} <- enc_kind(k), do: {:ok, paren("woptk", [k])}
  end

  defp enc_wop(:some), do: {:ok, "wsome"}
  defp enc_wop(:none), do: {:ok, "wnone"}
  defp enc_wop(:link), do: {:ok, "wlink"}
  defp enc_wop(:law), do: {:ok, "wlaw"}
  defp enc_wop(_), do: {:error, "does not elaborate"}

  defp enc_kind(:u8), do: {:ok, "ku8"}
  defp enc_kind(:u32), do: {:ok, "ku32"}
  defp enc_kind(:u64), do: {:ok, "ku64"}
  defp enc_kind(:i64), do: {:ok, "ki64"}
  defp enc_kind(_), do: {:error, "does not elaborate"}

  defp enc_fop({:flit, n}) when is_integer(n) and n >= 0,
    do: {:ok, "(flit " <> Integer.to_string(n) <> ")"}

  defp enc_fop(op)
       when op in [:fneg, :frsqrt, :fadd, :fsub, :fmul, :fdiv, :fmin, :fmax, :flt, :fle],
       do: {:ok, Atom.to_string(op)}

  defp enc_fop(_), do: {:error, "does not elaborate"}

  defp resolve(name, ctx) do
    cond do
      Map.has_key?(ctx.defs, name) ->
        {:ok, "(def #{ctx.defs[name]})"}

      Map.has_key?(ctx.datas, name) ->
        {:ok, "(dty #{ctx.datas[name]})"}

      Map.has_key?(ctx.ctors, name) ->
        {di, ci} = ctx.ctors[name]
        {:ok, "(ctor #{di} #{ci})"}

      true ->
        {:ok, "(def #{ctx.ndefs})"}
    end
  end

  defp map_ok(xs, f) do
    Enum.reduce_while(xs, {:ok, []}, fn x, {:ok, acc} ->
      case f.(x) do
        {:ok, y} -> {:cont, {:ok, acc ++ [y]}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp paren(tag, []), do: "(" <> tag <> ")"

  defp paren(tag, parts), do: "(" <> tag <> " " <> Enum.join(parts, " ") <> ")"

  defp quote_atom(name) do
    body =
      name
      |> String.replace("\\", "\\\\")
      |> String.replace("\"", "\\\"")

    "\"" <> body <> "\""
  end
end
