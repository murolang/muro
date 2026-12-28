defmodule Muro.AgreeTest do
  use ExUnit.Case, async: true

  import ExUnit.CaptureIO

  alias Muro.{Agree, Parser, Prelude}

  test "a session is outside the compared language" do
    assert {:not_covered, "session"} = Agree.coverage([%{kind: :session, name: "S"}])
  end

  test "a closed numeral above 4096 is outside the comparison" do
    assert :ok = Agree.coverage([nat_def(4096)])
    assert {:not_covered, "numeral above 4096"} = Agree.coverage([nat_def(4097)])
    assert {:not_covered, "numeral above 4096"} = Agree.signature([nat_def(4097)])
  end

  test "zero is ze" do
    assert {:ok, text} = Agree.signature([nat_def(0)])
    assert text =~ "nat ze)"
    refute text =~ "(su "
  end

  test "bisim and a linear mark are outside the compared language" do
    bisim = %{name: "b", mode: :spec, type: :typ, body: {:bisim, :ze, :ze}}
    assert {:not_covered, "bisim"} = Agree.coverage([bisim])

    linear = %{
      name: "f",
      mode: :run,
      type: {:pi, :linear, :nat, "x", :nat},
      body: {:lam, :linear, :nat, "x", {:var, "x"}}
    }

    assert {:not_covered, "linear mark"} = Agree.coverage([linear])
  end

  test "a run identity serializes as a signature" do
    {:ok, book} =
      Parser.parse("""
      def id : run Π (x : Nat) → Nat := λ (x : Nat) → x
      """)

    assert {:ok, text} = Agree.signature(book)
    assert String.starts_with?(text, "2000\n")
    assert text =~ "(sig "
    assert text =~ ~s|(def "id" run |
    assert text =~ "(var 0)"
  end

  test "word booleans keep the constructor names" do
    book = [
      %{name: "t", mode: :run, type: {:word, :bool, []}, body: {:word, true, []}}
    ]

    assert {:ok, text} = Agree.signature(book)
    assert text =~ "(word wbool)"
    assert text =~ "(word wtrue)"
    refute text =~ "(word true)"
  end

  test "a match in an erased argument is dressed in spec" do
    {:ok, book} =
      Parser.parse("""
      data Bool : Type where
        tt : Bool
        ff : Bool

      def erasedNat : evidence Π (-n : Nat) → Nat := λ (-n : Nat) → 0

      def use : evidence Π (-b : Bool) → Nat :=
        λ (-b : Bool) →
          erasedNat (match b motive (λ (_ : Bool) → Nat)
            | tt => 0
            | ff => 0)
      """)

    assert {:ok, text} = Agree.signature(book)
    assert text =~ "(mdata (var 0) nat (ars 0 0) (bs ze ze))"
  end

  test "a projection in an erased argument is dressed in spec" do
    {:ok, book} =
      Parser.parse("""
      def erasedNat : evidence Π (-n : Nat) → Nat := λ (-n : Nat) → 0

      def use : evidence Π (-p : Nat × Nat) → Nat :=
        λ (-p : Nat × Nat) → erasedNat (fst p)
      """)

    assert {:ok, text} = Agree.signature(book)
    assert text =~ "(letp (var 0) (var 1))"
  end

  test "a dressed match arm is a constructor telescope" do
    {:ok, book} =
      Parser.parse("""
      data Pair (A : Type) (B : Type) : Type where
        mk : A → B → Pair A B

      def fst : run Π (A : Type) → Π (B : Type) → Π (p : Pair A B) → A :=
        λ (A : Type) → λ (B : Type) → λ (p : Pair A B) →
          match p motive (λ (_ : Pair A B) → A)
            | mk a b => a

      def pair00 : run Pair Nat Nat := mk 0 0
      """)

    assert {:ok, text} = Agree.signature(book)
    assert text =~ "(mdata "
    assert text =~ "(bs (lam "
    assert text =~ "(ctor 0 0)"
    assert text =~ "(dty 0)"
  end

  test "half_ok keeps plus and the prelude pred" do
    {:ok, book} = File.read!("examples/half_ok.muro") |> Parser.parse()
    assert {:ok, text} = book |> Prelude.for_check() |> Agree.signature()
    assert text =~ ~s|(def "plus"|
    assert text =~ ~s|(def "pred"|
  end

  test "bad_positive is a signature the two checkers can both refuse" do
    {:ok, book} = File.read!("examples/bad_positive.muro") |> Parser.parse()
    assert {:ok, text} = Agree.signature(book)
    assert text =~ ~s|(data "D"|
  end

  test "accept must be the whole output of the compiled checker" do
    dir = Path.join(System.tmp_dir!(), "muro-agree-test-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    try do
      exact = fake_checker(dir, "exact", "accept")
      garbage = fake_checker(dir, "garbage", "accept\nextra")
      opts = [paths: ["examples/half_ok.muro"], allow: "scripts/agda-agree/allow.txt"]

      assert {:ok, text} = Agree.run(Keyword.put(opts, :checker, exact))
      assert text =~ "accept examples/half_ok.muro\n"
      assert text =~ "1 books: 1 accept, 0 refuse, 0 not-covered, 0 mismatch, 0 bad\n"

      assert {:error, text} = Agree.run(Keyword.put(opts, :checker, garbage))
      assert text =~ "bad examples/half_ok.muro accept extra\n"
      assert text =~ "1 books: 0 accept, 0 refuse, 0 not-covered, 0 mismatch, 1 bad\n"
    after
      File.rm_rf!(dir)
    end
  end

  defp fake_checker(dir, name, output) do
    path = Path.join(dir, name)
    File.write!(path, "#!/bin/sh\nprintf '%s\\n' '#{output}'\n")
    File.chmod!(path, 0o755)
    path
  end

  test "the allow list and the gate" do
    assert {:ok, []} = Agree.parse_allow("# comment\n\n")
    assert {:ok, [{"a.muro", "reason"}]} = Agree.parse_allow("a.muro\treason\n")
    assert {:error, "allow list line 2"} = Agree.parse_allow("a.muro\tone\na.muro\ttwo\n")
    assert {:error, "allow list line 1"} = Agree.parse_allow("no tab\n")

    mismatch = [{:mismatch, "examples/a.muro", "accept", "refuse"}]

    assert {:error, text} = Agree.gate(mismatch, [])
    assert text =~ "mismatch examples/a.muro elixir=accept agda=refuse"
    assert text =~ "1 books: 0 accept, 0 refuse, 0 not-covered, 1 mismatch, 0 bad\n"

    assert {:ok, listed} = Agree.gate(mismatch, [{"examples/a.muro", "known"}])
    assert listed =~ "mismatch examples/a.muro elixir=accept agda=refuse"

    assert {:error, stale} =
             Agree.gate([{:accept, "examples/a.muro"}], [{"examples/a.muro", "known"}])

    assert stale =~ "stale examples/a.muro known"

    assert {:error, bad} = Agree.gate([{:bad, "a.muro", "expected one s-expression"}], [])
    assert bad =~ "bad a.muro expected one s-expression"
    assert bad =~ "0 mismatch, 1 bad\n"
  end

  test "--jobs rejects zero, a negative, and a non-integer" do
    for args <- [
          ["--jobs", "0"],
          ["--jobs", "-2"],
          ["--jobs", "no"],
          ["--jobs"],
          ["--jobs", "1.5"]
        ] do
      assert_raise Mix.Error, ~r/usage: mix muro\.agree \[--checker PATH\]/, fn ->
        Mix.Tasks.Muro.Agree.run(args)
      end
    end

    assert {:error, msg} = Agree.run(jobs: 0, paths: ["x.muro"])
    assert msg =~ "jobs must be a positive integer\n"
    assert {:error, "jobs must be a positive integer\n"} = Agree.run(jobs: "2", paths: ["x.muro"])
  end

  test "jobs 1, jobs 2, and the default report the same rows" do
    # Books stay under the project. An absolute path outside it loses its
    # leading slash in the report path and then does not load.
    dir = Path.join(File.cwd!(), "tmp/muro-agree-jobs-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    try do
      books = sample_books(dir)
      allow = Path.join(dir, "allow.txt")
      File.write!(allow, "# none\n")
      checker = slow_checker(dir)

      base = [paths: books, allow: allow, checker: checker]

      reset_probe(dir)
      one = report!(Keyword.put(base, :jobs, 1))
      assert max_seen(dir) == 1

      reset_probe(dir)
      two = report!(Keyword.put(base, :jobs, 2))
      assert max_seen(dir) >= 2
      assert two == one

      paths = sigs(dir)
      assert length(paths) == 3
      assert Enum.uniq(paths) == paths
      pid = System.pid()

      for path <- paths do
        assert Path.basename(path) =~ ~r/^muro-agree-#{pid}-\d+\.sig$/
        refute File.exists?(path)
      end

      reset_probe(dir)
      assert report!(base) == one
      assert max_seen(dir) >= 2

      accepts =
        one
        |> String.split("\n", trim: true)
        |> Enum.filter(&String.starts_with?(&1, "accept "))

      assert accepts == Enum.sort(accepts)
      assert one =~ "not-covered "
      assert one =~ "4 books: 3 accept, 0 refuse, 1 not-covered, 0 mismatch, 0 bad\n"

      reset_probe(dir)

      task_out =
        capture_task([
          "--jobs",
          "1",
          "--checker",
          checker,
          "--allow",
          allow
          | books
        ])

      assert task_out =~ "4 books: 3 accept, 0 refuse, 1 not-covered, 0 mismatch, 0 bad\n"
      assert max_seen(dir) == 1

      reset_probe(dir)

      task_two =
        capture_task([
          "--jobs",
          "2",
          "--checker",
          checker,
          "--allow",
          allow
          | books
        ])

      assert report_lines(task_two) == report_lines(task_out)
      assert max_seen(dir) >= 2
    after
      File.rm_rf!(dir)
    end
  end

  test "a failing checker is a bad row and the signature file is removed" do
    dir = Path.join(File.cwd!(), "tmp/muro-agree-bad-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    try do
      book = Path.join(dir, "one.muro")
      File.write!(book, "def id : run Nat := 0\n")
      allow = Path.join(dir, "allow.txt")
      File.write!(allow, "# none\n")
      log = Path.join(dir, "log")

      checker =
        install_checker(dir, """
        #!/bin/sh
        printf '%s\\n' "$1" >> #{shell_quote(log)}
        exit 1
        """)

      assert {:error, text} =
               quiet(fn ->
                 Agree.run(paths: [book], allow: allow, checker: checker, jobs: 2)
               end)

      assert text =~ "bad "
      assert text =~ "checker failed"
      assert text =~ "0 mismatch, 1 bad\n"
      [sig] = sigs_file(log)
      assert Path.basename(sig) =~ ~r/^muro-agree-#{System.pid()}-\d+\.sig$/
      refute File.exists?(sig)

      plain = Path.join(dir, "plain")
      File.write!(plain, "not a program\n")
      File.chmod!(plain, 0o644)

      assert {:error, refused} =
               quiet(fn ->
                 Agree.run(paths: [book], allow: allow, checker: plain, jobs: 2)
               end)

      assert refused =~ "bad "
      assert refused =~ "1 bad\n"
      refute refused =~ "\naccept "
    after
      File.rm_rf!(dir)
    end
  end

  test "a slow first book does not head-of-line block remaining books" do
    dir = Path.join(File.cwd!(), "tmp/muro-agree-hol-#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)

    try do
      [small, big, mid, _other] = sample_books(dir)
      allow = Path.join(dir, "allow.txt")
      File.write!(allow, "# none\n")
      done_file = Path.join(dir, "small_done")
      done_q = shell_quote(done_file)

      # Largest-first order starts `big` and `mid` first. `big` waits until
      # `small` finishes and touches `done_file`; with head-of-line blocking,
      # `small` could never start while `big` is still running.
      checker =
        install_checker(dir, """
        #!/bin/sh
        sig="$1"
        if grep -q '"b40"' "$sig"; then
          i=0
          while [ ! -f #{done_q} ] && [ "$i" -lt 40 ]; do
            sleep 0.05
            i=$((i + 1))
          done
          test -f #{done_q} || exit 7
        elif grep -q '"id"' "$sig"; then
          touch #{done_q}
        fi
        printf 'accept\\n'
        """)

      out = report!(paths: [small, big, mid], allow: allow, checker: checker, jobs: 2)
      assert File.exists?(done_file)

      accepts =
        out
        |> String.split("\n", trim: true)
        |> Enum.filter(&String.starts_with?(&1, "accept "))

      assert accepts == Enum.sort(accepts)
      assert out =~ "3 books: 3 accept, 0 refuse, 0 not-covered, 0 mismatch, 0 bad\n"
    after
      File.rm_rf!(dir)
    end
  end

  test "a worker exit is a bad row for that book" do
    {0, row} =
      Agree.stream_row({:exit, {{{:not_covered, "examples/a.muro", "session"}, 0}, :boom}})

    assert {:error, text} = Agree.gate([row], [])
    assert text =~ "bad examples/a.muro worker exited:"
    assert text =~ "0 mismatch, 1 bad\n"

    assert {1, {:ok_row, :kept}} = Agree.stream_row({:ok, {1, {:ok_row, :kept}}})
  end

  defp nat_def(n), do: %{name: "n", mode: :run, type: :nat, body: {:nat, n}}

  defp sample_books(dir) do
    small = "def id : run Π (x : Nat) → Nat := λ (x : Nat) → x\n"

    mid =
      Enum.map_join(1..8, "\n", fn i -> "def m#{i} : run Nat := #{i}" end) <> "\n"

    big =
      Enum.map_join(1..40, "\n", fn i -> "def b#{i} : run Nat := #{i}" end) <> "\n"

    books =
      for {name, body} <- [{"a_small.muro", small}, {"b_big.muro", big}, {"c_mid.muro", mid}] do
        path = Path.join(dir, name)
        File.write!(path, body)
        path
      end

    other = Path.join(dir, "d_other.muro")
    File.write!(other, "this is not a book\n")
    books ++ [other]
  end

  defp slow_checker(dir) do
    log = shell_quote(Path.join(dir, "log"))
    counts = shell_quote(Path.join(dir, "counts"))
    root = shell_quote(dir)

    install_checker(dir, """
    #!/bin/sh
    sig="$1"
    printf '%s\\n' "$sig" >> #{log}
    base=$(basename "$sig")
    touch #{root}/running-"$base"
    sleep 0.5
    n=$(find #{root} -name 'running-*' | wc -l | tr -d ' ')
    printf '%s\\n' "$n" >> #{counts}
    rm -f #{root}/running-"$base"
    test -f "$sig" || exit 4
    printf 'accept\\n'
    """)
  end

  defp install_checker(dir, body) do
    path = Path.join(dir, "checker")
    File.write!(path, body)
    File.chmod!(path, 0o755)
    path
  end

  defp shell_quote(path), do: "'" <> String.replace(path, "'", "'\\''") <> "'"

  defp reset_probe(dir) do
    File.rm(Path.join(dir, "log"))
    File.rm(Path.join(dir, "counts"))

    case File.ls(dir) do
      {:ok, names} ->
        for name <- names, String.starts_with?(name, "running-") do
          File.rm(Path.join(dir, name))
        end

      _ ->
        :ok
    end
  end

  defp max_seen(dir) do
    dir
    |> Path.join("counts")
    |> File.read!()
    |> String.split("\n", trim: true)
    |> Enum.map(&String.to_integer/1)
    |> Enum.max()
  end

  defp sigs(dir), do: sigs_file(Path.join(dir, "log"))

  defp sigs_file(log) do
    log
    |> File.read!()
    |> String.split("\n", trim: true)
  end

  defp report_lines(text) do
    text
    |> String.split("\n")
    |> Enum.filter(fn line ->
      String.starts_with?(line, "accept ") or String.starts_with?(line, "not-covered ") or
        String.contains?(line, " books:")
    end)
  end

  defp report!(opts) do
    case quiet(fn -> Agree.run(opts) end) do
      {:ok, text} -> text
      {:error, text} -> flunk(text)
    end
  end

  defp quiet(fun) do
    parent = self()

    capture_io(:stderr, fn ->
      send(parent, {:quiet, fun.()})
    end)

    assert_received {:quiet, result}
    result
  end

  defp capture_task(args) do
    parent = self()

    stdout =
      capture_io(fn ->
        capture_io(:stderr, fn ->
          send(parent, {:task, Mix.Tasks.Muro.Agree.run(args)})
        end)
      end)

    assert_received {:task, :ok}
    stdout
  end
end
