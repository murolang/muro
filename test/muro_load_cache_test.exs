defmodule Muro.LoadCacheTest do
  use ExUnit.Case, async: false

  # The hook is one persistent term for the whole VM. The flag keeps
  # another process's check out of this count. These tests run alone.

  test "a diamond checks the shared file once" do
    dir = tmp()
    write(dir, "d.muro", "def d : run Nat := 0\n")
    write(dir, "b.muro", "import \"d.muro\"\ndef b : run Nat := d\n")
    write(dir, "c.muro", "import \"d.muro\"\ndef c : run Nat := d\n")

    write(dir, "a.muro", """
    import "b.muro"
    import "c.muro"
    def a : run Nat := plus b c
    """)

    {n, result} = count_checks(fn -> Muro.Load.file(Path.join(dir, "a.muro")) end)
    assert {:ok, book} = result
    assert Enum.count(book, &(&1.name == "d")) == 1
    # d, b, c, then a. A second check of d would make five.
    assert n == 4
  end

  test "an importer checks the imported definitions again in its own scope" do
    dir = tmp()
    write(dir, "d.muro", "def d : run Nat := 0\n")
    write(dir, "a.muro", "import \"d.muro\"\ndef a : run Nat := d\n")

    {n, result} = count_named("d", fn -> Muro.Load.file(Path.join(dir, "a.muro")) end)
    assert {:ok, _} = result
    # Once in d.muro's own check, once in the joined book of a.muro.
    assert n == 2
  end

  test "an importer that redefines a prelude name the imported file uses is refused" do
    dir = tmp()
    write(dir, "d.muro", "def use_plus : run Nat := plus 0 0\n")

    write(dir, "a.muro", """
    import "d.muro"
    def plus : run Π (n : Nat) → Π (m : Nat) → Unit := λ (n : Nat) → λ (m : Nat) → tt
    def a : run Unit := plus 0 0
    """)

    assert {:ok, _} = Muro.Load.file(Path.join(dir, "d.muro"))
    assert {:error, msg} = Muro.Load.file(Path.join(dir, "a.muro"))
    assert msg =~ "cannot convert"

    # The same book written as one file is refused the same way.
    one = """
    def use_plus : run Nat := plus 0 0
    def plus : run Π (n : Nat) → Π (m : Nat) → Unit := λ (n : Nat) → λ (m : Nat) → tt
    def a : run Unit := plus 0 0
    """

    write(dir, "one.muro", one)
    assert {:error, one_msg} = Muro.Load.file(Path.join(dir, "one.muro"))
    assert one_msg =~ "cannot convert"
  end

  test "a redefinition that arrives through a second import level is refused" do
    dir = tmp()
    write(dir, "d.muro", "def use_plus : run Nat := plus 0 0\n")

    write(dir, "e.muro", """
    def plus : run Π (n : Nat) → Π (m : Nat) → Unit := λ (n : Nat) → λ (m : Nat) → tt
    """)

    write(dir, "mid.muro", """
    import "d.muro"
    def mid : run Nat := use_plus
    """)

    write(dir, "a.muro", """
    import "mid.muro"
    import "e.muro"
    def a : run Unit := plus 0 0
    """)

    assert {:ok, _} = Muro.Load.file(Path.join(dir, "mid.muro"))
    assert {:error, msg} = Muro.Load.file(Path.join(dir, "a.muro"))
    assert msg =~ "cannot convert"
  end

  test "a param book is checked when its params are supplied" do
    dir = tmp()

    write(dir, "p.muro", """
    param n : run Nat
    def bump : run Nat := suc n
    """)

    {n, {:error, msg}} = count_checks(fn -> Muro.Load.file(Path.join(dir, "p.muro")) end)
    assert n == 0
    assert msg =~ "param n is supplied by a file that imports this one"

    write(dir, "use.muro", """
    import "p.muro"
    def n : run Nat := 0
    def use : run Nat := bump
    """)

    {n, result} = count_checks(fn -> Muro.Load.file(Path.join(dir, "use.muro")) end)
    assert {:ok, book} = result
    assert Enum.any?(book, &(&1.name == "bump"))
    assert n == 1

    write(dir, "bad.muro", """
    import "p.muro"
    def n : spec Type := Nat
    """)

    {n, {:error, msg}} = count_checks(fn -> Muro.Load.file(Path.join(dir, "bad.muro")) end)
    assert n == 0
    assert msg =~ "n is spec; the param it supplies is run"
  end

  test "a refused import is reported on its own" do
    dir = tmp()
    write(dir, "bad.muro", "def bad : run Nat := true\n")
    write(dir, "use.muro", "import \"bad.muro\"\ndef also : run Bool := 0\n")

    {n, {:error, msg}} = count_checks(fn -> Muro.Load.file(Path.join(dir, "use.muro")) end)
    assert n == 1
    assert msg =~ "bad.muro"
    refute msg =~ "also"
    refute msg =~ "use.muro"
  end

  test "a changed file is checked again" do
    dir = tmp()
    path = Path.join(dir, "a.muro")
    write(dir, "a.muro", "def a : run Nat := 0\n")
    {n, result} = count_checks(fn -> Muro.Load.file(path) end)
    assert {:ok, _} = result
    assert n == 1

    write(dir, "a.muro", "def a : run Nat := suc 0\n")
    {n, result} = count_checks(fn -> Muro.Load.file(path) end)
    assert {:ok, book} = result
    assert n == 1
    assert Enum.any?(book, &(&1.name == "a"))
  end

  test "a different fuel is not the same check" do
    dir = tmp()
    path = Path.join(dir, "a.muro")
    write(dir, "a.muro", "def a : run Nat := 0\n")

    {n, result} = count_checks(fn -> Muro.Load.file(path, fuel: 20) end)
    assert {:ok, _} = result
    assert n == 1

    {n, result} = count_checks(fn -> Muro.Load.file(path, fuel: 40) end)
    assert {:ok, _} = result
    assert n == 1
  end

  # A param book is checked against the supplier that imports it.
  # good supplies `n : Nat`, bad supplies `n : Unit` with the same mode.
  # Whichever order the root imports them, the bad supply must be
  # refused with the convert error, as it is when bad is loaded alone.
  test "a good supply does not hide a later bad supply of the same param" do
    dir = tmp()

    write(dir, "p.muro", """
    param n : run Nat
    def bump : run Nat := suc n
    """)

    write(dir, "good.muro", """
    import "p.muro"
    def n : run Nat := 0
    """)

    write(dir, "bad.muro", """
    import "p.muro"
    def n : run Unit := tt
    """)

    write(dir, "root.muro", """
    import "good.muro"
    import "bad.muro"
    """)

    write(dir, "root2.muro", """
    import "bad.muro"
    import "good.muro"
    """)

    # good, then a book one import further out, then bad.
    write(dir, "mid.muro", """
    import "good.muro"
    def m : run Nat := bump
    """)

    write(dir, "top.muro", """
    import "mid.muro"
    import "bad.muro"
    """)

    {:error, alone} = Muro.Load.file(Path.join(dir, "bad.muro"))
    assert alone =~ "cannot convert Unit"
    refute alone =~ "duplicate name"

    for root <- ["root.muro", "root2.muro", "top.muro"] do
      assert {:error, msg} = Muro.Load.file(Path.join(dir, root)), root
      assert msg == alone, root
    end
  end

  test "a param book is checked where it is supplied, and the supplier once" do
    dir = tmp()

    write(dir, "p.muro", """
    param n : run Nat
    def bump : run Nat := suc n
    """)

    write(dir, "good.muro", """
    import "p.muro"
    def n : run Nat := 0
    """)

    write(dir, "a.muro", """
    import "good.muro"
    import "good.muro"
    def a : run Nat := bump
    """)

    {n, result} = count_checks(fn -> Muro.Load.file(Path.join(dir, "a.muro")) end)
    assert {:ok, _} = result
    # good (with p supplied) is checked once for both imports, then a.
    assert n == 2
  end

  # The key is private to one load, and one load passes one fuel and one
  # judge flag, so these compare the key itself.
  test "the cache key separates fuel, judge, params mode, bytes, and path" do
    base = Muro.Load.cache_key("/x/a.muro", "def a : run Nat := 0\n", [])

    refute Muro.Load.cache_key("/x/a.muro", "def a : run Nat := 0\n", fuel: 20) ==
             Muro.Load.cache_key("/x/a.muro", "def a : run Nat := 0\n", fuel: 40)

    refute Muro.Load.cache_key("/x/a.muro", "def a : run Nat := 0\n", judge: false) == base
    refute Muro.Load.cache_key("/x/a.muro", "def a : run Nat := 0\n", params: :open) == base
    refute Muro.Load.cache_key("/x/a.muro", "def a : run Nat := 1\n", []) == base
    refute Muro.Load.cache_key("/x/b.muro", "def a : run Nat := 0\n", []) == base
    assert Muro.Load.cache_key("/x/a.muro", "def a : run Nat := 0\n", []) == base
  end

  test "a diamond joins imports in declaration order and checks the shared file once" do
    dir = tmp()
    write(dir, "d.muro", "def d : run Nat := 0\n")
    write(dir, "b.muro", "import \"d.muro\"\ndef b : run Nat := d\n")
    write(dir, "c.muro", "import \"d.muro\"\ndef c : run Nat := d\n")

    write(dir, "a.muro", """
    import "b.muro"
    import "c.muro"
    def a : run Nat := plus b c
    """)

    {n, result} = count_checks(fn -> Muro.Load.file(Path.join(dir, "a.muro")) end)
    assert {:ok, book} = result
    assert Enum.map(book, & &1.name) == ["a", "b", "d", "c"]
    assert Enum.count(book, &(&1.name == "d")) == 1
    assert n == 4
  end

  test "a cycle between two imports is the ordered walk" do
    dir = tmp()

    write(dir, "a.muro", """
    import "b.muro"
    def a : run Nat := 0
    """)

    write(dir, "b.muro", """
    import "a.muro"
    def b : run Nat := 0
    """)

    write(dir, "root.muro", """
    import "a.muro"
    import "b.muro"
    def root : run Nat := 0
    """)

    assert {:error, msg} = Muro.Load.file(Path.join(dir, "root.muro"))
    assert cycle_files(msg) == ["root.muro", "a.muro", "b.muro", "a.muro"]

    assert {:error, chain} = Muro.Load.file(Path.join(dir, "a.muro"))
    assert cycle_files(chain) == ["a.muro", "b.muro", "a.muro"]
  end

  test "a third sibling that reaches a cycle between two siblings gets the ordered error" do
    dir = tmp()

    write(dir, "a.muro", """
    import "b.muro"
    def a : run Nat := 0
    """)

    write(dir, "b.muro", """
    import "a.muro"
    def b : run Nat := 0
    """)

    write(dir, "c.muro", """
    import "a.muro"
    def c : run Nat := 0
    """)

    for order <- [["a", "b", "c"], ["c", "a", "b"], ["a", "c", "b"], ["c", "b", "a"]] do
      name = "root_" <> Enum.join(order, "_") <> ".muro"
      imports = Enum.map_join(order, "", &"import \"#{&1}.muro\"\n")
      write(dir, name, imports <> "def root : run Nat := 0\n")

      results = for _ <- 1..5, do: Muro.Load.file(Path.join(dir, name))
      assert Enum.all?(results, &match?({:error, _}, &1))
      assert results |> Enum.uniq() |> length() == 1
      [{:error, msg}] = Enum.uniq(results)
      assert hd(cycle_files(msg)) == name
      assert List.last(cycle_files(msg)) in ["a.muro", "b.muro"]
    end
  end

  test "a file imported twice beside another import is checked once and joined once" do
    dir = tmp()
    write(dir, "x.muro", "def x : run Nat := 0\n")
    write(dir, "y.muro", "def y : run Nat := 1\n")

    write(dir, "a.muro", """
    import "x.muro"
    import "x.muro"
    import "y.muro"
    def a : run Nat := plus x y
    """)

    write(dir, "b.muro", """
    import "x.muro"
    import "y.muro"
    def b : run Nat := plus x y
    """)

    {n, result} = count_checks(fn -> Muro.Load.file(Path.join(dir, "a.muro")) end)
    assert {:ok, book} = result
    assert Enum.count(book, &(&1.name == "x")) == 1
    # x, y, then a. The second import of x takes the checked book.
    assert n == 3

    assert {:ok, once} = Muro.Load.file(Path.join(dir, "b.muro"))
    assert Enum.sort(Enum.map(book, & &1.name)) == ["a", "x", "y"]
    assert Enum.sort(Enum.map(once, & &1.name)) == ["b", "x", "y"]
  end

  test "two failing imports report the earlier one" do
    dir = tmp()
    write(dir, "bad1.muro", "def bad1 : run Nat := true\n")
    write(dir, "bad2.muro", "def bad2 : run Bool := 0\n")

    write(dir, "root.muro", """
    import "bad1.muro"
    import "bad2.muro"
    def z : run Nat := 0
    """)

    write(dir, "flip.muro", """
    import "bad2.muro"
    import "bad1.muro"
    def z : run Nat := 0
    """)

    assert {:error, msg} = Muro.Load.file(Path.join(dir, "root.muro"))
    assert msg =~ "bad1.muro"
    refute msg =~ "bad2"
    assert Muro.Load.file(Path.join(dir, "root.muro")) == {:error, msg}

    assert {:error, flipped} = Muro.Load.file(Path.join(dir, "flip.muro"))
    assert flipped =~ "bad2.muro"
    refute flipped =~ "bad1"
    assert Muro.Load.file(Path.join(dir, "flip.muro")) == {:error, flipped}
  end

  test "a load parses the prelude once" do
    dir = tmp()
    write(dir, "b.muro", "def b : run Nat := 0\n")
    write(dir, "c.muro", "def c : run Nat := 1\n")

    write(dir, "a.muro", """
    import "b.muro"
    import "c.muro"
    def a : run Nat := plus b c
    """)

    Muro.Prelude.forget_book()
    :erlang.trace_pattern({Muro.Parser, :parse, 1}, true, [:local])
    :erlang.trace(:new, true, [:call])
    :erlang.trace(self(), true, [:call])

    try do
      assert {:ok, _} = Muro.Load.file(Path.join(dir, "a.muro"))
      assert count_parses(Muro.Prelude.source(), 0) == 1
    after
      :erlang.trace(self(), false, [:call])
      :erlang.trace(:new, false, [:call])
      :erlang.trace_pattern({Muro.Parser, :parse, 1}, false, [:local])
      flush_mail()
    end

    assert Muro.Prelude.book() == Muro.Prelude.book()
    assert {:ok, parsed} = Muro.Parser.parse(Muro.Prelude.source())
    assert parsed == Muro.Prelude.book()
  end

  test "an embedded std book is parsed once across loads and matches Parser.parse" do
    dir = tmp()
    write(dir, "a.muro", "import \"std:bool.muro\"\ndef a : run Bool := not true\n")
    write(dir, "b.muro", "import \"std:bool.muro\"\ndef b : run Bool := not false\n")

    {:ok, bool_src} = Muro.Std.source("bool.muro")
    Muro.Std.forget_books()
    :erlang.trace_pattern({Muro.Parser, :parse, 1}, true, [:local])
    :erlang.trace(:new, true, [:call])
    :erlang.trace(self(), true, [:call])

    try do
      assert {:ok, _} =
               Task.async(fn -> Muro.Load.file(Path.join(dir, "a.muro")) end) |> Task.await()

      assert {:ok, _} =
               Task.async(fn -> Muro.Load.file(Path.join(dir, "b.muro")) end) |> Task.await()

      assert count_parses(bool_src, 0) == 1
    after
      :erlang.trace(self(), false, [:call])
      :erlang.trace(:new, false, [:call])
      :erlang.trace_pattern({Muro.Parser, :parse, 1}, false, [:local])
      flush_mail()
    end

    assert {:ok, cached} = Muro.Std.book("bool.muro")
    assert {:ok, parsed} = Muro.Parser.parse(bool_src)
    assert cached == parsed
    assert Muro.Std.book("nope.muro") == :error
  end

  defp count_parses(src, n) do
    receive do
      {:trace, _pid, :call, {Muro.Parser, :parse, [^src]}} ->
        count_parses(src, n + 1)

      _other ->
        count_parses(src, n)
    after
      50 -> n
    end
  end

  defp flush_mail do
    receive do
      _ -> flush_mail()
    after
      0 -> :ok
    end
  end

  defp cycle_files(msg) do
    "import cycle\n" <> rest = msg

    rest
    |> String.split("\n", trim: true)
    |> Enum.map(&Path.basename/1)
  end

  defp count_checks(fun) do
    parent = self()

    :ok =
      Muro.Check.check_hook(fn ->
        if Process.get(:muro_load_watch), do: send(parent, :checked)
      end)

    Process.put(:muro_load_watch, true)

    try do
      result = fun.()
      {drain_checks(0), result}
    after
      Muro.Check.check_hook(nil)
      Process.delete(:muro_load_watch)
    end
  end

  defp drain_checks(n) do
    receive do
      :checked -> drain_checks(n + 1)
    after
      0 -> n
    end
  end

  # Counts `check_def` calls whose definition name is `name`. The call
  # runs on a task, so the count is the trace of processes this load starts.
  defp count_named(name, fun) do
    :erlang.trace_pattern({Muro.Check, :check_def, 3}, true, [:local])
    :erlang.trace(:new, true, [:call])

    try do
      result = fun.()
      {drain_named(name, 0), result}
    after
      :erlang.trace(:new, false, [:call])
      :erlang.trace_pattern({Muro.Check, :check_def, 3}, false, [:local])
    end
  end

  defp drain_named(name, n) do
    receive do
      {:trace, _pid, :call, {Muro.Check, :check_def, [_book, %{name: ^name}, _fuel]}} ->
        drain_named(name, n + 1)

      {:trace, _pid, :call, _mfa} ->
        drain_named(name, n)
    after
      50 -> n
    end
  end

  defp write(dir, name, src), do: File.write!(Path.join(dir, name), src)

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_load_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
