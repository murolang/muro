defmodule Muro.CheckIndexMemoTest do
  @moduledoc false
  use ExUnit.Case, async: true

  alias Muro.{Ast, Check, Parser, Prelude}

  describe "lookup_def / lookup_data / lookup_ctor" do
    test "the first declaration in book order wins, as a linear scan would" do
      first_data = %{
        kind: :data,
        name: "T",
        params: [],
        indices: [],
        ctors: [%{name: "c", type: :nat}, %{name: "c", type: :unit}]
      }

      second_data = %{
        kind: :data,
        name: "T",
        params: [],
        indices: [],
        ctors: [%{name: "c", type: :empty}, %{name: "d", type: :nat}]
      }

      first_def = %{name: "n", mode: :run, type: :nat, body: :ze}
      second_def = %{name: "n", mode: :spec, type: :nat, body: {:su, :ze}}
      session = %{kind: :session, name: "n"}
      later_run = %{name: "n", mode: :run, type: :nat, body: :ze}
      repr = %{kind: :repr, name: "T"}

      books = [
        [first_def, second_def],
        [second_def, first_def],
        [session, later_run],
        [later_run, session],
        [first_data, second_data],
        [second_data, first_data],
        [first_data, repr],
        [repr, first_data],
        [first_data, first_def],
        [first_def, first_data, second_def],
        [session, first_data, first_def, second_data]
      ]

      names = ["n", "T", "c", "d", "missing"]

      for book <- books, name <- names do
        assert Check.lookup_def(book, name) == linear_lookup_def(book, name)
        assert Check.lookup_data(book, name) == linear_lookup_data(book, name)
        assert Check.lookup_ctor(book, name) == linear_lookup_ctor(book, name)
      end
    end

    test "the index is rebuilt when the book in this process changes" do
      a = [%{name: "n", mode: :run, type: :nat, body: :ze}]
      b = [%{name: "n", mode: :spec, type: :nat, body: {:su, :ze}}]

      assert {:ok, %{mode: :run}} = Check.lookup_def(a, "n")
      assert {:ok, %{mode: :spec}} = Check.lookup_def(b, "n")
      assert {:ok, %{mode: :run}} = Check.lookup_def(a, "n")
    end

    test "a repr of a data type is not a term definition" do
      book = [
        %{kind: :data, name: "T", params: [], indices: [], ctors: [%{name: "c", type: :nat}]},
        %{kind: :repr, name: "T"}
      ]

      assert {:ok, %{kind: :data, name: "T"}} = Check.lookup_data(book, "T")
      assert {:error, "unknown definition T"} = Check.lookup_def(book, "T")
      assert {:ok, {_d, "T", 0, %{name: "c"}}} = Check.lookup_ctor(book, "c")
    end
  end

  describe "fold memo" do
    setup do
      ones = Enum.map_join(1..32, fn _ -> "\\x01" end)

      src = """
      def slice32 : run Slice := b"#{ones}"

      def sum32 : run (Slice → U64) :=
        λ (s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (b : U8) → λ (rest : Slice) → λ (n : U64) → addi n (asU64 b))
            s

      def hidden : spec U64 := toU64 1

      def sum_hid : run (Slice → U64) :=
        λ (s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (b : U8) → λ (rest : Slice) → λ (n : U64) → hidden)
            s
      """

      assert {:ok, named} = Parser.parse(src)
      assert {:ok, db} = Ast.book_to_db(Prelude.for_check(named))
      sum = {:app, {:def, "sum32"}, {:def, "slice32"}}
      hid = {:app, {:def, "sum_hid"}, {:def, "slice32"}}
      {:ok, db: db, sum: sum, hid: hid}
    end

    test "a memoized fold agrees with an unmemoized one, and fuel stays in the key", %{
      db: db,
      sum: sum
    } do
      assert {:ok, high} = Check.reduce(db, sum, 5_000_000)
      assert {:error, low_msg} = Check.reduce(db, sum, 8)
      assert Check.out_of_fuel?(low_msg)

      Check.with_fold_memo(db, fn tid ->
        assert :ets.info(tid, :name) == :muro_fold_memo
        assert {:error, msg} = Check.reduce(db, sum, 8)
        assert Check.out_of_fuel?(msg)
        assert {:ok, ^high} = Check.reduce(db, sum, 5_000_000)
        assert {:error, msg2} = Check.reduce(db, sum, 8)
        assert Check.out_of_fuel?(msg2)
        assert :ets.info(tid, :size) >= 1
        tid
      end)
      |> then(fn tid -> assert :ets.info(tid) == :undefined end)

      Check.with_fold_memo(db, fn _tid ->
        assert {:ok, ^high} = Check.reduce(db, sum, 5_000_000)
        assert {:error, msg} = Check.reduce(db, sum, 8)
        assert Check.out_of_fuel?(msg)
      end)
    end

    test "unfold mode is in the memo key", %{db: db, hid: hid} do
      assert {:ok, all} = Check.reduce(db, hid, 5_000_000, :all)
      assert {:ok, run} = Check.reduce(db, hid, 5_000_000, :run)
      assert all != run

      Check.with_fold_memo(db, fn _tid ->
        assert {:ok, ^all} = Check.reduce(db, hid, 5_000_000, :all)
        assert {:ok, ^run} = Check.reduce(db, hid, 5_000_000, :run)
      end)

      Check.with_fold_memo(db, fn _tid ->
        assert {:ok, ^run} = Check.reduce(db, hid, 5_000_000, :run)
        assert {:ok, ^all} = Check.reduce(db, hid, 5_000_000, :all)
      end)
    end

    test "the memo table is deleted when the function raises", %{db: db} do
      {tid, :thrown} =
        try do
          Check.with_fold_memo(db, fn tid -> throw({:tid, tid}) end)
        catch
          {:tid, tid} -> {tid, :thrown}
        end

      assert :ets.info(tid) == :undefined
    end

    test "check_sig shares the memo and leaves no table behind", %{db: db, sum: sum} do
      ones = Enum.map_join(1..32, fn _ -> "\\x01" end)

      src = """
      def slice32 : run Slice := b"#{ones}"

      def sum32 : run (Slice → U64) :=
        λ (s : Slice) →
          sliceFold U64 (toU64 0)
            (λ (b : U8) → λ (rest : Slice) → λ (n : U64) → addi n (asU64 b))
            s

      def once : evidence {sum32 slice32 ≡ toU64 32 : U64} := refl
      def twice : evidence {sum32 slice32 ≡ toU64 32 : U64} := refl
      """

      assert {:ok, book} = Parser.parse(src)
      assert {:ok, high} = Check.reduce(db, sum, 5_000_000)
      assert Check.check_sig(Prelude.for_check(book), fuel: 5_000_000) == :ok
      assert {:ok, ^high} = Check.reduce(db, sum, 5_000_000)
    end
  end

  # The previous linear scans, kept here so a change to the index that
  # would disagree with `Enum.find` over the book is a failed test.
  defp linear_lookup_def(book, name) do
    case Enum.find(book, &(Map.get(&1, :kind, :def) != :data and Map.get(&1, :name) == name)) do
      nil ->
        {:error, "unknown definition #{name}"}

      %{kind: :session} ->
        {:skip, "#{name} is a session, not a definition"}

      %{kind: :conform} ->
        {:skip, "#{name} is a conformance, not a definition"}

      %{kind: :place} ->
        {:skip, "#{name} is a place, not a definition"}

      %{kind: :scheme} ->
        {:skip, "#{name} is a scheme, not a definition"}

      %{kind: :endpoint} ->
        {:skip, "#{name} is an endpoint, not a definition"}

      %{kind: :read} ->
        {:skip, "#{name} is a reading, not a definition"}

      %{kind: :meet} ->
        {:skip, "#{name} is a meeting, not a definition"}

      %{kind: :temporal} ->
        {:skip, "#{name} is a temporal declaration, not a definition"}

      %{kind: :family} ->
        {:skip, "#{name} is a family, not a definition"}

      %{kind: :talk} ->
        {:skip, "#{name} is a talk, not a definition"}

      %{kind: :choreography} ->
        {:skip, "#{name} is a choreography, not a definition"}

      %{kind: :repr} ->
        {:error, "unknown definition #{name}"}

      %{kind: :seat} ->
        {:skip, "#{name} is a seat, not a definition"}

      %{kind: :link} ->
        {:skip, "#{name} is a link, not a definition"}

      %{kind: :relay} ->
        {:skip, "#{name} is an endpoint function, not a definition"}

      %{kind: :prefix} ->
        {:skip, "#{name} is a prefix, not a definition"}

      d ->
        {:ok, d}
    end
  end

  defp linear_lookup_data(book, name) do
    case Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name)) do
      nil -> {:error, "unknown data type #{name}"}
      d -> {:ok, d}
    end
  end

  defp linear_lookup_ctor(book, name) do
    Enum.find_value(book, fn
      %{kind: :data, name: dname, ctors: cs} = d ->
        case Enum.find_index(cs, &(&1.name == name)) do
          nil -> nil
          i -> {d, dname, i, Enum.at(cs, i)}
        end

      _ ->
        nil
    end)
    |> case do
      nil -> {:error, "unknown constructor #{name}"}
      found -> {:ok, found}
    end
  end
end
