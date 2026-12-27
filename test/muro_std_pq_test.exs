defmodule Muro.StdPqTest do
  use ExUnit.Case, async: true

  test "std:pq.muro checks on disk with no axioms and all definitions proved" do
    assert Muro.check_file("lib/muro/std/pq.muro") == :ok
    assert Muro.Check.axiom_lines() == []

    assert {:ok, book} = Muro.Load.file("lib/muro/std/pq.muro")
    names = Enum.map(book, & &1.name)

    for required <- ~w(
          Entry PQ Perm
          entryKey entryVal empty isEmpty merge insert findMin deleteMin popMin size toList
          PQInv AllGe ForestInv FindMinMin DeleteMinPerm InsertDeleteMinPerm PopMinSpec
          empty-inv merge-inv insert-inv deleteMin-inv
          findMin-min findMin-le findMin-insert-le findMin-le-deleteMin
          perm-refl perm-sym perm-elem perm-length perm-countKey
          merge-perm insert-perm deleteMin-perm insert-deleteMin-perm insert-deleteMin-countKey
          popMin-spec size-toList insert-size merge-size deleteMin-size insert-deleteMin-size
          isEmpty-empty isEmpty-insert isEmpty-spec
        ) do
      assert required in names, "missing expected declaration #{required}"
    end
  end

  test "std:pq.muro imports cleanly and supports sorting and keyed-payload reuse" do
    dir = tmp()
    path = Path.join(dir, "pq_clients.muro")

    File.write!(path, """
    import "std:pq.muro"

    -- Push all keys into a PQ Unit and drain them in sorted order.
    def pushAll : run Π (xs : List Nat) → Π (q : PQ Unit) → PQ Unit :=
      λ (xs : List Nat) → λ (q : PQ Unit) →
        match xs motive (λ _ → PQ Unit)
          | nil => q
          | cons k rest => pushAll rest (insert Unit k tt q)

    def drainKeys : run Π (fuel : Nat) → Π (q : PQ Unit) → List Nat :=
      λ (fuel : Nat) → λ (q : PQ Unit) →
        match fuel motive (λ _ → List Nat)
          | 0 => nil
          | suc n =>
              (match (popMin Unit q) motive (λ _ → List Nat)
                | nothing => nil
                | just p =>
                    let (e, rest) = p in
                    cons (entryKey Unit e) (drainKeys n rest))

    def pqSort : run Π (+xs : List Nat) → List Nat :=
      λ (+xs : List Nat) →
        drainKeys (length Nat xs) (pushAll xs (empty Unit))

    def pqSort-empty : evidence {pqSort nil ≡ nil : List Nat} := refl

    def pqSort-dups : evidence
      {pqSort (cons 3 (cons 1 (cons 2 (cons 1 (cons 0 (cons 2 nil))))))
       ≡ cons 0 (cons 1 (cons 1 (cons 2 (cons 2 (cons 3 nil))))) : List Nat} := refl

    -- Push preserves PQInv for any list of keys.
    def pushAll-inv : evidence Π (xs : List Nat) → Π (q : PQ Unit) →
                               Π (_ : PQInv Unit q) → PQInv Unit (pushAll xs q) :=
      λ (xs : List Nat) →
        match xs motive (λ (ws : List Nat) → Π (q : PQ Unit) → Π (_ : PQInv Unit q) → PQInv Unit (pushAll ws q))
          | nil => λ (q : PQ Unit) → λ (iq : PQInv Unit q) → iq
          | cons k rest => λ (q : PQ Unit) → λ (iq : PQInv Unit q) →
              pushAll-inv rest (insert Unit k tt q) (insert-inv Unit k tt q iq)

    -- Dijkstra-style frontier with (dist, vertex) entries and duplicate priorities.
    def frontier : run PQ Nat :=
      merge Nat
        (insert Nat 4 101 (insert Nat 1 102 (empty Nat)))
        (insert Nat 1 103 (insert Nat 2 104 (empty Nat)))

    def frontier-inv : evidence PQInv Nat frontier :=
      merge-inv Nat
        (insert Nat 4 101 (insert Nat 1 102 (empty Nat)))
        (insert Nat 1 103 (insert Nat 2 104 (empty Nat)))
        (insert-inv Nat 4 101 (insert Nat 1 102 (empty Nat))
          (insert-inv Nat 1 102 (empty Nat) (empty-inv Nat)))
        (insert-inv Nat 1 103 (insert Nat 2 104 (empty Nat))
          (insert-inv Nat 2 104 (empty Nat) (empty-inv Nat)))

    -- Downstream proof citing findMin-min, findMin-le-deleteMin, and insert-deleteMin-perm.
    def use-findMin-min : evidence FindMinMin Nat frontier (findMin Nat frontier) :=
      findMin-min Nat frontier frontier-inv

    def use-insert-deleteMin : evidence
      Π (+k : Nat) → Π (v : Nat) → Π (q : PQ Nat) → Π (_ : PQInv Nat q) →
      InsertDeleteMinPerm Nat k v q (findMin Nat (insert Nat k v q)) :=
      λ (+k : Nat) → λ (v : Nat) → λ (q : PQ Nat) → λ (iq : PQInv Nat q) →
        insert-deleteMin-perm Nat k v q iq

    def use-remaining-ge : evidence
      Π (q : PQ Nat) → Π (m : Entry Nat) → Π (e : Entry Nat) →
      Π (_ : PQInv Nat q) →
      Π (_ : {findMin Nat q ≡ just m : Maybe (Entry Nat)}) →
      Π (_ : Elem (Entry Nat) e (toList Nat (deleteMin Nat q))) →
      Le (entryKey Nat m) (entryKey Nat e) :=
      λ (q : PQ Nat) → λ (m : Entry Nat) → λ (e : Entry Nat) →
      λ (iq : PQInv Nat q) → λ (eq : {findMin Nat q ≡ just m : Maybe (Entry Nat)}) →
      λ (el : Elem (Entry Nat) e (toList Nat (deleteMin Nat q))) →
        findMin-le-deleteMin Nat q m e iq eq el

    def use-popMin : evidence PopMinSpec Nat frontier (popMin Nat frontier) :=
      popMin-spec Nat frontier frontier-inv

    def use-countKey : evidence
      Π (+x : Nat) → Π (+k : Nat) → Π (v : Nat) → Π (q : PQ Nat) → Π (_ : PQInv Nat q) →
      InsertDeleteMinCount Nat x k v q (findMin Nat (insert Nat k v q)) :=
      λ (+x : Nat) → λ (+k : Nat) → λ (v : Nat) → λ (q : PQ Nat) → λ (iq : PQInv Nat q) →
        insert-deleteMin-countKey Nat x k v q iq
    """)

    assert Muro.check_file(path) == :ok
    assert {:ok, book} = Muro.Load.file(path)
    assert Enum.count(book, &(&1.name == "List")) == 1
    assert Enum.count(book, &(&1.name == "Ordering")) == 1
    assert Enum.count(book, &(&1.name == "PQ")) == 1
  end

  test "emitted Elixir evaluates empty, insert, findMin, deleteMin, popMin, and merge with duplicates" do
    mod = Module.concat(Muro.StdPqEval, "N#{System.unique_integer([:positive])}")
    assert {:ok, src} = Muro.emit_file("lib/muro/std/pq.muro", mod)

    # Spec and evidence stay out of emitted code.
    refute src =~ "def pqinv"
    refute src =~ "def perm"
    refute src =~ "findMin_min"
    refute src =~ "insert_deleteMin_perm"

    [{^mod, _bin}] = Code.compile_string(src)

    empty = apply(mod, :empty, [])
    assert apply(mod, :isEmpty, [empty]) == true
    assert apply(mod, :findMin, [empty]) == :nothing
    assert apply(mod, :deleteMin, [empty]) == empty
    assert apply(mod, :popMin, [empty]) == :nothing
    assert apply(mod, :size, [empty]) == 0
    assert apply(mod, :toList, [empty]) == nil

    # Single element
    q1 = apply(mod, :insert, [7, :v7, empty])
    assert apply(mod, :isEmpty, [q1]) == false
    assert apply(mod, :size, [q1]) == 1
    assert apply(mod, :findMin, [q1]) == {:just, {:entry, 7, :v7}}
    assert apply(mod, :deleteMin, [q1]) == empty
    assert apply(mod, :popMin, [q1]) == {:just, {{:entry, 7, :v7}, empty}}

    # Duplicates, out-of-order inserts, and distinct payloads
    pairs = [
      {5, :a},
      {2, :b},
      {8, :c},
      {2, :d},
      {1, :e},
      {5, :f},
      {0, :g},
      {3, :h},
      {1, :i},
      {4, :j}
    ]

    q = Enum.reduce(pairs, empty, fn {k, v}, acc -> apply(mod, :insert, [k, v, acc]) end)
    assert apply(mod, :size, [q]) == length(pairs)

    drained_find_delete = drain_find_delete(mod, q)
    drained_pop = drain_pop(mod, q)

    assert drained_find_delete == drained_pop
    assert Enum.map(drained_find_delete, &elem(&1, 0)) == [0, 1, 1, 2, 2, 3, 4, 5, 5, 8]
    assert Enum.sort(drained_find_delete) == Enum.sort(pairs)

    # Merging two queues with overlapping duplicate keys
    left_pairs = [{4, :l1}, {1, :l2}, {3, :l3}, {1, :l4}]
    right_pairs = [{2, :r1}, {1, :r2}, {5, :r3}, {3, :r4}]

    ql = Enum.reduce(left_pairs, empty, fn {k, v}, acc -> apply(mod, :insert, [k, v, acc]) end)
    qr = Enum.reduce(right_pairs, empty, fn {k, v}, acc -> apply(mod, :insert, [k, v, acc]) end)
    qm = apply(mod, :merge, [ql, qr])

    assert apply(mod, :size, [qm]) == length(left_pairs) + length(right_pairs)
    drained_merged = drain_pop(mod, qm)
    assert Enum.map(drained_merged, &elem(&1, 0)) == [1, 1, 1, 2, 3, 3, 4, 5]
    assert Enum.sort(drained_merged) == Enum.sort(left_pairs ++ right_pairs)

    # insert followed by deleteMin on every intermediate queue preserves multiset + {k} - {min}
    q_extra = apply(mod, :insert, [2, :extra, qm])
    {:just, {:entry, mk, mv}} = apply(mod, :findMin, [q_extra])
    q_after = apply(mod, :deleteMin, [q_extra])
    assert apply(mod, :size, [q_after]) == apply(mod, :size, [qm])

    assert Enum.sort([{mk, mv} | drain_pop(mod, q_after)]) ==
             Enum.sort([{2, :extra} | left_pairs ++ right_pairs])
  end

  test "a consumer book importing std:pq.muro emits cleanly to C and Rust" do
    dir = tmp()
    path = Path.join(dir, "pq_host.muro")

    File.write!(path, """
    import "std:pq.muro"

    def minKeyOrZero : run Π (q : PQ Nat) → Nat :=
      λ (q : PQ Nat) →
        match (findMin Nat q) motive (λ _ → Nat)
          | nothing => 0
          | just e => entryKey Nat e

    def demo : run Nat :=
      minKeyOrZero (deleteMin Nat (insert Nat 4 40 (insert Nat 1 10 (insert Nat 2 20 (empty Nat)))))
    """)

    assert Muro.check_file(path) == :ok
    assert {:ok, [h, c]} = Muro.emit_c(path, nif: false)
    assert File.regular?(h) and File.regular?(c)
    assert {:ok, [rs]} = Muro.emit_rust(path)
    assert File.regular?(rs)
  end

  test "refusal cases: broken heap invariant, root sibling, false minimum, wrong count, and wall violation" do
    dir = tmp()

    # 1. Heap order violated: root key 5 with child key 2
    bad_order = Path.join(dir, "bad_order.muro")

    File.write!(bad_order, """
    import "std:pq.muro"

    def badQ : run PQ Unit :=
      pqNode 5 tt (pqNode 2 tt pqEmpty pqEmpty) pqEmpty

    def bad-inv : evidence PQInv Unit badQ :=
      (refl, ((tt, (tt, tt)), (tt, (tt, tt))))
    """)

    assert {:error, msg} = Muro.check_file(bad_order)
    assert msg =~ "bad-inv"

    # 2. Root has a non-empty right sibling: violates PQInv
    bad_sib = Path.join(dir, "bad_sib.muro")

    File.write!(bad_sib, """
    import "std:pq.muro"

    def badSib : run PQ Unit :=
      pqNode 1 tt pqEmpty (pqNode 2 tt pqEmpty pqEmpty)

    def bad-sib-inv : evidence PQInv Unit badSib :=
      (refl, (tt, tt))
    """)

    assert {:error, msg} = Muro.check_file(bad_sib)
    assert msg =~ "bad-sib-inv"

    # 3. False minimum claim
    bad_min = Path.join(dir, "bad_min.muro")

    File.write!(bad_min, """
    import "std:pq.muro"

    def bad-min : evidence
      {findMin Nat (insert Nat 1 10 (insert Nat 3 30 (empty Nat)))
       ≡ just (entry 3 30) : Maybe (Entry Nat)} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_min)
    assert msg =~ "bad-min"

    # 4. False multiset count after insert + deleteMin (duplicate key must remain)
    bad_count = Path.join(dir, "bad_count.muro")

    File.write!(bad_count, """
    import "std:pq.muro"

    def qDup : run PQ Unit :=
      deleteMin Unit (insert Unit 1 tt (insert Unit 1 tt (empty Unit)))

    def bad-dup-count : evidence {countKey Unit 1 (toList Unit qDup) ≡ 0 : Nat} := refl
    """)

    assert {:error, msg} = Muro.check_file(bad_count)
    assert msg =~ "bad-dup-count"

    # 5. Mode wall: evidence theorem cannot be used in run
    bad_wall = Path.join(dir, "bad_wall.muro")

    File.write!(bad_wall, """
    import "std:pq.muro"

    def leak : run PQInv Unit (empty Unit) := empty-inv Unit
    """)

    assert {:error, msg} = Muro.check_file(bad_wall)
    assert msg =~ "leak"
    assert msg =~ "no promotion"
  end

  defp drain_find_delete(mod, q) do
    case apply(mod, :findMin, [q]) do
      :nothing ->
        []

      {:just, {:entry, k, v}} ->
        [{k, v} | drain_find_delete(mod, apply(mod, :deleteMin, [q]))]
    end
  end

  defp drain_pop(mod, q) do
    case apply(mod, :popMin, [q]) do
      :nothing ->
        []

      {:just, {{:entry, k, v}, rest}} ->
        [{k, v} | drain_pop(mod, rest)]
    end
  end

  defp tmp do
    dir = Path.join(System.tmp_dir!(), "muro_pq_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
