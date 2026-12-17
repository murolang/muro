defmodule Muro.MeetNostuckTest do
  use ExUnit.Case, async: true

  alias Muro.{Async, Meet, Parser}

  # Agda `is-yes` is `:ok`. `is-orphan`, `is-recv`, and `is-dead` are the
  # error texts the Elixir checker already prints. `fUnbounded` and
  # `fUnguarded` are those names.

  test "ex-pong, ex-cross, and ex-buf accept at buffer 1" do
    pong = {:get, :nat, :x, {:put, :nat, {:nat, 1}, :done}}
    peer = {:put, :nat, {:nat, 0}, {:get, :nat, :y, :done}}
    assert Async.meets(pong, peer, [], 1) == :ok

    cross = {:put, :nat, {:nat, 0}, {:get, :nat, :y, :done}}
    assert Async.meets(cross, cross, [], 1) == :ok

    two_send = {:put, :nat, {:nat, 0}, {:put, :nat, {:nat, 1}, :done}}
    two_get = {:get, :nat, :x, {:get, :nat, :y, :done}}
    assert Async.meets(two_send, two_get, [], 1) == :ok
  end

  test "ex-cross-k0, ex-block, and ex-dead deadlock" do
    cross = {:put, :nat, {:nat, 0}, {:get, :nat, :y, :done}}

    assert {:error, msg} = Async.meets(cross, cross, [], 0)
    assert msg =~ "deadlock"

    block = {:put, :nat, {:nat, 0}, {:put, :nat, {:nat, 1}, {:get, :nat, :a, :done}}}
    assert {:error, msg} = Async.meets(block, block, [], 1)
    assert msg =~ "deadlock"

    dbl = {:put, :nat, {:nat, 0}, {:put, :nat, {:nat, 1}, :done}}
    assert {:error, msg} = Async.meets(dbl, dbl, [], 1)
    assert msg =~ "deadlock"
  end

  test "ex-orphan, ex-recv, ex-choice, ex-iget, and ex-halt" do
    assert {:error, msg} = Async.meets({:put, :nat, {:nat, 0}, :done}, :done, [], 1)
    assert msg =~ "orphan"

    assert {:error, msg} =
             Async.meets({:put, :bit, :b0, :done}, {:get, :nat, :x, :done}, [], 1)

    assert msg =~ "reception"

    assert Async.meets({:pick0, :done}, {:cover, :done, :done}, [], 1) == :ok
    assert Async.meets({:put, :bit, :b0, :done}, {:iget, :b, :done, :stop}, [], 1) == :ok
    assert Async.meets(:done, :stop, [], 1) == :ok

    assert {:error, msg} = Meet.meets(:done, :stop)
    assert msg =~ "diverged"
  end

  test "ex-mget and ex-echo accept a bool" do
    book =
      book!("""
      data Bool : Type where
        true : Bool
        false : Bool

      session flag := send Bool end
      session take := recv (b : Bool) (case b | true => end | false => end)
      conform send-true : flag := put true done
      conform take-bool : take := get (b : Bool) (match b done stop)

      session echo := recv Bool (send Bool end)
      session ask := dual echo
      conform echo-back : echo := get (b : Bool) (put b done)
      conform ask-back : ask := put true (get (b : Bool) (match b done stop))
      """)

    assert Async.meets(proc(book, "send-true"), proc(book, "take-bool"), book, 1) == :ok
    assert Async.meets(proc(book, "echo-back"), proc(book, "ask-back"), book, 1) == :ok
  end

  test "ex-gate accepts each payload, and the swap" do
    book = book!(File.read!("examples/field-choice.muro"))

    for right <- ~w(put-true put-false put-none) do
      assert Async.meets(proc(book, "gate-server"), proc(book, right), book, 1) == :ok
      assert Async.meets(proc(book, right), proc(book, "gate-server"), book, 1) == :ok
    end
  end

  test "ex-loop accepts and ex-unguarded, ex-grow, and ex-cross match" do
    loop = {:rec, :X, {:put, :nat, {:nat, 0}, {:call, :X}}}
    hear = {:rec, :Y, {:get, :nat, :d, {:call, :Y}}}
    assert Async.meets(loop, hear, [], 1) == :ok

    assert Async.meets({:rec, :X, {:call, :X}}, :done, [], 1) ==
             {:error, "unguarded recursion"}

    grow =
      {:rec, :X, {:get, :nat, :n, {:put, :nat, {:con, "suc", [{:var, :n}]}, {:call, :X}}}}

    assert {:error, msg} = Async.meets(grow, hear, [], 1)
    assert msg =~ "unbounded recursive payload"

    cross = {:put, :nat, {:nat, 0}, {:get, :nat, :a, :done}}
    assert Async.meets(cross, cross, [], 1) == :ok
  end

  test "converse-refused is the cyclic grow the checker refuses" do
    grow =
      {:rec, :X, {:get, :nat, :n, {:put, :nat, {:con, "suc", [{:var, :n}]}, {:call, :X}}}}

    send = {:rec, :Y, {:put, :nat, {:nat, 0}, {:get, :nat, :m, {:call, :Y}}}}
    assert {:error, msg} = Async.meets(grow, send, [], 1)
    assert msg =~ "unbounded recursive payload"
  end

  @refused ~w(
    bad_alias.muro
    bad_cons.muro
    bad_dup.muro
    bad_field_choice.muro
    bad_pair_bindings.muro
    bad_positive.muro
    bad_second_field.muro
    bad_shared.muro
    bad_stuck.muro
    bad_wrap.muro
    cycle_empty.muro
    may-fail-hold.muro
    may-fail-missing.muro
  )

  @tag timeout: 300_000
  test "examples/*.muro keep the recorded verdict" do
    paths = Path.wildcard("examples/*.muro") |> Enum.sort()
    names = Enum.map(paths, &Path.basename/1)

    for required <- ~w(async-meetings.muro meet.muro temporal.muro) do
      assert required in names
    end

    for required <- Path.wildcard("examples/may-fail-*.muro") do
      assert Path.basename(required) in names
    end

    for path <- paths do
      name = Path.basename(path)
      result = Muro.check_file(path)

      if name in @refused do
        assert {:error, _msg} = result
      else
        assert result == :ok
      end
    end
  end

  defp book!(src) do
    assert {:ok, book} = Parser.parse(src)
    book
  end

  defp proc(book, name) do
    Enum.find(book, &(&1.name == name)).proc
  end
end
