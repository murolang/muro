---
title: Two nodes, one choreography
slug: two-nodes
order: 14
summary: Two BEAM nodes run one buyer and one seller from the same generated GenServer, and the choreography monitor checks the trace.
---

# Two nodes, one choreography

`examples/two-nodes.muro` is a buyer and a seller. The buyer sends a catalog number, the seller answers a price, and the buyer accepts. The buyer sits at `node a`. The seller sits at `node b`. The choreography is the spec. Each reading is one process.

A BEAM pid is location transparent. The same generated GenServer runs in one virtual machine or across two nodes. A pid on the other node is still a pid, and `send` delivers there.

The places in the book say where each role sits. The shells below use the short names `a` and `b`, the same names as those places. The generated process does not look a place up. You start the buyer on one node and the seller on the other.

## Emit

```
mix muro.emit examples/two-nodes.muro --backend otp
```

That writes `examples/two-nodes_otp.ex` next to the book. The module is `TwoNodesOtp`. `TwoNodesOtp.Buyer` is the buyer. `TwoNodesOtp.Seller` is the seller. The file is generated. Compile it in the shell. It is not part of the Mix project until you do.

`open/0` starts one role with no peer. `introduce/2` names the peer pid. `go/1` monitors that process and sends it `:muro_go`. Introduce both roles before either runs. `start/1` still takes a peer pid and runs at once. Two roles cannot be introduced that way, because each call needs the other pid.

The monitor is the default Elixir emit, not the OTP file. `TwoNodes.Quote` checks a recorded trace of choreography `quote`.

## Two shells

Use two terminals in this project, and the same user, so both nodes share a cookie. If `Node.connect` returns false, they do not.

Shop:

```
iex --sname b -S mix
```

Desk:

```
iex --sname a -S mix
```

On each shell, compile the generated module:

```elixir
Code.compile_file("examples/two-nodes_otp.ex")
```

On the shop, open the seller and register it:

```elixir
{:ok, seller} = TwoNodesOtp.Seller.open()
Process.register(seller, :quote_seller)
```

On the desk, build the shop's node from this node's own name, connect, and fetch the seller pid:

```elixir
[_, host] = String.split(Atom.to_string(Node.self()), "@", parts: 2)
shop = String.to_atom("b@" <> host)
true = Node.connect(shop)
seller = :rpc.call(shop, Process, :whereis, [:quote_seller])
{:ok, buyer} = TwoNodesOtp.Buyer.open()
```

`seller` is a pid. Its node is the shop. `introduce/2` takes two pids. A registered name on the other node is not a pid, so the desk asks the shop for the pid.

Name the peer both ways. Then let the seller start, then the buyer. The seller receives first.

```elixir
:ok = TwoNodesOtp.introduce(buyer, seller)
:ok = TwoNodesOtp.introduce(seller, buyer)
:sys.trace(buyer, true)
:sys.trace(seller, true)
{:ok, _, _} = TwoNodesOtp.go(seller)
{:ok, _, _} = TwoNodesOtp.go(buyer)
```

The desk shell prints the buyer. The shop shell prints the seller, because `:sys.trace` writes to that process's group leader. The printer is Erlang's, so a message looks like `{muro, #PID<...>, 7}`. That term is `{:muro, from, 7}`: the buyer sends the catalog number, receives `{muro, #PID<...>, 12}`, sends `{muro_pick, #PID<...>, b0}`, and sends `{muro, #PID<...>, tt}`. The seller does the other half. The pid in the tuple is the sender.

Both finish `:normal`. `flush` on the desk shows the two monitors `go/1` installed:

```elixir
flush()
```

```
{:DOWN, #Reference<...>, :process, #PID<...>, :normal}
{:DOWN, #Reference<...>, :process, #PID<...>, :normal}
```

## The monitor

The OTP process does not record role atoms. The desk knows which pid is the buyer. Map those four messages onto the choreography and ask the monitor.

Compile the Elixir module on the desk:

```elixir
{:ok, src} = Muro.emit_file("examples/two-nodes.muro", TwoNodes)
Code.compile_string(src)
```

```elixir
trace = [
  {:buyer, :seller, :title, 7},
  {:seller, :buyer, :price, 12},
  {:buyer, :accept},
  {:buyer, :seller, :accept}
]

TwoNodes.Quote.check_trace(trace, complete: true)
```

That returns `:ok`. The choice is its own event, then the `accept` message. A trace that skips the price is refused. The monitor checks the list you give it. It does not watch the two nodes.

`g_init`, `g_step`, `g_done?`, and `check_trace` are that same monitor. `check_trace(trace, complete: true)` requires the choreography to be done.

`prefix accepted` in the book is this same run, the accept branch, and the checker accepts it. The price in the generated seller is `12`. The OTP image sends the value the reading wrote. It does not read a catalog.

`--node` is a different image. It calls a registered name for a `cross`. Both roles here stay, so that image has no calls. This page starts the processes and passes the pids.
