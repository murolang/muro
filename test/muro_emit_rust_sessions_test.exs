defmodule Muro.EmitRustSessionsTest do
  use ExUnit.Case, async: true

  # Resolved when this file is compiled. A missing rustc skips the live
  # tests; the source checks still run.
  @rustc (
           path =
             System.find_executable("rustc") ||
               Path.join(System.user_home!(), ".cargo/bin/rustc")

           if is_binary(path) and File.regular?(path), do: path, else: nil
         )

  @rustc_skip if(@rustc, do: false, else: "rustc is not available")

  @book ~S"""
  data Frame : Type where
    bytes : Frame
    trailers : Frame
    headers : Frame

  data Maybe (A : Type) : Type where
    nothing : Maybe A
    just : A → Maybe A

  data List (A : Type) : Type where
    nil : List A
    cons : A → List A → List A

  data Req : Type where
    req : (slot : Nat) {slot ≤ 1} → Req

  session ping := recv Nat (send Nat end)

  session back := dual ping

  session choice := choose end (send Nat end)

  session offered := dual choice

  session route := recv (b : Bit) on (send Nat end) (recv Nat end)

  session route-back := dual route

  session loop := rec X. recv Nat (send Nat X)

  session loop-back := dual loop

  session echo := rec X. recv (b : Bit) on (recv Nat (send Nat X)) end

  session echo-back := dual echo

  session spin :=
    recv (f : Frame) (case f
      | bytes => spin
      | trailers => end
      | headers => end)

  session spin-back := dual spin

  session window := recv (w : Nat) (send (d : Nat) {d ≤ w} end)

  session sized := recv (n : Nat) (send (Vec Nat n) end)

  session stream (n : Nat) := send (d : Nat) {d ≤ n} (stream (suc n))

  session stream0 := stream 0

  session direct :=
    recv (d : Nat) {d ≤ 2} (case d
      | 0 => send Frame end
      | 1 => send Nat end
      | 2 => end)

  session box := send (Bit × {x : Nat, y : Nat}) end

  session lists := recv (List Nat) (send (Maybe Nat) end)

  session slots := recv Req end
  """

  # Every protocol form above, driven by a host. `main` prints OK.
  @host ~S"""
  #[path = "proto.rs"]
  mod proto;

  use proto::muro__sessions::*;
  use std::sync::Arc;
  use std::thread;

  fn assert_send_sync<T: Send + Sync + 'static>() {}

  fn main() {
      assert_send_sync::<Ping>();
      assert_send_sync::<PingRecv1>();
      assert_send_sync::<PingDone>();
      assert_send_sync::<LoopRecv1>();
      assert_send_sync::<EchoRecvBit1Next>();
      assert_send_sync::<Refused<WindowSend1>>();
      assert_send_sync::<List<u64>>();
      assert_send_sync::<Maybe<u64>>();
      assert_send_sync::<RecordXY>();

      // Linear send and receive.
      let s = Ping::start();
      let s = s.recv(&7);
      s.send(&8).finish();
      Back::start().send(&1).recv(&2).finish();

      // choose and branch.
      match Choice::start().choose(Pick::Pick1) {
          ChoiceChoose1Next::Pick1(s) => s.send(&3).finish(),
          ChoiceChoose1Next::Pick0(_) => unreachable!(),
      }
      Choice::start().pick0().finish();
      match Offered::start().branch(Pick::Pick1) {
          OfferedBranch1Next::Pick1(s) => s.recv(&4).finish(),
          OfferedBranch1Next::Pick0(_) => unreachable!(),
      }
      match Offered::start().branch(Pick::Pick0) {
          OfferedBranch1Next::Pick0(d) => d.finish(),
          OfferedBranch1Next::Pick1(_) => unreachable!(),
      }

      // A received bit selects the arm.
      match Route::start().recv(Bit::B0) {
          RouteRecvBit1Next::B0(s) => s.send(&1).finish(),
          RouteRecvBit1Next::B1(_) => unreachable!(),
      }
      RouteBack::start().b1().send(&0).finish();
      match RouteBack::start().send(Bit::B0) {
          RouteBackSendBit1Next::B0(s) => s.recv(&5).finish(),
          RouteBackSendBit1Next::B1(_) => unreachable!(),
      }

      // Recursion.
      let mut s = Loop::start();
      for i in 0..5u64 {
          s = s.recv(&i).send(&(i * 2));
      }
      let _ = s;

      let mut e = EchoBack::start();
      for i in 0..3u64 {
          e = e.b0().send(&i).recv(&i);
      }
      e.b1().finish();

      let mut srv = Echo::start();
      let mut rounds = 0u64;
      loop {
          let bit = if rounds < 3 { Bit::B0 } else { Bit::B1 };
          match srv.recv(bit) {
              EchoRecvBit1Next::B0(s) => {
                  srv = s.recv(&rounds).send(&rounds);
                  rounds += 1;
              }
              EchoRecvBit1Next::B1(d) => {
                  d.finish();
                  break;
              }
          }
      }
      assert_eq!(rounds, 3);

      // A case on the constructor just received.
      let mut sp = Spin::start();
      for _ in 0..3 {
          match sp.recv(&Frame::Bytes) {
              SpinRecv1Next::Bytes(s) => sp = s,
              other => panic!("{:?}", other),
          }
      }
      match sp.recv(&Frame::Headers) {
          SpinRecv1Next::Headers(d) => d.finish(),
          other => panic!("{:?}", other),
      }
      match SpinBack::start().send(&Frame::Trailers) {
          SpinBackSend1Next::Trailers(d) => d.finish(),
          other => panic!("{:?}", other),
      }

      // A host that keeps the end in a field stores the session enum.
      let mut held: Spin = Spin::start().into();
      assert_eq!(held.expected(), "recv");
      held = match held {
          Spin::Recv1(s) => s.recv(&Frame::Trailers).into(),
          other => other,
      };
      assert!(held.is_done());
      assert_eq!(held.expected(), "done");
      if let Spin::Done(d) = held {
          d.finish();
      }

      // An evidence bound. A refusal hands the state back.
      let w = Window::start().recv(&3);
      let w = match w.send(&4) {
          Ok(_) => panic!("4 is not within 3"),
          Err(r) => {
              assert_eq!(r.reason(), Refusal::Bound);
              assert!(r.to_string().contains("bound"));
              r.into_state()
          }
      };
      w.send(&3).expect("3 is within 3").finish();

      // A vector whose length is a nat received earlier.
      let s = Sized::start().recv(&2);
      let s = match s.send(&vec![1, 2, 3]) {
          Err(r) => {
              assert_eq!(r.reason(), Refusal::Payload);
              r.into_state()
          }
          Ok(_) => panic!("length 3 is not 2"),
      };
      s.send(&vec![1, 2]).unwrap().finish();

      // A parameter and a named continuation that rebinds it.
      let mut st = Stream0::start().send(&0).unwrap();
      st = st.send(&2).unwrap_err().into_state();
      for k in 1..10u64 {
          st = st.send(&k).unwrap();
      }
      let _ = st;
      let _ = Stream::start(5).send(&5).unwrap();
      assert_eq!(Stream::start(4).send(&5).unwrap_err().reason(), Refusal::Bound);
      assert_eq!(Stream::start(u64::MAX).send(&1).unwrap_err().reason(), Refusal::Index);

      // A case on a bounded nat.
      match Direct::start().recv(&0).unwrap() {
          DirectRecv1Next::N0(s) => s.send(&Frame::Bytes).finish(),
          other => panic!("{:?}", other),
      }
      match Direct::start().recv(&1).unwrap() {
          DirectRecv1Next::N1(s) => s.send(&9).finish(),
          other => panic!("{:?}", other),
      }
      match Direct::start().recv(&2).unwrap() {
          DirectRecv1Next::N2(d) => d.finish(),
          other => panic!("{:?}", other),
      }
      assert_eq!(Direct::start().recv(&3).unwrap_err().reason(), Refusal::Bound);

      // Pairs, records, generic and recursive data, a bounded field.
      Box::start().send(&(Bit::B1, RecordXY { x: 1, y: 2 })).finish();
      let l = List::Cons(1u64, Arc::new(List::Cons(2, Arc::new(List::Nil))));
      Lists::start().recv(&l).send(&Maybe::Just(2)).finish();
      assert_eq!(Slots::start().recv(&Req::Req(2)).unwrap_err().reason(), Refusal::Payload);
      Slots::start().recv(&Req::Req(1)).unwrap().finish();

      // A live session moves to another thread mid-protocol and finishes there.
      let s = Loop::start().recv(&1).send(&1).recv(&2);
      let back = thread::spawn(move || s.send(&2).recv(&3).send(&3)).join().unwrap();
      let _ = back.recv(&4);
      let w = Window::start().recv(&10);
      let finished = thread::spawn(move || match w.send(&10) {
          Ok(d) => {
              d.finish();
              "finished"
          }
          Err(r) => panic!("{}", r),
      })
      .join()
      .unwrap();
      assert_eq!(finished, "finished");

      println!("OK");
  }
  """

  # `examples/recursive.muro`: the echo server and its client on two
  # threads, the transport a pair of channels.
  @recursive_host ~S"""
  #[path = "recursive.rs"]
  mod recursive;

  use recursive::muro__sessions::*;
  use std::sync::mpsc;
  use std::thread;

  enum Wire {
      Bit(Bit),
      Nat(u64),
  }

  fn main() {
      let (to_server, server_in) = mpsc::channel::<Wire>();
      let (to_client, client_in) = mpsc::channel::<Wire>();

      let server = thread::spawn(move || {
          let mut s = Echo::start();
          let mut echoed = 0u64;
          loop {
              let bit = match server_in.recv().unwrap() {
                  Wire::Bit(b) => b,
                  Wire::Nat(_) => panic!("expected a bit"),
              };
              match s.recv(bit) {
                  EchoRecvBit1Next::B0(s1) => {
                      let n = match server_in.recv().unwrap() {
                          Wire::Nat(n) => n,
                          Wire::Bit(_) => panic!("expected a nat"),
                      };
                      let s2 = s1.recv(&n);
                      to_client.send(Wire::Nat(n)).unwrap();
                      s = s2.send(&n);
                      echoed += 1;
                  }
                  EchoRecvBit1Next::B1(d) => {
                      d.finish();
                      return echoed;
                  }
              }
          }
      });

      let mut c = EchoBack::start();
      let mut sum = 0u64;
      for n in 1..=4u64 {
          to_server.send(Wire::Bit(Bit::B0)).unwrap();
          let c1 = c.b0();
          to_server.send(Wire::Nat(n)).unwrap();
          let c2 = c1.send(&n);
          let m = match client_in.recv().unwrap() {
              Wire::Nat(m) => m,
              Wire::Bit(_) => panic!("expected a nat"),
          };
          sum += m;
          c = c2.recv(&m);
      }
      to_server.send(Wire::Bit(Bit::B1)).unwrap();
      c.b1().finish();

      assert_eq!(server.join().unwrap(), 4);
      assert_eq!(sum, 10);

      // `loop` never ends; the two ends trade forever.
      let mut a = Loop::start();
      let mut b = LoopBack::start();
      for n in 0..100u64 {
          let b1 = b.send(&n);
          let a1 = a.recv(&n);
          a = a1.send(&(n + 1));
          b = b1.recv(&(n + 1));
      }
      let _ = (a, b);
      println!("OK");
  }
  """

  # `examples/session-calls.muro`: a named continuation with a parameter,
  # and its dual.
  @calls_host ~S"""
  #[path = "session_calls.rs"]
  mod session_calls;

  use session_calls::muro__sessions::*;

  fn main() {
      let mut up = Stream0::start().send(&0).unwrap();
      let mut down = StreamBack::start().recv(&0).unwrap();
      for d in 1..20u64 {
          up = up.send(&d).unwrap();
          down = down.recv(&d).unwrap();
      }
      assert_eq!(down.recv(&100).unwrap_err().reason(), Refusal::Bound);
      let _ = up;

      Req::start().send(&1).send(&Bit::B0).finish();
      ReqBack::start().recv(&1).recv(&Bit::B0).finish();
      match Route::start().recv(Bit::B0) {
          RouteRecvBit1Next::B0(s) => s.send(&Bit::B1).finish(),
          RouteRecvBit1Next::B1(_) => unreachable!(),
      }
      println!("OK");
  }
  """

  describe "source" do
    test "a session book writes muro__sessions beside the runs, with no unsafe and no Rc" do
      source = render!(@book)
      assert source =~ "pub mod muro__sessions {"
      assert source =~ "pub struct PingRecv1 {"
      assert source =~ "pub fn recv(self, value: &u64) -> PingSend1 {"

      assert source =~
               "pub fn send(self, value: &u64) -> ::core::result::Result<WindowDone, Refused<Self>> {"

      assert source =~ "#[must_use = \"a session state is a step the protocol still owes\"]"
      assert source =~ "pub enum List<P0> {"
      assert source =~ "Cons(P0, ::std::sync::Arc<List<P0>>),"
      assert source =~ "pub fn start(n: u64) -> StreamSend1 {"
      refute source =~ "unsafe"
      refute source =~ "::std::rc::Rc"

      [_, sessions] = String.split(source, "pub mod muro__sessions {")
      refute sessions =~ "Rc<"
      refute sessions =~ "panic!"
      refute sessions =~ "unwrap"
      refute sessions =~ "expect("
      refute sessions =~ "unreachable!"
    end

    test "a book with no session writes no session module" do
      source = render!("def two : run Nat := suc (suc 0)\n")
      refute source =~ "muro__sessions"
    end

    test "a session the image cannot represent is omitted and named" do
      dir = tmp_dir()
      path = Path.join(dir, "field-choice.muro")
      File.cp!("examples/field-choice.muro", path)
      assert {:ok, [rs]} = Muro.emit_rust(path)
      source = File.read!(rs)
      assert source =~ "// session gate is not emitted: rust: run case"
    end

    test "the step labels name the book, not the path it was read from" do
      source = render!(@book)
      assert source =~ "/// `proto.muro:"
      refute source =~ System.tmp_dir!()
    end
  end

  describe "rustc" do
    @describetag skip: @rustc_skip

    test "a host drives every protocol form, across threads" do
      dir = tmp_dir()
      write_book!(dir, "proto.muro", @book)
      assert rustc_lib!(dir, "proto.rs") == :ok
      assert run_host!(dir, @host) == "OK\n"
    end

    test "examples/recursive.muro: echo over channels between two threads" do
      dir = tmp_dir()
      File.cp!("examples/recursive.muro", Path.join(dir, "recursive.muro"))
      assert {:ok, [_]} = Muro.emit_rust(Path.join(dir, "recursive.muro"))
      assert run_host!(dir, @recursive_host) == "OK\n"
    end

    test "examples/session-calls.muro: a named continuation with a parameter and its dual" do
      dir = tmp_dir()
      File.cp!("examples/session-calls.muro", Path.join(dir, "session_calls.muro"))
      assert {:ok, [_]} = Muro.emit_rust(Path.join(dir, "session_calls.muro"))
      assert run_host!(dir, @calls_host) == "OK\n"
    end

    # rustc of every session example exceeds the default 60s budget when the
    # suite runs in parallel.
    @tag timeout: 300_000
    test "every session example compiles with -D warnings and -F unsafe_code" do
      dir = tmp_dir()

      emitted =
        "examples/*.muro"
        |> Path.wildcard()
        |> Enum.sort()
        |> Enum.filter(&(File.read!(&1) =~ ~r/^session /m))
        |> Enum.flat_map(fn src ->
          path = Path.join(dir, Path.basename(src))
          File.cp!(src, path)

          case Muro.emit_rust(path) do
            {:ok, [rs]} -> [rs]
            {:error, _} -> []
          end
        end)

      with_module = Enum.filter(emitted, &(File.read!(&1) =~ "pub mod muro__sessions"))
      assert length(with_module) >= 20

      for rs <- emitted do
        source = File.read!(rs)
        refute source =~ "unsafe", rs
        refute source =~ "::std::rc::Rc", rs
        assert rustc_lib!(dir, Path.basename(rs)) == :ok, rs
      end
    end

    test "a step whose next state is dropped is a compile error under -D warnings" do
      dir = tmp_dir()
      write_book!(dir, "proto.muro", @book)

      {out, status} =
        host_status(dir, """
        #[path = "proto.rs"]
        mod proto;
        use proto::muro__sessions::*;
        fn main() {
            let s = Ping::start();
            s.recv(&1);
        }
        """)

      assert status != 0
      assert out =~ "must be used"
      assert out =~ "a session state is a step the protocol still owes"
    end

    test "a state already stepped cannot be stepped again" do
      dir = tmp_dir()
      write_book!(dir, "proto.muro", @book)

      {out, status} =
        host_status(dir, """
        #[path = "proto.rs"]
        mod proto;
        use proto::muro__sessions::*;
        fn main() {
            let s = Ping::start();
            let a = s.recv(&1);
            let b = s.recv(&2);
            a.send(&1).finish();
            b.send(&2).finish();
        }
        """)

      assert status != 0
      assert out =~ "E0382"
    end

    test "a session state is not Clone, so it cannot be stepped twice via clone" do
      dir = tmp_dir()
      write_book!(dir, "proto.muro", @book)

      {out, status} =
        host_status(dir, """
        #[path = "proto.rs"]
        mod proto;
        use proto::muro__sessions::*;
        fn main() {
            let s = Ping::start();
            let t = s.clone();
            s.recv(&1).send(&1).finish();
            t.recv(&1).send(&1).finish();
        }
        """)

      assert status != 0
      assert out =~ "E0599"
      assert out =~ "clone"
    end

    test "a step the protocol does not take at this position does not compile" do
      dir = tmp_dir()
      write_book!(dir, "proto.muro", @book)

      {out, status} =
        host_status(dir, """
        #[path = "proto.rs"]
        mod proto;
        use proto::muro__sessions::*;
        fn main() {
            Ping::start().send(&1).finish();
        }
        """)

      assert status != 0
      assert out =~ "E0599"
    end
  end

  defp render!(text) do
    dir = tmp_dir()
    path = Path.join(dir, "proto.muro")
    File.write!(path, text)
    assert {:ok, [rs]} = Muro.emit_rust(path)
    File.read!(rs)
  end

  defp write_book!(dir, name, text) do
    path = Path.join(dir, name)
    File.write!(path, text)
    assert {:ok, [_]} = Muro.emit_rust(path)
  end

  defp run_host!(dir, host) do
    {out, status} = host_status(dir, host)
    assert status == 0, out
    {ran, code} = System.cmd(Path.join(dir, "main"), [], stderr_to_stdout: true)
    assert code == 0, ran
    ran
  end

  defp host_status(dir, host) do
    File.write!(Path.join(dir, "main.rs"), host)

    System.cmd(
      @rustc,
      ["--edition", "2021", "-D", "warnings", "-F", "unsafe_code", "main.rs", "-o", "main"],
      cd: dir,
      stderr_to_stdout: true
    )
  end

  defp rustc_lib!(dir, src) do
    {out, status} =
      System.cmd(
        @rustc,
        [
          "--edition",
          "2021",
          "--crate-type",
          "lib",
          "-D",
          "warnings",
          "-F",
          "unsafe_code",
          "--out-dir",
          Path.join(dir, "lib"),
          src
        ],
        cd: dir,
        stderr_to_stdout: true
      )

    cond do
      status != 0 -> {status, out}
      out =~ "warning:" -> {:warning, out}
      true -> :ok
    end
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_rust_sessions_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
