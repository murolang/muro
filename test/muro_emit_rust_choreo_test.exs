defmodule Muro.EmitRustChoreoTest do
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
  data Maybe (A : Type) : Type where
    nothing : Maybe A
    just : A → Maybe A

  data Req : Type where
    req : (slot : Nat) {slot ≤ 1} → Req

  choreography shop
    roles buyer, seller, bank
    buyer -> seller : ask Nat
    seller -> buyer : quote (Maybe Nat)
    buyer chooses
      buy: buyer -> bank : pay (Nat × Bit)
           bank -> buyer : receipt {x : Nat, y : Nat}
           buyer -> seller : confirm
      haggle: buyer -> seller : offer Nat
      leave: buyer -> seller : bye

  choreography gate
    roles client, server
    client -> server : open Req
    server -> client : granted Nat

  choreography odd
    roles type, self
    type chooses
      finish: type -> self : go
      match: type -> self : stop
  """

  @shop_host ~S"""
  #[path = "proto.rs"]
  mod proto;

  use proto::muro__choreographies::*;

  fn assert_send_sync<T: Send + Sync + 'static>() {}

  fn main() {
      assert_send_sync::<ShopBuyer>();
      assert_send_sync::<ShopBuyerSend1>();
      assert_send_sync::<ShopBuyerChoose1Next>();
      assert_send_sync::<ShopBankDone>();

      assert_eq!(ShopRole::ALL.len(), 3);
      assert_eq!(ShopRole::Bank.name(), "bank");
      assert_eq!(ShopChoice1::CHOOSER, ShopRole::Buyer);
      assert_eq!(ShopChoice1::from_label("haggle"), Some(ShopChoice1::Haggle));
      assert_eq!(ShopChoice1::from_label("nope"), None);
      assert_eq!(ShopChoice1::Leave.label(), "leave");

      // The three roles in lockstep. `arm` is the buyer's choice.
      for arm in ShopChoice1::ALL {
          let mut log: Vec<String> = Vec::new();

          let buyer = ShopBuyer::start();
          let seller = ShopSeller::start();
          let bank = ShopBank::start();
          assert_eq!(ShopBuyer::from(ShopBuyer::start()).expected(), "send");
          assert_eq!(ShopBuyerSend1::PEER, ShopRole::Seller);
          assert_eq!(ShopBuyerSend1::LABEL, "ask");

          let buyer = buyer.send(&7);
          let seller = seller.recv(&7);
          log.push("ask".into());

          let seller = seller.send(&Maybe::Just(70));
          let buyer = buyer.recv(&Maybe::Just(70));
          log.push("quote".into());

          let seller = seller.branch(arm);
          let bank = bank.branch(arm);
          match (buyer.choose(arm), seller, bank) {
              (
                  ShopBuyerChoose1Next::Buy(b),
                  ShopSellerBranch1Next::Buy(s),
                  ShopBankBranch1Next::Buy(k),
              ) => {
                  assert_eq!(arm, ShopChoice1::Buy);
                  let b = b.send(&(5, Bit::B1));
                  let k = k.recv(&(5, Bit::B1));
                  let k = k.send(&RecordXY { x: 1, y: 2 });
                  let b = b.recv(&RecordXY { x: 1, y: 2 });
                  b.send().finish();
                  s.recv().finish();
                  k.finish();
                  log.push("buy".into());
              }
              (
                  ShopBuyerChoose1Next::Haggle(b),
                  ShopSellerBranch1Next::Haggle(s),
                  ShopBankBranch1Next::Haggle(k),
              ) => {
                  assert_eq!(arm, ShopChoice1::Haggle);
                  b.send(&60).finish();
                  s.recv(&60).finish();
                  k.finish();
                  log.push("haggle".into());
              }
              (
                  ShopBuyerChoose1Next::Leave(b),
                  ShopSellerBranch1Next::Leave(s),
                  ShopBankBranch1Next::Leave(k),
              ) => {
                  assert_eq!(arm, ShopChoice1::Leave);
                  b.send().finish();
                  s.recv().finish();
                  k.finish();
                  log.push("leave".into());
              }
              _ => panic!("the three roles disagree on the arm"),
          }
          assert_eq!(log.len(), 3);
      }

      // The arm methods of the chooser, and a role that never speaks.
      ShopBuyer::start().send(&1).recv(&Maybe::Nothing).haggle().send(&2).finish();
      ShopBuyer::start().send(&1).recv(&Maybe::Nothing).leave().send().finish();

      // A host that keeps a role in a field.
      let mut held: ShopSeller = ShopSeller::start().into();
      assert_eq!(held.expected(), "recv");
      assert_eq!(held.peer(), Some(ShopRole::Buyer));
      assert_eq!(held.label(), Some("ask"));
      held = match held {
          ShopSeller::Recv1(s) => s.recv(&1).into(),
          other => other,
      };
      assert_eq!(held.expected(), "send");
      assert_eq!(held.label(), Some("quote"));
      assert!(!held.is_done());
      assert_eq!(ShopSeller::ROLE, ShopRole::Seller);

      // The short names re-exported per choreography and per role.
      let _: shop::Role = shop::Role::Buyer;
      let _: Option<shop::Choice1> = shop::Choice1::from_label("buy");
      let s: shop::buyer::Send1 = shop::buyer::Buyer::start();
      let _: shop::buyer::Recv1 = s.send(&0);

      // A payload that misses its bound is refused and the state comes back.
      let c = GateClient::start();
      let c = match c.send(&Req::Req(2)) {
          Ok(_) => panic!("slot 2 is not within 1"),
          Err(r) => {
              assert_eq!(r.reason(), Refusal::Payload);
              assert!(r.to_string().contains("payload"));
              let _: &GateClientSend1 = r.state();
              r.into_state()
          }
      };
      let c = c.send(&Req::Req(1)).expect("slot 1 is within 1");
      let g = GateServer::start().recv(&Req::Req(1)).expect("in bounds");
      assert_eq!(GateServer::start().recv(&Req::Req(9)).unwrap_err().reason(), Refusal::Payload);
      let c = c.recv(&5);
      g.send(&5).finish();
      c.finish();

      // Roles and arms named like keywords.
      assert_eq!(OddRole::Type.name(), "type");
      match OddType::start().choose(OddChoice1::Finish) {
          OddTypeChoose1Next::Finish(s) => s.send().finish(),
          OddTypeChoose1Next::Match(_) => unreachable!(),
      }
      OddType::start().match_2().send().finish();
      match OddSelf::start().branch(OddChoice1::Match) {
          OddSelfBranch1Next::Match(s) => s.recv().finish(),
          OddSelfBranch1Next::Finish(_) => unreachable!(),
      }

      // A live state moves to another thread mid-protocol.
      let b = ShopBuyer::start().send(&3);
      let done = std::thread::spawn(move || b.recv(&Maybe::Nothing).leave().send()).join().unwrap();
      done.finish();

      println!("OK");
  }
  """

  # `examples/two-phase-commit.muro`: three roles on three threads, one
  # channel for each ordered pair, the choice carried as its label.
  @tpc_host ~S"""
  #[path = "two_phase_commit.rs"]
  mod two_phase_commit_book;

  use std::sync::mpsc::{channel, Receiver};
  use std::thread;
  use two_phase_commit_book::muro__choreographies::*;

  fn expect(rx: &Receiver<&'static str>, label: &'static str) {
      assert_eq!(rx.recv().unwrap(), label);
  }

  fn run(arm: TwoPhaseCommitChoice1) -> Vec<&'static str> {
      let (c_to_a, a_in) = channel::<&'static str>();
      let (c_to_b, b_in) = channel::<&'static str>();
      let (a_to_c, c_from_a) = channel::<&'static str>();
      let (b_to_c, c_from_b) = channel::<&'static str>();

      let alice = thread::spawn(move || {
          expect(&a_in, TwoPhaseCommitAliceRecv1::LABEL);
          let s = TwoPhaseCommitAlice::start().recv();
          a_to_c.send(TwoPhaseCommitAliceSend1::LABEL).unwrap();
          let s = s.send();
          let arm = TwoPhaseCommitChoice1::from_label(a_in.recv().unwrap()).unwrap();
          match s.branch(arm) {
              TwoPhaseCommitAliceBranch1Next::Commit(s) => {
                  expect(&a_in, TwoPhaseCommitAliceRecv2::LABEL);
                  s.recv().finish();
                  "alice committed"
              }
              TwoPhaseCommitAliceBranch1Next::Abort(s) => {
                  expect(&a_in, TwoPhaseCommitAliceRecv3::LABEL);
                  s.recv().finish();
                  "alice aborted"
              }
          }
      });

      let bob = thread::spawn(move || {
          expect(&b_in, TwoPhaseCommitBobRecv1::LABEL);
          let s = TwoPhaseCommitBob::start().recv();
          b_to_c.send(TwoPhaseCommitBobSend1::LABEL).unwrap();
          let s = s.send();
          let arm = TwoPhaseCommitChoice1::from_label(b_in.recv().unwrap()).unwrap();
          match s.branch(arm) {
              TwoPhaseCommitBobBranch1Next::Commit(s) => {
                  expect(&b_in, TwoPhaseCommitBobRecv2::LABEL);
                  s.recv().finish();
                  "bob committed"
              }
              TwoPhaseCommitBobBranch1Next::Abort(s) => {
                  expect(&b_in, TwoPhaseCommitBobRecv3::LABEL);
                  s.recv().finish();
                  "bob aborted"
              }
          }
      });

      let s = TwoPhaseCommitCoordinator::start().send();
      c_to_a.send(TwoPhaseCommitCoordinatorSend1::LABEL).unwrap();
      let s = s.send();
      c_to_b.send(TwoPhaseCommitCoordinatorSend2::LABEL).unwrap();
      expect(&c_from_a, TwoPhaseCommitCoordinatorRecv1::LABEL);
      let s = s.recv();
      expect(&c_from_b, TwoPhaseCommitCoordinatorRecv2::LABEL);
      let s = s.recv();
      c_to_a.send(arm.label()).unwrap();
      c_to_b.send(arm.label()).unwrap();
      let coordinator = match s.choose(arm) {
          TwoPhaseCommitCoordinatorChoose1Next::Commit(s) => {
              c_to_a.send(TwoPhaseCommitCoordinatorSend3::LABEL).unwrap();
              let s = s.send();
              c_to_b.send(TwoPhaseCommitCoordinatorSend4::LABEL).unwrap();
              s.send().finish();
              "coordinator committed"
          }
          TwoPhaseCommitCoordinatorChoose1Next::Abort(s) => {
              c_to_a.send(TwoPhaseCommitCoordinatorSend5::LABEL).unwrap();
              let s = s.send();
              c_to_b.send(TwoPhaseCommitCoordinatorSend6::LABEL).unwrap();
              s.send().finish();
              "coordinator aborted"
          }
      };
      vec![coordinator, alice.join().unwrap(), bob.join().unwrap()]
  }

  fn main() {
      assert_eq!(
          run(TwoPhaseCommitChoice1::Commit),
          vec!["coordinator committed", "alice committed", "bob committed"]
      );
      assert_eq!(
          run(TwoPhaseCommitChoice1::Abort),
          vec!["coordinator aborted", "alice aborted", "bob aborted"]
      );

      // The role enum a host keeps in a field walks to the end.
      let mut held: TwoPhaseCommitCoordinator = TwoPhaseCommitCoordinator::start().into();
      let mut steps = 0;
      while !held.is_done() {
          held = match held {
              TwoPhaseCommitCoordinator::Send1(s) => s.send().into(),
              TwoPhaseCommitCoordinator::Send2(s) => s.send().into(),
              TwoPhaseCommitCoordinator::Recv1(s) => s.recv().into(),
              TwoPhaseCommitCoordinator::Recv2(s) => s.recv().into(),
              TwoPhaseCommitCoordinator::Choose1(s) => s.commit().into(),
              TwoPhaseCommitCoordinator::Send3(s) => s.send().into(),
              TwoPhaseCommitCoordinator::Send4(s) => s.send().into(),
              other => panic!("{:?}", other),
          };
          steps += 1;
      }
      assert_eq!(steps, 7);

      let _: Option<two_phase_commit::Role> = Some(two_phase_commit::Role::Alice);
      println!("OK");
  }
  """

  describe "source" do
    test "a choreography book writes muro__choreographies beside the runs" do
      source = render!(@book)
      assert source =~ "pub mod muro__choreographies {"
      assert source =~ "pub enum ShopRole {"
      assert source =~ "pub enum ShopChoice1 {"
      assert source =~ "pub struct ShopBuyerSend1 {"
      assert source =~ "pub fn send(self, value: &u64) -> ShopBuyerRecv1 {"
      assert source =~ "pub fn choose(self, arm: ShopChoice1) -> ShopBuyerChoose1Next {"
      assert source =~ "pub fn branch(self, arm: ShopChoice1) -> ShopSellerBranch1Next {"

      assert source =~
               "pub fn send(self, value: &Req) -> ::core::result::Result<GateClientRecv1, Refused<Self>> {"

      assert source =~
               ~S|#[must_use = "a choreography state is a step the participant still owes"]|

      assert source =~ ~S|#[must_use = "a finished participant is closed with finish()"]|
      assert source =~ "pub mod shop {"
      assert source =~ "pub mod buyer {"
      assert source =~ "pub use super::super::ShopBuyerSend1 as Send1;"

      [_, chor] = String.split(source, "pub mod muro__choreographies {")
      refute chor =~ "unsafe"
      refute chor =~ "Rc<"
      refute chor =~ "panic!"
      refute chor =~ "unwrap"
      refute chor =~ "unreachable!"
      refute source =~ "unsafe"
    end

    test "every state is asserted Send, Sync, and 'static, and none is Clone" do
      source = render!(@book)
      [_, chor] = String.split(source, "pub mod muro__choreographies {")
      assert chor =~ "T: ::core::marker::Send + ::core::marker::Sync + 'static"
      assert chor =~ "muro__send_sync::<ShopBuyerSend1>();"
      assert chor =~ "muro__send_sync::<ShopBuyerChoose1Next>();"
      assert chor =~ "muro__send_sync::<ShopBankDone>();"
      assert chor =~ "muro__send_sync::<ShopRole>();"

      states =
        Regex.scan(
          ~r/#\[must_use[^\n]*\n\s*#\[derive\(([^)]*)\)\]\n\s*pub (?:struct|enum) (\w+)/,
          chor
        )

      assert length(states) >= 20

      for [_, derives, name] <- states do
        refute derives =~ "Clone", name
        refute derives =~ "Copy", name
      end
    end

    test "a book with no choreography writes no choreography module, and the session text is the same" do
      text = "session ping := recv Nat (send Nat end)\n"
      dir = tmp_dir()
      path = Path.join(dir, "proto.muro")
      File.write!(path, text)
      assert {:ok, [rs]} = Muro.emit_rust(path)
      source = File.read!(rs)
      refute source =~ "muro__choreographies"
      assert source =~ "pub mod muro__sessions {"

      {:ok, book} = Muro.Load.file(path)
      book = book |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book()
      sessions = Muro.Emit.Rust.Session.render(book, "proto")
      assert sessions != ""
      assert source =~ sessions
    end

    test "a choreography beside a session keeps both modules" do
      source =
        render!("""
        session ping := recv Nat (send Nat end)

        choreography c
          roles a, b
          a -> b : hi
        """)

      assert source =~ "pub mod muro__sessions {"
      assert source =~ "pub mod muro__choreographies {"
      assert source =~ "pub struct CASend1 {"
      assert source =~ "pub struct CBRecv1 {"
    end

    test "a vector payload with a literal length is a Vec, and a keyword arm is renamed" do
      source =
        render!("""
        choreography c
          roles a, b
          a -> b : hi (Vec Nat 2)
          b chooses
            match: b -> a : yes
            type: b -> a : no
        """)

      assert source =~ "pub fn send(self, value: &::std::vec::Vec<u64>)"
      assert source =~ "pub fn match_2(self)"
      assert source =~ "pub fn type_2(self)"
      assert source =~ "Refused<Self>"
    end

    test "the step labels name the book, not the path it was read from" do
      source = render!(@book)
      assert source =~ "/// `proto.muro:"
      refute source =~ System.tmp_dir!()
    end
  end

  describe "rustc" do
    @describetag skip: @rustc_skip

    test "three roles drive a typed book in lockstep, with a refused step and keyword names" do
      dir = tmp_dir()
      write_book!(dir, "proto.muro", @book)
      assert rustc_lib!(dir, "proto.rs") == :ok
      assert run_host!(dir, @shop_host) == "OK\n"
    end

    test "examples/two-phase-commit.muro: coordinator, alice, and bob on threads, commit and abort" do
      dir = tmp_dir()
      File.cp!("examples/two-phase-commit.muro", Path.join(dir, "two_phase_commit.muro"))
      assert {:ok, [_]} = Muro.emit_rust(Path.join(dir, "two_phase_commit.muro"))
      assert run_host!(dir, @tpc_host) == "OK\n"
    end

    # rustc of every choreography example exceeds the default 60s budget
    # when the suite runs in parallel.
    @tag timeout: 300_000
    test "every choreography example compiles as a library with -D warnings and -F unsafe_code" do
      dir = tmp_dir()

      emitted =
        "examples/*.muro"
        |> Path.wildcard()
        |> Enum.sort()
        |> Enum.filter(&(File.read!(&1) =~ ~r/^choreography /m))
        |> Enum.flat_map(fn src ->
          path = Path.join(dir, Path.basename(src) |> String.replace("-", "_"))
          File.cp!(src, path)

          case Muro.emit_rust(path) do
            {:ok, [rs]} -> [rs]
            {:error, _} -> []
          end
        end)

      assert length(emitted) >= 3
      with_module = Enum.filter(emitted, &(File.read!(&1) =~ "pub mod muro__choreographies"))
      assert length(with_module) >= 3

      for rs <- emitted do
        source = File.read!(rs)
        refute source =~ "unsafe", rs
        assert rustc_lib!(dir, Path.basename(rs)) == :ok, rs
      end
    end

    test "a binary host that uses nothing from the module compiles with -D warnings" do
      dir = tmp_dir()
      write_book!(dir, "proto.muro", @book)

      {out, status} =
        host_status(dir, """
        #[path = "proto.rs"]
        mod proto;
        fn main() {}
        """)

      assert status == 0, out
      refute out =~ "warning"
    end

    test "a binary host that uses only the short names compiles with -D warnings" do
      dir = tmp_dir()
      write_book!(dir, "proto.muro", @book)

      {out, status} =
        host_status(dir, """
        #[path = "proto.rs"]
        mod proto;
        use proto::muro__choreographies::shop::seller::{Branch1Next, Seller};
        use proto::muro__choreographies::shop::Choice1;
        use proto::muro__choreographies::Maybe;
        fn main() {
            match Seller::start().recv(&1).send(&Maybe::Nothing).branch(Choice1::Leave) {
                Branch1Next::Leave(s) => s.recv().finish(),
                Branch1Next::Buy(s) => s.recv().finish(),
                Branch1Next::Haggle(s) => s.recv(&0).finish(),
            }
        }
        """)

      assert status == 0, out
      refute out =~ "warning"
    end

    test "a step the role does not take at this position does not compile" do
      assert_rejected(
        """
        fn main() {
            ShopBuyer::start().recv(&Maybe::Nothing).finish();
        }
        """,
        "E0599"
      )
    end

    test "a state already stepped cannot be stepped again" do
      assert_rejected(
        """
        fn main() {
            let s = ShopBuyer::start();
            let a = s.send(&1);
            let b = s.send(&2);
            let _ = (a, b);
        }
        """,
        "E0382"
      )
    end

    test "a state is not Clone" do
      assert_rejected(
        """
        fn main() {
            let s = ShopBuyer::start();
            let t = s.clone();
            let _ = (s.send(&1), t.send(&1));
        }
        """,
        "E0599"
      )
    end

    test "a match that skips a branch arm does not compile" do
      assert_rejected(
        """
        fn main() {
            let c = ShopBuyer::start().send(&1).recv(&Maybe::Nothing);
            match c.choose(ShopChoice1::Buy) {
                ShopBuyerChoose1Next::Buy(s) => { let _ = s.send(&(1, Bit::B0)); }
                ShopBuyerChoose1Next::Haggle(s) => { let _ = s.send(&1); }
            }
        }
        """,
        "E0004"
      )
    end

    test "a state whose next step is dropped is a compile error under -D warnings" do
      assert_rejected(
        """
        fn main() {
            let s = ShopBuyer::start();
            s.send(&1);
        }
        """,
        "must be used",
        "a choreography state is a step the participant still owes"
      )
    end

    test "a finished role dropped without finish() is a compile error under -D warnings" do
      assert_rejected(
        """
        fn main() {
            ShopBuyer::start().send(&1).recv(&Maybe::Nothing).leave().send();
        }
        """,
        "must be used",
        "a finished participant is closed with finish()"
      )
    end

    test "a state cannot be built from outside the module" do
      assert_rejected(
        """
        fn main() {
            let s = ShopBuyerDone { _end: () };
            s.finish();
        }
        """,
        "E0451"
      )
    end

    test "a state cannot be built from the short names either" do
      assert_rejected(
        """
        fn main() {
            let s = shop::buyer::Done { _end: () };
            s.finish();
        }
        """,
        "E0451"
      )
    end

    test "a message sent with the wrong payload type does not compile" do
      assert_rejected(
        """
        fn main() {
            let _ = ShopBuyer::start().send(&Bit::B0);
        }
        """,
        "E0308"
      )
    end

    test "an arm of another choreography does not compile" do
      assert_rejected(
        """
        fn main() {
            let _ = ShopBuyer::start().send(&1).recv(&Maybe::Nothing).choose(OddChoice1::Finish);
        }
        """,
        "E0308"
      )
    end
  end

  # A host that opens the choreography module and must be rejected.
  defp assert_rejected(body, code, text \\ nil) do
    dir = tmp_dir()
    write_book!(dir, "proto.muro", @book)

    {out, status} =
      host_status(dir, """
      #[path = "proto.rs"]
      mod proto;
      use proto::muro__choreographies::*;
      #{body}
      """)

    assert status != 0, out
    assert out =~ code, out
    if text, do: assert(out =~ text, out)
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
    dir = Path.join(System.tmp_dir!(), "muro_rust_choreo_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
