defmodule Muro.LowerRustRoundtripTest do
  use ExUnit.Case, async: false

  # Resolved when this file is compiled. A missing rustc skips the live
  # compilation and execution tests while still checking lowering, Muro
  # type-checking, Rust code emission, and Rust test emission.
  @rustc (
           path =
             System.find_executable("rustc") ||
               Path.join(System.user_home!(), ".cargo/bin/rustc")

           if is_binary(path) and File.regular?(path), do: path, else: nil
         )

  @rustc_skip if(@rustc, do: false, else: "rustc is not available")

  @examples ~w(traffic point lookup int_list tree)

  describe "lower, check, and emit pipeline (no rustc required)" do
    for name <- @examples do
      test "#{name}: lowers, checks, emits Rust, and emits Rust tests with zero skips" do
        dir = tmp_dir()
        name = unquote(name)
        muro_path = Path.join(dir, "#{name}.muro")

        assert {:ok, lowered} =
                 Muro.Lower.lower_file("examples/lower-rust/#{name}.rs",
                   from: "rust",
                   laws: "examples/lower-rust/#{name}.laws"
                 )

        File.write!(muro_path, lowered)
        assert :ok = Muro.check_file(muro_path)
        assert {:ok, [rust_path]} = Muro.emit_rust(muro_path)
        assert File.regular?(rust_path)

        assert {:ok, %{source: test_src, skips: [], tests: count}} =
                 Muro.emit_rust_test(muro_path)

        assert count > 0
        assert test_src =~ "#[test]"
      end
    end
  end

  describe "live emitted Rust tests (rustc --test)" do
    for name <- @examples do
      @tag skip: @rustc_skip
      test "#{name}: emitted Rust tests compile and pass with rustc --test" do
        dir = tmp_dir()
        name = unquote(name)
        muro_path = Path.join(dir, "#{name}.muro")
        test_path = Path.join(dir, "#{name}_test.rs")
        bin_path = Path.join(dir, "#{name}_test_bin")

        assert {:ok, lowered} =
                 Muro.Lower.lower_file("examples/lower-rust/#{name}.rs",
                   from: "rust",
                   laws: "examples/lower-rust/#{name}.laws"
                 )

        File.write!(muro_path, lowered)
        assert {:ok, [_rust_path]} = Muro.emit_rust(muro_path)
        assert {:ok, %{source: test_src, skips: []}} = Muro.emit_rust_test(muro_path)
        File.write!(test_path, test_src)

        {out, status} =
          System.cmd(@rustc, ["--edition", "2021", "--test", test_path, "-o", bin_path],
            stderr_to_stdout: true
          )

        assert status == 0, "rustc --test failed for #{name}:\n#{out}"

        {run_out, run_status} = System.cmd(bin_path, [], stderr_to_stdout: true)
        assert run_status == 0, "emitted Rust tests failed for #{name}:\n#{run_out}"
        assert run_out =~ "0 failed"
      end
    end
  end

  describe "behavioural round-trip: original Rust vs lowered-then-emitted Rust" do
    @tag skip: @rustc_skip
    test "traffic: original and round-tripped Rust agree on every Light and bool input" do
      driver = """
      #![allow(unused)]
      #[path = "orig.rs"]
      mod orig;
      #[path = "emitted.rs"]
      mod emitted;

      fn to_emitted_light(l: orig::Light) -> emitted::Light {
          match l {
              orig::Light::Red => emitted::lightzdred(),
              orig::Light::Yellow => emitted::lightzdyellow(),
              orig::Light::Green => emitted::lightzdgreen(),
          }
      }

      fn to_emitted_signal(s: orig::Signal) -> emitted::Signal {
          match s {
              orig::Signal::Stop => emitted::signalzdstop(),
              orig::Signal::Caution => emitted::signalzdcaution(),
              orig::Signal::Go => emitted::signalzdgo(),
          }
      }

      fn main() {
          let lights = [orig::Light::Red, orig::Light::Yellow, orig::Light::Green];
          for l in lights {
              assert_eq!(
                  to_emitted_light(orig::next_light(l)),
                  emitted::nextzdlight(to_emitted_light(l)),
              );
              assert_eq!(
                  to_emitted_signal(orig::to_signal(l)),
                  emitted::tozdsignal(to_emitted_light(l)),
              );
              for emerg in [false, true] {
                  assert_eq!(
                      orig::can_proceed(l, emerg),
                      emitted::canzdproceed(to_emitted_light(l), emerg),
                  );
              }
          }
          println!("ok");
      }
      """

      assert "ok\n" == run_roundtrip!("traffic", driver)
    end

    @tag skip: @rustc_skip
    test "point: original and round-tripped Rust agree across boundary integers, overflow, and div-by-zero" do
      driver = """
      #![allow(unused)]
      #[path = "orig.rs"]
      mod orig;
      #[path = "emitted.rs"]
      mod emitted;

      fn to_emitted_point(p: orig::Point) -> emitted::Point {
          emitted::mkzdpoint(p.x, p.y)
      }

      fn main() {
          assert_eq!(orig::ORIGIN_X, emitted::originzdx());

          let i64s = [i64::MIN, i64::MIN + 1, -100, -1, 0, 1, 42, i64::MAX - 1, i64::MAX];
          for &x in &i64s {
              for &y in &i64s {
                  let p = orig::Point { x, y };
                  let ep = to_emitted_point(p);
                  assert_eq!(orig::get_x(p), emitted::getzdx(ep.clone()));
                  assert_eq!(orig::get_y(p), emitted::getzdy(ep.clone()));
                  assert_eq!(to_emitted_point(orig::set_x(p, y)), emitted::setzdx(ep.clone(), y));
                  assert_eq!(to_emitted_point(orig::set_y(p, x)), emitted::setzdy(ep.clone(), x));
                  assert_eq!(
                      to_emitted_point(orig::translate(p, y, x)),
                      emitted::translate(ep.clone(), y, x),
                  );
                  let (sy, sx) = orig::swap_coords(p);
                  assert_eq!(emitted::muro__pair(sy, sx), emitted::swapzdcoords(ep));
                  assert_eq!(orig::safe_div_i64(x, y), emitted::safezddivzdi64(x, y));
              }
              assert_eq!(orig::neg_wrap_i64(x), emitted::negzdwrapzdi64(x));
          }

          let u64s = [0u64, 1, 2, 10, u64::MAX - 1, u64::MAX];
          for &a in &u64s {
              for &b in &u64s {
                  assert_eq!(
                      orig::span_width(orig::Span(a, b)),
                      emitted::spanzdwidth(emitted::mkzdspan(a, b)),
                  );
                  assert_eq!(orig::add_wrap_u64(a, b), emitted::addzdwrapzdu64(a, b));
                  assert_eq!(orig::add_checked_u64(a, b), emitted::addzdcheckedzdu64(a, b));
              }
          }

          for c in [0u8, 1, 2, 127, 254, 255] {
              assert_eq!(orig::tag_code(c), emitted::tagzdcode(c));
          }
          println!("ok");
      }
      """

      assert "ok\n" == run_roundtrip!("point", driver)
    end

    @tag skip: @rustc_skip
    test "lookup: original and round-tripped Rust agree on all Entry and Lookup combinations" do
      driver = """
      #![allow(unused)]
      #[path = "orig.rs"]
      mod orig;
      #[path = "emitted.rs"]
      mod emitted;

      fn to_emitted_entry(e: orig::Entry) -> emitted::Entry {
          match e {
              orig::Entry::Empty => emitted::entryzdempty(),
              orig::Entry::Found(v) => emitted::entryzdfound(v),
              orig::Entry::Denied(c) => emitted::entryzddenied(c),
          }
      }

      fn to_emitted_lookup(l: orig::Lookup) -> emitted::Lookup {
          match l {
              orig::Lookup::Ok { value, fresh } => emitted::lookupzdok(value, fresh),
              orig::Lookup::Missing => emitted::lookupzdmissing(),
              orig::Lookup::Failed(c) => emitted::lookupzdfailed(c),
          }
      }

      fn main() {
          let entries = [
              orig::Entry::Empty,
              orig::Entry::Found(0),
              orig::Entry::Found(42),
              orig::Entry::Found(u64::MAX),
              orig::Entry::Denied(0),
              orig::Entry::Denied(40),
              orig::Entry::Denied(255),
          ];

          for p in entries {
              for fb in entries {
                  let ores = orig::resolve(p, fb);
                  let eres = emitted::resolve(to_emitted_entry(p), to_emitted_entry(fb));
                  assert_eq!(to_emitted_lookup(ores), eres);

                  for def in [0u64, 99, u64::MAX] {
                      assert_eq!(orig::unwrap_or(ores, def), emitted::unwrapzdor(eres.clone(), def));
                  }
                  assert_eq!(orig::is_ok(ores), emitted::iszdok(eres.clone()));
                  assert_eq!(orig::error_code(ores), emitted::errorzdcode(eres));
              }
          }
          println!("ok");
      }
      """

      assert "ok\n" == run_roundtrip!("lookup", driver)
    end

    @tag skip: @rustc_skip
    test "int_list: original and round-tripped Rust agree on empty, singleton, and multi-element lists" do
      driver = """
      #![allow(unused)]
      #[path = "orig.rs"]
      mod orig;
      #[path = "emitted.rs"]
      mod emitted;

      fn from_slice_orig(xs: &[u64]) -> orig::IntList {
          let mut acc = orig::IntList::Nil;
          for &v in xs.iter().rev() {
              acc = orig::IntList::Cons(v, Box::new(acc));
          }
          acc
      }

      fn to_emitted_list(xs: &orig::IntList) -> emitted::IntList {
          match xs {
              orig::IntList::Nil => emitted::intzdlistzdnil(),
              orig::IntList::Cons(h, t) => emitted::intzdlistzdcons(*h, to_emitted_list(t)),
          }
      }

      fn main() {
          let cases: [&[u64]; 5] = [
              &[],
              &[0],
              &[10, 20],
              &[u64::MAX, 1, 5],
              &[1, 2, 3, 4, 5],
          ];

          for xs_slice in cases {
              let oxs = from_slice_orig(xs_slice);
              let exs = to_emitted_list(&oxs);
              assert_eq!(orig::len(oxs.clone()), emitted::len(exs.clone()));
              assert_eq!(orig::sum(oxs.clone()), emitted::sum(exs.clone()));

              for target in [0u64, 1, 3, 20, 99, u64::MAX] {
                  assert_eq!(
                      orig::contains(oxs.clone(), target),
                      emitted::contains(exs.clone(), target),
                  );
              }

              for ys_slice in cases {
                  let oys = from_slice_orig(ys_slice);
                  let eys = to_emitted_list(&oys);
                  let oapp = orig::append(oxs.clone(), oys);
                  let eapp = emitted::append(exs.clone(), eys);
                  assert_eq!(to_emitted_list(&oapp), eapp);
              }
          }
          println!("ok");
      }
      """

      assert "ok\n" == run_roundtrip!("int_list", driver)
    end

    @tag skip: @rustc_skip
    test "tree: original and round-tripped Rust agree on leaf and nested binary trees" do
      driver = """
      #![allow(unused)]
      #[path = "orig.rs"]
      mod orig;
      #[path = "emitted.rs"]
      mod emitted;

      fn to_emitted_tree(t: &orig::Tree) -> emitted::Tree {
          match t {
              orig::Tree::Leaf(v) => emitted::treezdleaf(*v),
              orig::Tree::Node(l, r) => emitted::treezdnode(to_emitted_tree(l), to_emitted_tree(r)),
          }
      }

      fn leaf(v: u32) -> orig::Tree { orig::Tree::Leaf(v) }
      fn node(l: orig::Tree, r: orig::Tree) -> orig::Tree { orig::Tree::Node(Box::new(l), Box::new(r)) }

      fn main() {
          let trees = [
              leaf(0),
              leaf(42),
              leaf(u32::MAX),
              node(leaf(1), leaf(2)),
              node(leaf(u32::MAX), node(leaf(1), leaf(10))),
              node(node(leaf(1), leaf(2)), node(leaf(3), node(leaf(4), leaf(5)))),
          ];

          for t in trees {
              let et = to_emitted_tree(&t);
              assert_eq!(orig::count_leaves(t.clone()), emitted::countzdleaves(et.clone()));
              assert_eq!(orig::sum_leaves(t.clone()), emitted::sumzdleaves(et.clone()));
              let om = orig::mirror(t);
              let em = emitted::mirror(et);
              assert_eq!(to_emitted_tree(&om), em);
          }
          println!("ok");
      }
      """

      assert "ok\n" == run_roundtrip!("tree", driver)
    end
  end

  defp run_roundtrip!(name, driver_src) do
    dir = tmp_dir()
    orig_path = Path.join(dir, "orig.rs")
    muro_path = Path.join(dir, "emitted.muro")
    driver_path = Path.join(dir, "driver.rs")
    bin_path = Path.join(dir, "driver_bin")

    File.cp!("examples/lower-rust/#{name}.rs", orig_path)

    assert {:ok, lowered} =
             Muro.Lower.lower_file(orig_path,
               from: "rust",
               laws: "examples/lower-rust/#{name}.laws"
             )

    File.write!(muro_path, lowered)
    assert :ok = Muro.check_file(muro_path)
    assert {:ok, [emitted_path]} = Muro.emit_rust(muro_path)
    assert Path.basename(emitted_path) == "emitted.rs"

    File.write!(driver_path, driver_src)

    {compile_out, compile_status} =
      System.cmd(@rustc, ["--edition", "2021", driver_path, "-o", bin_path],
        stderr_to_stdout: true
      )

    assert compile_status == 0, "rustc round-trip compile failed for #{name}:\n#{compile_out}"

    {run_out, run_status} = System.cmd(bin_path, [], stderr_to_stdout: true)
    assert run_status == 0, "round-trip driver failed for #{name}:\n#{run_out}"
    run_out
  end

  defp tmp_dir do
    dir = Path.join(System.tmp_dir!(), "muro_lower_rt_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
