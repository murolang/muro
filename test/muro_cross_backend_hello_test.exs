defmodule Muro.CrossBackendHelloTest do
  @moduledoc """
  End-to-end, round-trip, reference-agreement, tamper, and live GPU tests for
  the cross-backend hello world demo (`examples/cross_backend_hello.muro` and
  `scripts/cross_backend_hello.exs`).

  Tested, not certified. Certification of cross-backend execution through
  implementation towers is tracked in issue #679 after #673.
  """

  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  Code.require_file("../scripts/cross_backend_hello/tour.ex", __DIR__)

  alias Muro.CrossBackendHello

  @book "examples/cross_backend_hello.muro"

  setup_all do
    {:ok, env} = CrossBackendHello.prepare(book: @book, gpu: false)

    on_exit(fn ->
      CrossBackendHello.cleanup(env)
    end)

    %{env: env}
  end

  test "examples/cross_backend_hello.muro checks with zero axioms and emits cleanly on Elixir, C, Rust, and WGSL" do
    assert :ok = Muro.check_file(@book)

    check_out = capture_io(fn -> Mix.Tasks.Muro.Check.run([@book]) end)
    assert check_out =~ "All terms check. Design rule: evidence never becomes a run."
    refute check_out =~ "depends on"

    dir = tmp_dir("emit_all")
    copy_book = Path.join(dir, "cross_backend_hello.muro")
    File.cp!(@book, copy_book)

    # 1. Elixir emitter
    ex_out =
      capture_io(fn -> Mix.Tasks.Muro.Emit.run([copy_book, "--backend", "elixir"]) end)

    assert ex_out =~ "def stepVec("
    assert ex_out =~ "def helloWord"
    assert ex_out =~ "def phaseName("
    assert ex_out =~ "def stepAt("
    refute ex_out =~ "phase-roundtrip"
    refute ex_out =~ "stepAt-5"

    # 2. C emitter (standalone C11 without -lm)
    c_out = capture_io(fn -> Mix.Tasks.Muro.Emit.run([copy_book, "--backend", "c"]) end)
    h_path = Path.join(dir, "cross_backend_hello.h")
    c_path = Path.join(dir, "cross_backend_hello.c")
    assert c_out =~ h_path
    assert c_out =~ c_path
    h_src = File.read!(h_path)
    c_src = File.read!(c_path)
    assert h_src =~ "Vec *stepVec(Vec *xs, Vec *ys);"
    assert h_src =~ "muro__str helloWord(void);"
    assert h_src =~ "muro__str phaseName(Phase p);"
    refute c_src =~ "#include <math.h>"
    refute h_src =~ "phase-roundtrip"

    # 3. Rust emitter
    rs_out = capture_io(fn -> Mix.Tasks.Muro.Emit.run([copy_book, "--backend", "rust"]) end)
    rs_path = Path.join(dir, "cross_backend_hello.rs")
    assert rs_out =~ rs_path
    rs_src = File.read!(rs_path)
    assert rs_src =~ "pub fn stepVec(xs: Vec, ys: Vec) -> Vec"
    assert rs_src =~ "pub fn helloWord() -> muro__str"
    assert rs_src =~ "pub fn phaseName(p: Phase) -> muro__str"
    refute rs_src =~ "phase-roundtrip"

    # 4. WGSL emitter (--out DIR writes shader + wgpu crate bound to session device)
    wgsl_dir = Path.join(dir, "wgsl")

    wgsl_out =
      capture_io(fn ->
        Mix.Tasks.Muro.Emit.run([copy_book, "--backend", "wgsl", "--out", wgsl_dir])
      end)

    shader_path = Path.join(wgsl_dir, "kernels/stepVec.wgsl")
    assert wgsl_out =~ shader_path
    assert File.exists?(shader_path)
    assert File.exists?(Path.join(wgsl_dir, "Cargo.toml"))
    lib_rs = File.read!(Path.join(wgsl_dir, "src/lib.rs"))

    assert lib_rs =~
             "pub fn stepVec(gpu: &Gpu, xs: &[f32], ys: &[f32]) -> Result<Vec<f32>, GpuError>"

    assert lib_rs =~ "pub mod muro__sessions"

    # Validate emitted WGSL shader with naga when cargo is present.
    if System.find_executable("cargo") do
      naga_root = Path.expand("test/support/naga_validate")

      {naga_out, naga_status} =
        System.cmd(
          "cargo",
          ["run", "--quiet", "--release", "--locked", "--", shader_path],
          cd: naga_root,
          stderr_to_stdout: true
        )

      assert naga_status == 0, "naga validation failed:\n#{naga_out}"
    end
  end

  test "mix muro.run agrees with Muro.IR.Eval on stepAt, helloWord, and phaseName", %{env: env} do
    assert {:ok, ~s("hello")} = Muro.Run.eval(@book, "helloWord", [])
    assert {:ok, ~s("greet")} = Muro.Run.eval(@book, "phaseName", ["pGreet"])
    assert {:ok, ~s("count")} = Muro.Run.eval(@book, "phaseName", ["pCount"])
    assert {:ok, ~s("relay")} = Muro.Run.eval(@book, "phaseName", ["pRelay"])
    assert {:ok, ~s("return")} = Muro.Run.eval(@book, "phaseName", ["pReturn"])

    expected = [
      {0, %{step: 0, phase: 0, checksum: 0}, "mState 0 pGreet 0"},
      {1, %{step: 1, phase: 1, checksum: 2}, "mState 1 pCount 2"},
      {2, %{step: 2, phase: 2, checksum: 6}, "mState 2 pRelay 6"},
      {3, %{step: 3, phase: 3, checksum: 12}, "mState 3 pReturn 12"},
      {4, %{step: 4, phase: 0, checksum: 20}, "mState 4 pGreet 20"},
      {5, %{step: 5, phase: 1, checksum: 26}, "mState 5 pCount 26"}
    ]

    Enum.reduce(expected, nil, fn {k, st, printed}, prev ->
      assert {:ok, ^printed} = Muro.Run.eval(@book, "stepAt", [Integer.to_string(k)])

      if prev != nil do
        assert {:ok, ^st} = CrossBackendHello.reference_step_vec(env.ir_funs, prev)
        assert {:ok, ^st} = CrossBackendHello.reference_step_word(env.ir_funs, prev)
      end

      st
    end)
  end

  test "first-order wire and F32 codecs round-trip across visited and boundary states", %{
    env: env
  } do
    visited =
      Enum.scan(1..12, CrossBackendHello.initial_state(), fn _, st ->
        {:ok, next_st} = CrossBackendHello.reference_step_vec(env.ir_funs, st)
        next_st
      end)

    boundary = [
      %{step: 0, phase: 0, checksum: 0},
      %{step: 16_777_215, phase: 3, checksum: 16_777_215},
      %{step: 1_000_000, phase: 2, checksum: 42}
    ]

    for st <- [CrossBackendHello.initial_state() | visited] ++ boundary do
      assert {:ok, raw} = CrossBackendHello.encode_state(st)
      assert byte_size(raw) == 20
      assert {:ok, ^st} = CrossBackendHello.decode_state(raw)

      assert {:ok, hex} = CrossBackendHello.encode_hex(st)
      assert byte_size(hex) == 40
      assert {:ok, ^st} = CrossBackendHello.decode_hex(hex)

      assert {:ok, bits} = CrossBackendHello.state_to_f32_bits(st)
      assert length(bits) == 3
      assert {:ok, ^st} = CrossBackendHello.f32_bits_to_state(bits)

      assert {:ok, ^hex} = CrossBackendHello.verify_roundtrip(st)
    end
  end

  test "end-to-end CPU tour runs BEAM -> C -> Rust -> BEAM, verifies every hop, and reports GPU skipped",
       %{env: env} do
    assert {:ok, report} = CrossBackendHello.run_tour(env: env, gpu: false, steps_per_hop: 1)

    assert report.initial_state == %{step: 0, phase: 0, checksum: 0}
    assert report.initial_phase_name == "greet"
    assert report.final_state == %{step: 4, phase: 0, checksum: 20}
    assert report.final_phase_name == "greet"
    assert report.steps_checked == 4
    assert report.roundtrips_checked == 4
    refute report.gpu_ran?

    assert Enum.map(report.hops, &{&1.target, &1.status, &1.out_state}) == [
             {:beam, :ok, %{step: 1, phase: 1, checksum: 2}},
             {:c, :ok, %{step: 2, phase: 2, checksum: 6}},
             {:rust, :ok, %{step: 3, phase: 3, checksum: 12}},
             {:gpu, :skipped, %{step: 3, phase: 3, checksum: 12}},
             {:beam_return, :ok, %{step: 4, phase: 0, checksum: 20}}
           ]

    text = CrossBackendHello.format_report(report)
    assert text =~ "hello from BEAM, step 1 (phase=count, checksum=2)"
    assert text =~ "hello from C, step 2 (phase=relay, checksum=6)"
    assert text =~ "hello from Rust, step 3 (phase=return, checksum=12)"
    assert text =~ "continuing BEAM -> C -> Rust -> BEAM"
    assert text =~ "hello from BEAM, step 4 (phase=greet, checksum=20)"
    assert text =~ "tested, not certified"
    assert text =~ "#679"
    assert text =~ "#673"

    # Cross-check final state against mix muro.run stepAt 4.
    assert {:ok, "mState 4 pGreet 20"} = Muro.Run.eval(@book, "stepAt", ["4"])

    # Multi-step hops (2 steps per target, 8 total steps) also agree step-by-step.
    assert {:ok, report2} = CrossBackendHello.run_tour(env: env, gpu: false, steps_per_hop: 2)
    assert report2.final_state == %{step: 8, phase: 0, checksum: 56}
    assert report2.steps_checked == 8
    assert report2.roundtrips_checked == 4
    assert {:ok, "mState 8 pGreet 56"} = Muro.Run.eval(@book, "stepAt", ["8"])

    # When no GPU adapter is present under gpu: :auto, the tour still runs BEAM -> C -> Rust -> BEAM.
    no_adapter_env = %{env | gpu: {:unavailable, "no adapter found"}}
    assert {:ok, fallback} = CrossBackendHello.run_tour(env: no_adapter_env, gpu: :auto)
    assert fallback.final_state == %{step: 4, phase: 0, checksum: 20}
    refute fallback.gpu_ran?
    assert CrossBackendHello.format_report(fallback) =~ "skipped: no adapter found"
    assert CrossBackendHello.format_report(fallback) =~ "BEAM -> C -> Rust -> BEAM"

    # Explicit gpu: true errors when no GPU adapter is available.
    assert {:error, {:gpu_unavailable, "no adapter found"}} =
             CrossBackendHello.run_tour(env: no_adapter_env, gpu: true)
  end

  test "report initial/final phase labels and hop lines use emitted helloWord and phaseName from the book" do
    dir = tmp_dir("custom_book")
    custom_book = Path.join(dir, "cross_backend_hello.muro")

    custom_src =
      @book
      |> File.read!()
      |> String.replace(~s("hello"), ~s("hola"))
      |> String.replace(~s("greet"), ~s("phaseA"))
      |> String.replace(~s("count"), ~s("phaseB"))
      |> String.replace(~s("relay"), ~s("phaseC"))
      |> String.replace(~s("return"), ~s("phaseD"))

    File.write!(custom_book, custom_src)

    assert {:ok, report} =
             CrossBackendHello.run_tour(book: custom_book, gpu: false, steps_per_hop: 1)

    assert report.initial_phase_name == "phaseA"
    assert report.final_phase_name == "phaseA"

    text = CrossBackendHello.format_report(report)
    assert text =~ "Initial state: step=0 phase=phaseA checksum=0"
    assert text =~ "hola from BEAM, step 1 (phase=phaseB, checksum=2)"
    assert text =~ "hola from C, step 2 (phase=phaseC, checksum=6)"
    assert text =~ "hola from Rust, step 3 (phase=phaseD, checksum=12)"
    assert text =~ "hola from BEAM, step 4 (phase=phaseA, checksum=20)"
    assert text =~ "Final state returned to BEAM: step=4 phase=phaseA checksum=20"
    refute text =~ "phase=greet"
    refute text =~ "phase=count"
    refute text =~ "hello from"

    assert {:ok, report_b} =
             CrossBackendHello.run_tour(
               book: custom_book,
               gpu: false,
               steps_per_hop: 1,
               initial_state: %{step: 0, phase: 1, checksum: 0}
             )

    assert report_b.initial_phase_name == "phaseB"
    assert report_b.final_phase_name == "phaseB"
    text_b = CrossBackendHello.format_report(report_b)
    assert text_b =~ "Initial state: step=0 phase=phaseB checksum=0"

    assert text_b =~
             "Final state returned to BEAM: step=4 phase=phaseB checksum=#{report_b.final_state.checksum}"
  end

  test "GPU skip detection requires status 2 and no-adapter text, and gpu: true errors when unavailable",
       %{env: env} do
    dir = tmp_dir("gpu_skip_policy")

    write_script = fn name, body ->
      path = Path.join(dir, name)
      File.write!(path, "#!/bin/sh\n" <> body)
      File.chmod!(path, 0o755)
      path
    end

    no_adapter_2 =
      write_script.("no_adapter_2.sh", ~s(echo "skipped: no adapter found" >&2\nexit 2\n))

    no_adapter_1 =
      write_script.("no_adapter_1.sh", ~s(echo "skipped: no adapter found" >&2\nexit 1\n))

    other_err_2 =
      write_script.("other_err_2.sh", ~s(echo "gpu_hop: wgpu error: device lost" >&2\nexit 2\n))

    env_skip = %{env | gpu: {:ok, no_adapter_2}}
    assert {:ok, fallback} = CrossBackendHello.run_tour(env: env_skip, gpu: :auto)
    refute fallback.gpu_ran?
    assert fallback.final_state == %{step: 4, phase: 0, checksum: 20}
    assert CrossBackendHello.format_report(fallback) =~ "skipped: no adapter found"

    assert {:error, {:gpu_unavailable, "no adapter found"}} =
             CrossBackendHello.run_tour(env: env_skip, gpu: true)

    assert {:ok, disabled} = CrossBackendHello.run_tour(env: env_skip, gpu: false)
    refute disabled.gpu_ran?
    assert CrossBackendHello.format_report(disabled) =~ "skipped (--no-gpu"

    # Exit status 1 with no-adapter text must fail, not skip.
    assert {:error, {:hop_failed, :gpu, 1, "skipped: no adapter found"}} =
             CrossBackendHello.run_tour(env: %{env | gpu: {:ok, no_adapter_1}}, gpu: :auto)

    # Exit status 2 without no-adapter text must fail, not skip.
    assert {:error, {:hop_failed, :gpu, 2, "gpu_hop: wgpu error: device lost"}} =
             CrossBackendHello.run_tour(env: %{env | gpu: {:ok, other_err_2}}, gpu: :auto)
  end

  test "single-command runner script runs the CPU tour cleanly" do
    {out, status} =
      System.cmd(
        "mix",
        ["run", "--no-compile", "scripts/cross_backend_hello.exs", "--no-gpu"],
        stderr_to_stdout: true
      )

    assert status == 0, out
    assert out =~ "hello from BEAM, step 1"
    assert out =~ "hello from C, step 2"
    assert out =~ "hello from Rust, step 3"
    assert out =~ "hello from BEAM, step 4"
    assert out =~ "4/4 steps matched"
    assert out =~ "tested, not certified"
  end

  test "tamper checks reject corrupted encoded states on BEAM, C, and Rust", %{env: env} do
    {:ok, valid_raw} = CrossBackendHello.encode_state(%{step: 1, phase: 1, checksum: 2})
    valid_hex = Base.encode16(valid_raw, case: :lower)

    # Bad magic, bad version, truncated, extra trailing byte, invalid phase (4), step > 2^24 - 1
    bad_magic = <<"BAD1", 1::little-32, 1::little-32, 1::little-32, 2::little-32>>
    bad_ver = <<"MCH1", 2::little-32, 1::little-32, 1::little-32, 2::little-32>>
    truncated = binary_part(valid_raw, 0, 19)
    extra_byte = valid_raw <> <<0>>
    bad_phase = <<"MCH1", 1::little-32, 1::little-32, 4::little-32, 2::little-32>>
    bad_step = <<"MCH1", 1::little-32, 16_777_216::little-32, 1::little-32, 2::little-32>>
    bad_chk = <<"MCH1", 1::little-32, 1::little-32, 1::little-32, 16_777_216::little-32>>

    assert {:error, {:bad_magic, "BAD1", 20}} = CrossBackendHello.decode_state(bad_magic)
    assert {:error, {:bad_version, 2}} = CrossBackendHello.decode_state(bad_ver)
    assert {:error, {:bad_wire_length, 19}} = CrossBackendHello.decode_state(truncated)
    assert {:error, {:bad_wire_length, 21}} = CrossBackendHello.decode_state(extra_byte)
    assert {:error, {:phase_out_of_range, 4}} = CrossBackendHello.decode_state(bad_phase)
    assert {:error, {:step_out_of_range, 16_777_216}} = CrossBackendHello.decode_state(bad_step)

    assert {:error, {:checksum_out_of_range, 16_777_216}} =
             CrossBackendHello.decode_state(bad_chk)

    assert {:error, {:invalid_hex, _}} =
             CrossBackendHello.decode_hex("zzzz" <> String.slice(valid_hex, 4, 36))

    # Corrupted F32 lanes: wrong arity, NaN, Inf, -0.0, negative, fractional, phase out of range
    assert {:error, {:bad_f32_lanes, _}} = CrossBackendHello.f32_bits_to_state([0, 0])

    assert {:error, {:non_finite_f32, 0x7FC0_0000}} =
             CrossBackendHello.f32_bits_to_state([0x7FC0_0000, 0, 0])

    assert {:error, {:non_finite_f32, 0x7F80_0000}} =
             CrossBackendHello.f32_bits_to_state([0x7F80_0000, 0, 0])

    assert {:error, {:negative_or_neg_zero_f32, 0x8000_0000}} =
             CrossBackendHello.f32_bits_to_state([0x8000_0000, 0, 0])

    <<neg_one::unsigned-32-native>> = <<-1.0::float-32-native>>
    <<frac::unsigned-32-native>> = <<1.5::float-32-native>>
    <<four::unsigned-32-native>> = <<4.0::float-32-native>>

    assert {:error, {:negative_or_neg_zero_f32, ^neg_one}} =
             CrossBackendHello.f32_bits_to_state([neg_one, 0, 0])

    assert {:error, {:non_integer_f32, _, ^frac}} =
             CrossBackendHello.f32_bits_to_state([frac, 0, 0])

    assert {:error, {:phase_out_of_range, 4}} = CrossBackendHello.f32_bits_to_state([0, four, 0])

    # Compiled C and Rust hop binaries directly reject every corrupted wire frame.
    corrupt_hexes = [
      Base.encode16(bad_magic, case: :lower),
      Base.encode16(bad_ver, case: :lower),
      Base.encode16(truncated, case: :lower),
      Base.encode16(extra_byte, case: :lower),
      Base.encode16(bad_phase, case: :lower),
      Base.encode16(bad_step, case: :lower),
      "not-valid-hex"
    ]

    for bin <- [env.c_bin, env.rust_bin], bad_hex <- corrupt_hexes do
      {_out, status} = System.cmd(bin, [bad_hex, "1"], stderr_to_stdout: true)
      assert status != 0, "#{bin} unexpectedly accepted corrupted wire #{bad_hex}"
    end

    # Corrupted wire injected at any hop boundary fails the tour.
    bad_phase_hex = Base.encode16(bad_phase, case: :lower)

    for target <- [:beam, :c, :rust, :beam_return] do
      assert {:error, _} =
               CrossBackendHello.run_tour(
                 env: env,
                 gpu: false,
                 tamper: %{target: target, kind: {:corrupt_wire, bad_phase_hex}}
               )
    end
  end

  test "tamper checks detect receiver decode mismatch and wrong hop results", %{env: env} do
    # Receiver decoded state disagrees with sender state.
    for target <- [:c, :rust] do
      assert {:error, {:receiver_decode_mismatch, ^target, _expected, _got}} =
               CrossBackendHello.run_tour(
                 env: env,
                 gpu: false,
                 tamper: %{target: target, kind: :corrupt_decoded_in}
               )
    end

    # Wrong step result from any hop disagrees with the Muro.IR.Eval reference.
    for target <- [:beam, :c, :rust, :beam_return] do
      assert {:error, {:hop_result_mismatch, ^target, 1, expected, got}} =
               CrossBackendHello.run_tour(
                 env: env,
                 gpu: false,
                 tamper: %{target: target, kind: :corrupt_result}
               )

      assert got.checksum == expected.checksum + 1
    end

    # Final wire state disagrees with the hop's last step state.
    for target <- [:c, :rust] do
      assert {:error, {:final_step_mismatch, ^target, _step_st, _final_st}} =
               CrossBackendHello.run_tour(
                 env: env,
                 gpu: false,
                 tamper: %{target: target, kind: :corrupt_final}
               )
    end
  end

  test "tamper checks reject mismatched external hop display text on C and Rust", %{env: env} do
    # Tamper hook alters phase text while leaving wire state untouched.
    for target <- [:c, :rust] do
      assert {:error, {:hop_display_text_mismatch, ^target, 1, expected, got}} =
               CrossBackendHello.run_tour(
                 env: env,
                 gpu: false,
                 tamper: %{target: target, kind: :corrupt_display_text}
               )

      assert got != expected

      assert {:error, {:hop_display_text_mismatch, ^target, 1, ^expected, "bogus display"}} =
               CrossBackendHello.run_tour(
                 env: env,
                 gpu: false,
                 tamper: %{target: target, kind: {:corrupt_display_text, "bogus display"}}
               )
    end

    # Real external stdout tampering of greeting word and phase name with intact wire hex.
    dir = tmp_dir("tamper_display")

    wrap_sed = fn name, bin, sed_expr ->
      wrapper = Path.join(dir, name)

      File.write!(wrapper, """
      #!/bin/sh
      set -e
      "#{bin}" "$@" | sed '#{sed_expr}'
      """)

      File.chmod!(wrapper, 0o755)
      wrapper
    end

    c_bad_greet = wrap_sed.("c_bad_greet.sh", env.c_bin, "s/hello from C/bogus from C/")
    c_bad_phase = wrap_sed.("c_bad_phase.sh", env.c_bin, "s/phase=relay/phase=wrong/")
    r_bad_greet = wrap_sed.("r_bad_greet.sh", env.rust_bin, "s/hello from Rust/bogus from Rust/")
    r_bad_phase = wrap_sed.("r_bad_phase.sh", env.rust_bin, "s/phase=return/phase=wrong/")

    assert {:error, {:hop_display_text_mismatch, :c, 1, expected_c, got_c_greet}} =
             CrossBackendHello.run_tour(env: %{env | c_bin: c_bad_greet}, gpu: false)

    assert expected_c == "hello from C, step 2 (phase=relay, checksum=6)"
    assert got_c_greet == "bogus from C, step 2 (phase=relay, checksum=6)"

    assert {:error, {:hop_display_text_mismatch, :c, 1, ^expected_c, got_c_phase}} =
             CrossBackendHello.run_tour(env: %{env | c_bin: c_bad_phase}, gpu: false)

    assert got_c_phase == "hello from C, step 2 (phase=wrong, checksum=6)"

    assert {:error, {:hop_display_text_mismatch, :rust, 1, expected_r, got_r_greet}} =
             CrossBackendHello.run_tour(env: %{env | rust_bin: r_bad_greet}, gpu: false)

    assert expected_r == "hello from Rust, step 3 (phase=return, checksum=12)"
    assert got_r_greet == "bogus from Rust, step 3 (phase=return, checksum=12)"

    assert {:error, {:hop_display_text_mismatch, :rust, 1, ^expected_r, got_r_phase}} =
             CrossBackendHello.run_tour(env: %{env | rust_bin: r_bad_phase}, gpu: false)

    assert got_r_phase == "hello from Rust, step 3 (phase=wrong, checksum=12)"
  end

  @tag :gpu
  @tag timeout: 1_200_000
  test "live GPU/WGSL tour runs BEAM -> C -> Rust -> GPU (WGSL) -> BEAM and verifies per-hop agreement and tamper checks" do
    dir = tmp_dir("gpu_tour")
    {:ok, env} = CrossBackendHello.prepare(book: @book, gpu: :auto, work_dir: dir)

    on_exit(fn ->
      CrossBackendHello.cleanup(env)
      File.rm_rf(dir)
    end)

    # Check clippy on the generated WGSL crate + minimal gpu_hop.rs glue when available.
    wgsl_dir = Path.join(dir, "wgsl")

    if File.dir?(wgsl_dir) and System.find_executable("cargo") do
      target_dir = CrossBackendHello.gpu_target_dir()
      cargo_env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target_dir) |> Map.to_list()

      case System.cmd("cargo", ["clippy", "--version"],
             cd: wgsl_dir,
             stderr_to_stdout: true,
             env: cargo_env
           ) do
        {_, 0} ->
          {clippy_out, clippy_status} =
            System.cmd(
              "cargo",
              ["clippy", "--all-targets", "-j", "2", "--", "-D", "warnings"],
              cd: wgsl_dir,
              stderr_to_stdout: true,
              env: cargo_env
            )

          assert clippy_status == 0, clippy_out

        _ ->
          :ok
      end
    end

    assert {:ok, report} = CrossBackendHello.run_tour(env: env, gpu: :auto, steps_per_hop: 1)

    if not report.gpu_ran? do
      IO.puts(:stderr, "skipped: no adapter found")
      assert report.final_state == %{step: 4, phase: 0, checksum: 20}
      assert CrossBackendHello.format_report(report) =~ "BEAM -> C -> Rust -> BEAM"
    else
      if adapter = report.gpu_adapter do
        IO.puts("adapter: #{adapter.name}")
        IO.puts("device_type: #{adapter.device_type}")
        IO.puts("backend: #{adapter.backend}")
      end

      assert report.initial_phase_name == "greet"
      assert report.final_state == %{step: 5, phase: 1, checksum: 26}
      assert report.final_phase_name == "count"
      assert report.steps_checked == 5
      assert report.roundtrips_checked == 5

      # Explicit gpu: true succeeds when an adapter is available.
      assert {:ok, required_report} =
               CrossBackendHello.run_tour(env: env, gpu: true, steps_per_hop: 1)

      assert required_report.gpu_ran?
      assert required_report.final_state == %{step: 5, phase: 1, checksum: 26}

      assert Enum.map(report.hops, &{&1.target, &1.status, &1.out_state}) == [
               {:beam, :ok, %{step: 1, phase: 1, checksum: 2}},
               {:c, :ok, %{step: 2, phase: 2, checksum: 6}},
               {:rust, :ok, %{step: 3, phase: 3, checksum: 12}},
               {:gpu, :ok, %{step: 4, phase: 0, checksum: 20}},
               {:beam_return, :ok, %{step: 5, phase: 1, checksum: 26}}
             ]

      text = CrossBackendHello.format_report(report)
      assert text =~ "hello from BEAM, step 1 (phase=count, checksum=2)"
      assert text =~ "hello from C, step 2 (phase=relay, checksum=6)"
      assert text =~ "hello from Rust, step 3 (phase=return, checksum=12)"
      assert text =~ "hello from GPU (WGSL), step 4 (phase=greet, checksum=20)"
      assert text =~ "hello from BEAM, step 5 (phase=count, checksum=26)"
      assert {:ok, "mState 5 pCount 26"} = Muro.Run.eval(@book, "stepAt", ["5"])

      # Multi-step tour across all 5 hops including 2 steps on GPU (10 steps total).
      assert {:ok, report2} = CrossBackendHello.run_tour(env: env, gpu: :auto, steps_per_hop: 2)
      assert report2.gpu_ran?
      assert report2.final_state == %{step: 10, phase: 2, checksum: 78}
      assert report2.steps_checked == 10
      assert {:ok, "mState 10 pRelay 78"} = Muro.Run.eval(@book, "stepAt", ["10"])

      # GPU tamper checks: corrupted wire rejected by gpu_hop binary, wrong GPU result rejected by controller.
      {:ok, gpu_bin} = env.gpu
      bad_phase = <<"MCH1", 1::little-32, 3::little-32, 4::little-32, 12::little-32>>
      bad_hex = Base.encode16(bad_phase, case: :lower)
      {_out, bad_status} = System.cmd(gpu_bin, [bad_hex, "1"], stderr_to_stdout: true)
      assert bad_status == 1

      assert {:error, {:hop_result_mismatch, :gpu, 1, expected, got}} =
               CrossBackendHello.run_tour(
                 env: env,
                 gpu: :auto,
                 tamper: %{target: :gpu, kind: :corrupt_result}
               )

      assert got.checksum == expected.checksum + 1

      assert {:error, {:receiver_decode_mismatch, :gpu, _expected, _got}} =
               CrossBackendHello.run_tour(
                 env: env,
                 gpu: :auto,
                 tamper: %{target: :gpu, kind: :corrupt_decoded_in}
               )

      # Simulated unavailable-adapter environment scoped strictly to the child demo process:
      # default falls back cleanly while explicit --gpu exits nonzero.
      no_adapter_env = [
        {"WGPU_BACKEND", "vulkan"},
        {"VK_ICD_FILENAMES", "/nonexistent"},
        {"VK_DRIVER_FILES", "/nonexistent"}
      ]

      {auto_out, auto_status} =
        System.cmd("mix", ["run", "--no-compile", "scripts/cross_backend_hello.exs"],
          env: no_adapter_env,
          stderr_to_stdout: true
        )

      assert auto_status == 0, auto_out
      assert auto_out =~ "skipped: no adapter found"
      assert auto_out =~ "4/4 steps matched"

      {req_out, req_status} =
        System.cmd("mix", ["run", "--no-compile", "scripts/cross_backend_hello.exs", "--gpu"],
          env: no_adapter_env,
          stderr_to_stdout: true
        )

      assert req_status != 0, req_out
      assert req_out =~ "gpu_unavailable"
    end
  end

  defp tmp_dir(tag) do
    dir = Path.join(System.tmp_dir!(), "muro_cbh_#{tag}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
