defmodule Muro.CrossBackendSortTest do
  @moduledoc """
  End-to-end, wire round-trip, reference-agreement, variable-size, tamper, and
  live GPU tests for the cross-backend odd-even transposition sorting demo
  (`examples/cross_backend_sort.muro` and `scripts/cross_backend_sort.exs`).

  `mix muro.check` accepts the book with zero axioms and zero holes (which does
  not make every theorem unconditional). Length, permutation, and multiplicity
  hold unconditionally for every `List U32` (and per-pass 0-1 progress holds on
  `List Bool`, not as a conjunct of `SortSpecU32`). `U32` orderedness of
  `sortU32` assumes `AllPairsLeiSound` (discharged for `Val8`, the eight values
  `0, 1, 3, 7, 19, 42, 99, 255`, and `demo-sort-spec`; not for open `U32`).
  `passVec` agreement is bounded (`n = 0..5` one-pass, `n = 2..4` full-run to
  `sortU32`, and the 8 closed demo hops). Emitted backends and `MCS1` crossings
  are tested, not certified (tracked in issue #679 after #673).
  """

  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  Code.require_file("../scripts/cross_backend_sort/tour.ex", __DIR__)

  alias Muro.CrossBackendSort

  @book "examples/cross_backend_sort.muro"

  setup_all do
    {:ok, env} = CrossBackendSort.prepare(book: @book, gpu: false)

    on_exit(fn ->
      CrossBackendSort.cleanup(env)
    end)

    %{env: env}
  end

  test "examples/cross_backend_sort.muro checks with zero axioms and zero holes and emits cleanly on Elixir, C, Rust, and WGSL" do
    assert :ok = Muro.check_file(@book)

    check_out = capture_io(fn -> Mix.Tasks.Muro.Check.run([@book]) end)
    assert check_out =~ "All terms check. Design rule: evidence never becomes a run."
    refute check_out =~ "depends on"

    book_src = File.read!(@book)
    refute book_src =~ ~r/\baxiom\b/
    refute book_src =~ ~r/:=\s*\?/

    dir = tmp_dir("emit_all")
    copy_book = Path.join(dir, "cross_backend_sort.muro")
    File.cp!(@book, copy_book)

    # 1. Elixir emitter: runs present, specs and evidence erased.
    ex_out =
      capture_io(fn -> Mix.Tasks.Muro.Emit.run([copy_book, "--backend", "elixir"]) end)

    assert ex_out =~ "def passVec("
    assert ex_out =~ "def sortU32("
    assert ex_out =~ "def bannerWord"
    assert ex_out =~ "def phaseName("
    assert ex_out =~ "def phaseOfPass("
    refute ex_out =~ "sortU32_spec"
    refute ex_out =~ "sortU32-spec"
    refute ex_out =~ "oeSortB"
    refute ex_out =~ "OrderedU32"
    refute ex_out =~ "Perm"

    # 2. C emitter (standalone C11 without -lm or F32 helpers).
    c_out = capture_io(fn -> Mix.Tasks.Muro.Emit.run([copy_book, "--backend", "c"]) end)
    h_path = Path.join(dir, "cross_backend_sort.h")
    c_path = Path.join(dir, "cross_backend_sort.c")
    assert c_out =~ h_path
    assert c_out =~ c_path
    h_src = File.read!(h_path)
    c_src = File.read!(c_path)
    assert h_src =~ "Vec *passVec(uint32_t len, uint32_t pass, Vec *xs, Vec *ys);"
    assert h_src =~ "muro__str bannerWord(void);"
    assert h_src =~ "muro__str phaseName(Phase p);"
    assert h_src =~ "Phase phaseOfPass(uint32_t pass);"
    refute c_src =~ "#include <math.h>"
    refute c_src =~ "muro__f32_canon"
    refute h_src =~ "sortU32_spec"

    # 3. Rust emitter.
    rs_out = capture_io(fn -> Mix.Tasks.Muro.Emit.run([copy_book, "--backend", "rust"]) end)
    rs_path = Path.join(dir, "cross_backend_sort.rs")
    assert rs_out =~ rs_path
    rs_src = File.read!(rs_path)
    assert rs_src =~ "pub fn passVec(len: u32, pass: u32, xs: Vec, ys: Vec) -> Vec"
    assert rs_src =~ "pub fn bannerWord() -> muro__str"
    assert rs_src =~ "pub fn phaseName(p: Phase) -> muro__str"
    assert rs_src =~ "pub fn phaseOfPass(pass: u32) -> Phase"
    refute rs_src =~ "muro__f32_canon"
    refute rs_src =~ "sortU32_spec"

    # 4. WGSL emitter (--out DIR writes U32 shader + wgpu crate bound to session device).
    wgsl_dir = Path.join(dir, "wgsl")

    wgsl_out =
      capture_io(fn ->
        Mix.Tasks.Muro.Emit.run([copy_book, "--backend", "wgsl", "--out", wgsl_dir])
      end)

    shader_path = Path.join(wgsl_dir, "kernels/passVec.wgsl")
    assert wgsl_out =~ shader_path
    assert File.exists?(shader_path)
    assert File.exists?(Path.join(wgsl_dir, "Cargo.toml"))
    shader_src = File.read!(shader_path)
    assert shader_src =~ "array<u32>"
    refute shader_src =~ "array<f32>"

    lib_rs = File.read!(Path.join(wgsl_dir, "src/lib.rs"))

    assert lib_rs =~
             "pub fn passVec(gpu: &Gpu, len: u32, pass: u32, xs: &[u32], ys: &[u32]) -> Result<Vec<u32>, GpuError>"

    assert lib_rs =~ "pub mod muro__sessions"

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

  test "mix muro.run agrees with Muro.IR.Eval on demoStateAt, bannerWord, and phaseName", %{
    env: env
  } do
    assert {:ok, ~s("sort")} = Muro.Run.eval(@book, "bannerWord", [])
    assert {:ok, ~s("even")} = Muro.Run.eval(@book, "phaseName", ["pEven"])
    assert {:ok, ~s("odd")} = Muro.Run.eval(@book, "phaseName", ["pOdd"])

    {:ok, init} = CrossBackendSort.initial_state()

    Enum.reduce(0..8, init, fn k, expected_st ->
      expected_list = "[" <> Enum.map_join(expected_st.elems, ", ", &Integer.to_string/1) <> "]"

      expected_str =
        "sState #{expected_st.len} #{expected_st.pass} #{expected_st.checksum} #{expected_list}"

      assert {:ok, ^expected_str} = Muro.Run.eval(@book, "demoStateAt", [Integer.to_string(k)])

      if k < 8 do
        {:ok, next_vec} = CrossBackendSort.reference_pass_vec(env.ir_funs, expected_st)
        {:ok, next_state} = CrossBackendSort.reference_pass_state(env.ir_funs, expected_st)
        assert next_vec == next_state
        next_vec
      else
        expected_st
      end
    end)
  end

  test "MCS1 wire and U32 lane codecs round-trip across empty, singleton, odd, even, boundary, and max-length states",
       %{env: env} do
    {:ok, init} = CrossBackendSort.initial_state()

    visited =
      Enum.scan(1..8, init, fn _, st ->
        {:ok, next_st} = CrossBackendSort.reference_pass_vec(env.ir_funs, st)
        next_st
      end)

    max_elems = Enum.map(0..1023, &Bitwise.band(&1 * 2_654_435_761, 0xFFFF_FFFF))

    cases =
      [init | visited] ++
        [
          %{len: 0, pass: 0, checksum: 0, elems: []},
          %{len: 1, pass: 5, checksum: 999, elems: [0xFFFF_FFFF]},
          %{len: 3, pass: 2, checksum: 0x8000_0000, elems: [0xFFFF_FFFF, 0, 42]},
          %{len: 1024, pass: 1_000_000, checksum: 0xFFFF_FFFF, elems: max_elems}
        ]

    for st <- cases do
      assert {:ok, raw} = CrossBackendSort.encode_state(st)
      assert byte_size(raw) == 20 + 4 * st.len
      assert {:ok, ^st} = CrossBackendSort.decode_state(raw)

      assert {:ok, hex} = CrossBackendSort.encode_hex(st)
      assert byte_size(hex) == 40 + 8 * st.len
      assert {:ok, ^st} = CrossBackendSort.decode_hex(hex)

      assert {:ok, lanes} = CrossBackendSort.state_to_u32_lanes(st)
      assert length(lanes) == st.len + 3
      assert {:ok, ^st} = CrossBackendSort.u32_lanes_to_state(lanes, st.len)

      assert {:ok, ^hex} = CrossBackendSort.verify_roundtrip(st)
    end
  end

  test "CPU tour sorts default, empty, singleton, odd, even, duplicate, sorted, reverse-sorted, and full-width U32 arrays",
       %{env: env} do
    # 1. Default 8-element demo input with duplicates.
    assert {:ok, report} = CrossBackendSort.run_tour(env: env, gpu: false)
    assert report.initial_state.elems == [42, 7, 19, 7, 3, 99, 1, 0]
    assert report.final_state.elems == [0, 1, 3, 7, 7, 19, 42, 99]
    assert report.final_state.pass == 8
    assert report.sorted?
    assert report.same_length?
    assert report.permutation?
    assert report.passes_checked == 8
    assert report.roundtrips_checked == 10
    assert report.expected_roundtrips == 10
    refute report.gpu_ran?

    text = CrossBackendSort.format_report(report)
    assert text =~ "sort pass 1 on BEAM (phase=even, len=8"
    assert text =~ "sort pass 2 on C (phase=odd, len=8"
    assert text =~ "sort pass 3 on Rust (phase=even, len=8"
    assert text =~ "skipped (--no-gpu; continuing passes across BEAM -> C -> Rust)"

    assert text =~
             "sort pass 8 on C (phase=odd, len=8, checksum=13461): [0, 1, 3, 7, 7, 19, 42, 99]"

    assert text =~ "Wire round-trip checks (MCS1 encode/decode): 10/10 crossings matched"
    assert text =~ "U32 orderedness under AllPairsLeiSound; crossings tested, not certified"
    assert text =~ "U32 orderedness assumes AllPairsLeiSound"
    assert text =~ "Val8 = {0,1,3,7,19,42,99,255}"

    assert text =~
             "passVec agreement is bounded (1 pass for n=0..5, unconditional full runs to sortU32 for n=2..4, and the 8 closed demo hops)"

    assert text =~ "tested, not certified (#679 after #673)"
    refute text =~ "sorting correctness of the Muro book is formally proved"

    # format_report prints actual/expected independently rather than tautological x/x.
    mismatch_text = CrossBackendSort.format_report(%{report | roundtrips_checked: 7})
    assert mismatch_text =~ "Wire round-trip checks (MCS1 encode/decode): 7/10 crossings matched"
    assert CrossBackendSort.expected_roundtrips(0, false, false) == 1
    assert CrossBackendSort.expected_roundtrips(1, false, false) == 2
    assert CrossBackendSort.expected_roundtrips(1, true, true) == 3
    assert CrossBackendSort.expected_roundtrips(2, true, true) == 4
    assert CrossBackendSort.expected_roundtrips(3, true, true) == 5
    assert CrossBackendSort.expected_roundtrips(4, false, false) == 5
    assert CrossBackendSort.expected_roundtrips(4, true, true) == 6
    assert CrossBackendSort.expected_roundtrips(5, true, true) == 6
    assert CrossBackendSort.expected_roundtrips(8, true, true) == 10
    assert CrossBackendSort.expected_roundtrips(8, false, false) == 10

    # 2. Variable-length matrix: empty, singleton, 2-elem, odd 3/5/7, already sorted, reverse sorted, duplicates, high U32 words.
    input_matrix = [
      {[], [], nil},
      {[], [], 4},
      {[77], [77], nil},
      {[77], [77], 4},
      {[9, 2], [2, 9], nil},
      {[30, 10, 20], [10, 20, 30], nil},
      {[1, 2, 3, 4, 5], [1, 2, 3, 4, 5], nil},
      {[99, 42, 19, 7, 1], [1, 7, 19, 42, 99], nil},
      {[7, 7, 7, 7, 7], [7, 7, 7, 7, 7], nil},
      {[0xFFFF_FFFF, 0x8000_0000, 42, 0x8000_0000, 1, 0],
       [0, 1, 42, 0x8000_0000, 0x8000_0000, 0xFFFF_FFFF], nil},
      {[13, 5, 8, 3, 21, 2, 1], [1, 2, 3, 5, 8, 13, 21], nil}
    ]

    for {elems, expected_sorted, passes_opt} <- input_matrix do
      opts =
        [env: env, gpu: false, elems: elems] ++
          if(passes_opt != nil, do: [passes: passes_opt], else: [])

      assert {:ok, rep} = CrossBackendSort.run_tour(opts)
      assert rep.final_state.elems == expected_sorted
      assert rep.final_state.len == length(elems)
      assert rep.sorted?
      assert rep.same_length?
      assert rep.permutation?
      expected_passes = if passes_opt != nil, do: passes_opt, else: length(elems)
      assert rep.passes_checked == expected_passes
      assert rep.final_state.pass == expected_passes

      assert rep.expected_roundtrips ==
               CrossBackendSort.expected_roundtrips(expected_passes, false, false)

      assert rep.roundtrips_checked == rep.expected_roundtrips
    end

    # 3. Missing GPU adapter under gpu: :auto falls back cleanly and still finishes sorting;
    # explicit gpu: true returns {:error, {:gpu_unavailable, _}} across 0, 1, 2, 3, and 8 passes.
    no_adapter_env = %{env | gpu: {:unavailable, "no adapter found"}}
    assert {:ok, fallback} = CrossBackendSort.run_tour(env: no_adapter_env, gpu: :auto)
    assert fallback.final_state.elems == [0, 1, 3, 7, 7, 19, 42, 99]
    assert fallback.sorted?
    refute fallback.gpu_ran?
    assert CrossBackendSort.format_report(fallback) =~ "skipped: no adapter found"

    for p <- [0, 1, 2, 3, 8] do
      assert {:error, {:gpu_unavailable, "no adapter found"}} =
               CrossBackendSort.run_tour(env: no_adapter_env, gpu: true, passes: p)
    end
  end

  test "hop lines use emitted bannerWord and phaseName from the book" do
    dir = tmp_dir("custom_book")
    custom_book = Path.join(dir, "cross_backend_sort.muro")

    custom_src =
      @book
      |> File.read!()
      |> String.replace(
        ~s(def bannerWord : run String := "sort"),
        ~s(def bannerWord : run String := "transp")
      )
      |> String.replace(~s(| pEven => "even"), ~s(| pEven => "evPhase"))
      |> String.replace(~s(| pOdd => "odd"), ~s(| pOdd => "odPhase"))

    File.write!(custom_book, custom_src)

    assert {:ok, report} =
             CrossBackendSort.run_tour(book: custom_book, gpu: false, elems: [9, 3, 5, 1])

    assert report.final_state.elems == [1, 3, 5, 9]
    text = CrossBackendSort.format_report(report)
    assert text =~ "transp pass 1 on BEAM (phase=evPhase"
    assert text =~ "transp pass 2 on C (phase=odPhase"
    assert text =~ "transp pass 3 on Rust (phase=evPhase"
    assert text =~ "transp pass 4 on BEAM (phase=odPhase"
    refute text =~ "sort pass "
    refute text =~ "phase=even"
    refute text =~ "phase=odd"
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
    assert {:ok, fallback} = CrossBackendSort.run_tour(env: env_skip, gpu: :auto)
    refute fallback.gpu_ran?
    assert fallback.final_state.elems == [0, 1, 3, 7, 7, 19, 42, 99]
    assert CrossBackendSort.format_report(fallback) =~ "skipped: no adapter found"

    for p <- [1, 2, 3, 8] do
      assert {:error, {:gpu_unavailable, "no adapter found"}} =
               CrossBackendSort.run_tour(env: env_skip, gpu: true, passes: p)
    end

    assert {:error, {:gpu_requires_positive_passes, 0}} =
             CrossBackendSort.run_tour(env: env_skip, gpu: true, passes: 0)

    assert {:error, {:gpu_requires_positive_passes, 0}} =
             CrossBackendSort.run_tour(env: env_skip, gpu: true, elems: [])

    assert {:error, {:hop_failed, :gpu, 1, "skipped: no adapter found"}} =
             CrossBackendSort.run_tour(env: %{env | gpu: {:ok, no_adapter_1}}, gpu: :auto)

    assert {:error, {:hop_failed, :gpu, 2, "gpu_hop: wgpu error: device lost"}} =
             CrossBackendSort.run_tour(env: %{env | gpu: {:ok, other_err_2}}, gpu: :auto)
  end

  test "single-command runner script runs the CPU tour cleanly on default and custom inputs" do
    {out, status} =
      System.cmd(
        "mix",
        ["run", "--no-compile", "scripts/cross_backend_sort.exs", "--no-gpu"],
        stderr_to_stdout: true
      )

    assert status == 0, out
    assert out =~ "sort pass 1 on BEAM"
    assert out =~ "sort pass 2 on C"
    assert out =~ "sort pass 3 on Rust"
    assert out =~ "elems=[0, 1, 3, 7, 7, 19, 42, 99]"
    assert out =~ "8/8 passes matched"
    assert out =~ "tested, not certified"

    {out_custom, status_custom} =
      System.cmd(
        "mix",
        [
          "run",
          "--no-compile",
          "scripts/cross_backend_sort.exs",
          "--no-gpu",
          "--elems",
          "9,3,7,1,3"
        ],
        stderr_to_stdout: true
      )

    assert status_custom == 0, out_custom
    assert out_custom =~ "elems=[1, 3, 3, 7, 9]"
    assert out_custom =~ "5/5 passes matched"
  end

  test "tamper checks reject corrupted frames, wrong length, wrong pass counter, truncated and trailing bytes on BEAM, C, and Rust",
       %{env: env} do
    st = %{len: 4, pass: 1, checksum: 42, elems: [9, 3, 7, 1]}
    {:ok, valid_raw} = CrossBackendSort.encode_state(st)
    valid_hex = Base.encode16(valid_raw, case: :lower)

    elem_bytes = <<9::little-32, 3::little-32, 7::little-32, 1::little-32>>

    bad_magic =
      <<"BAD1", 1::little-32, 4::little-32, 1::little-32, 42::little-32, elem_bytes::binary>>

    bad_ver =
      <<"MCS1", 2::little-32, 4::little-32, 1::little-32, 42::little-32, elem_bytes::binary>>

    truncated_hdr = binary_part(valid_raw, 0, 19)
    truncated_elems = binary_part(valid_raw, 0, byte_size(valid_raw) - 4)
    trailing_byte = valid_raw <> <<0>>
    trailing_word = valid_raw <> <<99::little-32>>

    wrong_len_hi =
      <<"MCS1", 1::little-32, 5::little-32, 1::little-32, 42::little-32, elem_bytes::binary>>

    wrong_len_lo =
      <<"MCS1", 1::little-32, 3::little-32, 1::little-32, 42::little-32, elem_bytes::binary>>

    len_too_big = <<"MCS1", 1::little-32, 1025::little-32, 1::little-32, 42::little-32>>

    pass_too_big =
      <<"MCS1", 1::little-32, 4::little-32, 1_000_001::little-32, 42::little-32,
        elem_bytes::binary>>

    assert {:error, {:state_length_mismatch, 5, 4}} =
             CrossBackendSort.encode_state(%{st | len: 5})

    assert {:error, {:bad_magic, "BAD1", 36}} = CrossBackendSort.decode_state(bad_magic)
    assert {:error, {:bad_version, 2}} = CrossBackendSort.decode_state(bad_ver)
    assert {:error, {:bad_wire_length, 19}} = CrossBackendSort.decode_state(truncated_hdr)

    assert {:error, {:wire_element_length_mismatch, 4, 32}} =
             CrossBackendSort.decode_state(truncated_elems)

    assert {:error, {:wire_element_length_mismatch, 4, 37}} =
             CrossBackendSort.decode_state(trailing_byte)

    assert {:error, {:wire_element_length_mismatch, 4, 40}} =
             CrossBackendSort.decode_state(trailing_word)

    assert {:error, {:wire_element_length_mismatch, 5, 36}} =
             CrossBackendSort.decode_state(wrong_len_hi)

    assert {:error, {:wire_element_length_mismatch, 3, 36}} =
             CrossBackendSort.decode_state(wrong_len_lo)

    assert {:error, {:length_out_of_range, 1025}} = CrossBackendSort.decode_state(len_too_big)
    assert {:error, {:pass_out_of_range, 1_000_001}} = CrossBackendSort.decode_state(pass_too_big)

    assert {:error, {:invalid_hex, _}} =
             CrossBackendSort.decode_hex("zzzz" <> String.slice(valid_hex, 4, 68))

    assert {:error, {:invalid_hex, _}} =
             CrossBackendSort.decode_hex(String.slice(valid_hex, 0, byte_size(valid_hex) - 1))

    # U32 lane codec tampering: wrong header len, wrong lane count, pass out of range.
    assert {:error, {:lane_length_header_mismatch, 4, 3}} =
             CrossBackendSort.u32_lanes_to_state([3, 1, 42, 9, 3, 7], 4)

    assert {:error, {:lane_count_mismatch, 7, 6}} =
             CrossBackendSort.u32_lanes_to_state([4, 1, 42, 9, 3, 7], 4)

    assert {:error, {:pass_out_of_range, 1_000_001}} =
             CrossBackendSort.u32_lanes_to_state([1, 1_000_001, 0, 7], 1)

    # Compiled C and Rust hop binaries directly reject every corrupted wire frame.
    corrupt_hexes = [
      Base.encode16(bad_magic, case: :lower),
      Base.encode16(bad_ver, case: :lower),
      Base.encode16(truncated_hdr, case: :lower),
      Base.encode16(truncated_elems, case: :lower),
      Base.encode16(trailing_byte, case: :lower),
      Base.encode16(trailing_word, case: :lower),
      Base.encode16(wrong_len_hi, case: :lower),
      Base.encode16(wrong_len_lo, case: :lower),
      Base.encode16(len_too_big, case: :lower),
      Base.encode16(pass_too_big, case: :lower),
      "not-valid-hex",
      String.slice(valid_hex, 0, byte_size(valid_hex) - 1)
    ]

    for bin <- [env.c_bin, env.rust_bin], bad_hex <- corrupt_hexes do
      {_out, status} = System.cmd(bin, [bad_hex], stderr_to_stdout: true)
      assert status != 0, "#{bin} unexpectedly accepted corrupted wire #{bad_hex}"
    end

    # Corrupted wire injected at any hop boundary (including return to BEAM) fails the tour.
    bad_len_hex = Base.encode16(wrong_len_hi, case: :lower)

    for target <- [:beam, :c, :rust] do
      assert {:error, _} =
               CrossBackendSort.run_tour(
                 env: env,
                 gpu: false,
                 elems: [9, 3, 7, 1],
                 tamper: %{target: target, kind: {:corrupt_wire, bad_len_hex}}
               )
    end

    # Return crossing from Rust (3-pass tour ends on Rust) back to BEAM rejects corrupted wire.
    assert {:error, {:wire_element_length_mismatch, 5, 36}} =
             CrossBackendSort.run_tour(
               env: env,
               gpu: false,
               elems: [9, 3, 1],
               tamper: %{target: :beam_return, kind: {:corrupt_wire, bad_len_hex}}
             )
  end

  test "tamper checks detect wrong elements, wrong length, wrong pass counter, wrong checksum, wrong decoded echo, and wrong display text",
       %{env: env} do
    # 1. Wrong elements, wrong length, wrong pass counter, wrong checksum at every hop.
    for target <- [:beam, :c, :rust],
        kind <- [
          :corrupt_result_elems,
          :corrupt_result_len,
          :corrupt_result_pass,
          :corrupt_result_checksum
        ] do
      assert {:error, {:hop_result_mismatch, ^target, _hop, expected, got}} =
               CrossBackendSort.run_tour(
                 env: env,
                 gpu: false,
                 elems: [9, 3, 7, 1],
                 tamper: %{target: target, kind: kind}
               )

      assert got != expected
    end

    # 2. Wrong decoded echo (both state mismatch and raw echo hex mismatch).
    for target <- [:c, :rust] do
      assert {:error, {:receiver_decode_mismatch, ^target, _expected, _got}} =
               CrossBackendSort.run_tour(
                 env: env,
                 gpu: false,
                 elems: [9, 3, 7, 1],
                 tamper: %{target: target, kind: :corrupt_decoded_in}
               )

      assert {:error, {:final_pass_mismatch, ^target, _pass_st, _final_st}} =
               CrossBackendSort.run_tour(
                 env: env,
                 gpu: false,
                 elems: [9, 3, 7, 1],
                 tamper: %{target: target, kind: :corrupt_final}
               )

      assert {:error, {:hop_display_text_mismatch, ^target, _hop, expected, got}} =
               CrossBackendSort.run_tour(
                 env: env,
                 gpu: false,
                 elems: [9, 3, 7, 1],
                 tamper: %{target: target, kind: :corrupt_display_text}
               )

      assert got != expected
    end

    # 3. Real stdout wrapper altering DECODED_IN echo and display text on C and Rust.
    dir = tmp_dir("tamper_stdout")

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

    # Uppercasing hex in DECODED_IN decodes to the same state, so it specifically tests
    # canonical receiver wire echo verification!
    c_bad_echo = wrap_sed.("c_bad_echo.sh", env.c_bin, "s/^DECODED_IN 4d/DECODED_IN 4D/")
    r_bad_text = wrap_sed.("r_bad_text.sh", env.rust_bin, "s/sort pass/bogus pass/")

    assert {:error, {:receiver_wire_echo_mismatch, :c, _in_hex, _echo_hex}} =
             CrossBackendSort.run_tour(
               env: %{env | c_bin: c_bad_echo},
               gpu: false,
               elems: [9, 3, 7, 1]
             )

    assert {:error, {:hop_display_text_mismatch, :rust, 3, _expected, got_r}} =
             CrossBackendSort.run_tour(
               env: %{env | rust_bin: r_bad_text},
               gpu: false,
               elems: [9, 3, 7, 1]
             )

    assert got_r =~ "bogus pass"

    # 4. Final output checks catch unsorted or non-permutation tampering on BEAM.
    assert {:error, {:final_not_ordered, _}} =
             CrossBackendSort.run_tour(
               env: env,
               gpu: false,
               elems: [9, 3, 7, 1],
               tamper: %{target: :beam_final, kind: :unsorted}
             )

    assert {:error, {:final_not_permutation, [9, 3, 7, 1], _}} =
             CrossBackendSort.run_tour(
               env: env,
               gpu: false,
               elems: [9, 3, 7, 1],
               tamper: %{target: :beam_final, kind: :non_permutation}
             )
  end

  @tag :gpu
  @tag timeout: 1_200_000
  test "live GPU/WGSL tour runs BEAM -> C -> Rust -> GPU (WGSL) -> BEAM across multiple array shapes and verifies per-hop agreement and tamper checks" do
    dir = tmp_dir("gpu_tour")
    {:ok, env} = CrossBackendSort.prepare(book: @book, gpu: :auto, work_dir: dir)

    on_exit(fn ->
      CrossBackendSort.cleanup(env)
      File.rm_rf(dir)
    end)

    wgsl_dir = Path.join(dir, "wgsl")

    if File.dir?(wgsl_dir) and System.find_executable("cargo") do
      target_dir = CrossBackendSort.gpu_target_dir()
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

    assert {:ok, report} = CrossBackendSort.run_tour(env: env, gpu: :auto)

    if not report.gpu_ran? do
      IO.puts(:stderr, "skipped: no adapter found")
      assert report.final_state.elems == [0, 1, 3, 7, 7, 19, 42, 99]
      assert report.sorted?
    else
      if adapter = report.gpu_adapter do
        IO.puts("adapter: #{adapter.name}")
        IO.puts("device_type: #{adapter.device_type}")
        IO.puts("backend: #{adapter.backend}")
      end

      assert report.final_state == %{
               len: 8,
               pass: 8,
               checksum: 13_461,
               elems: [0, 1, 3, 7, 7, 19, 42, 99]
             }

      assert report.sorted?
      assert report.same_length?
      assert report.permutation?
      assert report.passes_checked == 8
      assert report.roundtrips_checked == 10

      assert Enum.map(report.hops, & &1.target) == [
               :beam,
               :c,
               :rust,
               :gpu,
               :beam,
               :c,
               :rust,
               :gpu
             ]

      text = CrossBackendSort.format_report(report)
      assert text =~ "sort pass 4 on GPU (WGSL) (phase=odd, len=8"

      assert text =~
               "sort pass 8 on GPU (WGSL) (phase=odd, len=8, checksum=13461): [0, 1, 3, 7, 7, 19, 42, 99]"

      # Odd 5-element reverse-sorted array with 0xFFFF_FFFF traverses BEAM -> C -> Rust -> GPU -> BEAM (1 pass per hop!).
      assert {:ok, rep5} =
               CrossBackendSort.run_tour(
                 env: env,
                 gpu: true,
                 elems: [0xFFFF_FFFF, 99, 42, 7, 0]
               )

      assert rep5.gpu_ran?
      assert Enum.map(rep5.hops, & &1.target) == [:beam, :c, :rust, :gpu, :beam]
      assert rep5.final_state.elems == [0, 7, 42, 99, 0xFFFF_FFFF]
      assert rep5.sorted?
      assert rep5.permutation?

      # Explicit gpu: true with 1, 2, and 3 passes actually executes a live GPU hop
      # (and 0 passes fails clearly because no GPU hop can execute).
      assert {:error, {:gpu_requires_positive_passes, 0}} =
               CrossBackendSort.run_tour(env: env, gpu: true, passes: 0)

      assert {:ok, rep1} =
               CrossBackendSort.run_tour(env: env, gpu: true, elems: [9, 2], passes: 1)

      assert rep1.gpu_ran?
      assert Enum.map(rep1.hops, & &1.target) == [:gpu]
      assert rep1.final_state.elems == [2, 9]
      assert rep1.roundtrips_checked == 3
      assert rep1.expected_roundtrips == 3

      assert {:ok, rep2} =
               CrossBackendSort.run_tour(env: env, gpu: true, elems: [9, 2], passes: 2)

      assert rep2.gpu_ran?
      assert Enum.map(rep2.hops, & &1.target) == [:beam, :gpu]
      assert rep2.final_state.elems == [2, 9]
      assert rep2.sorted?
      assert rep2.roundtrips_checked == 4
      assert rep2.expected_roundtrips == 4

      assert {:ok, rep3} =
               CrossBackendSort.run_tour(env: env, gpu: true, elems: [30, 10, 20], passes: 3)

      assert rep3.gpu_ran?
      assert Enum.map(rep3.hops, & &1.target) == [:beam, :c, :gpu]
      assert rep3.final_state.elems == [10, 20, 30]
      assert rep3.sorted?
      assert rep3.roundtrips_checked == 5
      assert rep3.expected_roundtrips == 5

      # Empty and singleton inputs also traverse the live GPU hop cleanly when 4+ passes run.
      assert {:ok, rep_empty} =
               CrossBackendSort.run_tour(env: env, gpu: true, elems: [], passes: 4)

      assert rep_empty.gpu_ran?
      assert rep_empty.final_state.elems == []

      assert {:ok, rep_single} =
               CrossBackendSort.run_tour(env: env, gpu: true, elems: [123], passes: 5)

      assert rep_single.gpu_ran?
      assert rep_single.final_state.elems == [123]

      # GPU tamper checks: corrupted wire rejected by gpu_hop, tampered results rejected by controller.
      {:ok, gpu_bin} = env.gpu
      bad_len = <<"MCS1", 1::little-32, 3::little-32, 0::little-32, 0::little-32, 1::little-32>>
      bad_hex = Base.encode16(bad_len, case: :lower)
      {_out, bad_status} = System.cmd(gpu_bin, [bad_hex], stderr_to_stdout: true)
      assert bad_status == 1

      for kind <- [:corrupt_result_elems, :corrupt_result_pass, :corrupt_result_checksum] do
        assert {:error, {:hop_result_mismatch, :gpu, 4, _expected, _got}} =
                 CrossBackendSort.run_tour(
                   env: env,
                   gpu: :auto,
                   tamper: %{target: :gpu, kind: kind}
                 )
      end

      assert {:error, {:receiver_decode_mismatch, :gpu, _expected, _got}} =
               CrossBackendSort.run_tour(
                 env: env,
                 gpu: :auto,
                 tamper: %{target: :gpu, kind: :corrupt_decoded_in}
               )

      # Simulated unavailable-adapter environment scoped strictly to child demo processes:
      # default falls back cleanly and finishes sorting while explicit --gpu exits nonzero.
      no_adapter_env = [
        {"WGPU_BACKEND", "vulkan"},
        {"VK_ICD_FILENAMES", "/nonexistent"},
        {"VK_DRIVER_FILES", "/nonexistent"}
      ]

      {auto_out, auto_status} =
        System.cmd("mix", ["run", "--no-compile", "scripts/cross_backend_sort.exs"],
          env: no_adapter_env,
          stderr_to_stdout: true
        )

      assert auto_status == 0, auto_out
      assert auto_out =~ "skipped: no adapter found"
      assert auto_out =~ "elems=[0, 1, 3, 7, 7, 19, 42, 99]"
      assert auto_out =~ "8/8 passes matched"

      {req_out, req_status} =
        System.cmd("mix", ["run", "--no-compile", "scripts/cross_backend_sort.exs", "--gpu"],
          env: no_adapter_env,
          stderr_to_stdout: true
        )

      assert req_status != 0, req_out
      assert req_out =~ "gpu_unavailable"

      {short_req_out, short_req_status} =
        System.cmd(
          "mix",
          ["run", "--no-compile", "scripts/cross_backend_sort.exs", "--gpu", "--passes", "1"],
          env: no_adapter_env,
          stderr_to_stdout: true
        )

      assert short_req_status != 0, short_req_out
      assert short_req_out =~ "gpu_unavailable"

      {zero_req_out, zero_req_status} =
        System.cmd(
          "mix",
          ["run", "--no-compile", "scripts/cross_backend_sort.exs", "--gpu", "--passes", "0"],
          stderr_to_stdout: true
        )

      assert zero_req_status != 0, zero_req_out
      assert zero_req_out =~ "gpu_requires_positive_passes"
    end
  end

  defp tmp_dir(tag) do
    dir = Path.join(System.tmp_dir!(), "muro_cbs_#{tag}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    dir
  end
end
