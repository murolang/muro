defmodule Muro.CrossBackendHello do
  @moduledoc """
  BEAM controller for the cross-backend hello world demo.

  Drives one checked Muro book (`examples/cross_backend_hello.muro`) across
  Muro's existing emitters:

      BEAM (Elixir) -> C -> Rust -> GPU (WGSL via wgpu) -> BEAM (Elixir)

  Every hop executes the same emitted `stepVec` function, exchanges a
  canonical 20-byte first-order wire state, verifies encode/decode round-trip
  on both sender and receiver, and compares every step against `Muro.IR.Eval`
  on the same book (`stepVec` and `stepWord`).

  Tested, not certified. No proof, certificate, or compiler validation is
  claimed for the crossings. Certification through implementation towers is
  tracked in issue #679 after #673.
  """

  @wire_magic "MCH1"
  @wire_version 1
  @max_exact_f32_int 16_777_215
  @max_phase 3
  @glue_dir __DIR__
  @default_book Path.expand("../../examples/cross_backend_hello.muro", __DIR__)

  @type state :: %{step: non_neg_integer(), phase: 0..3, checksum: non_neg_integer()}

  @doc "Path to the default cross-backend hello world Muro book."
  def book_path, do: @default_book

  @doc "Initial machine state (step=0, phase=0/greet, checksum=0)."
  def initial_state, do: %{step: 0, phase: 0, checksum: 0}

  # ---------------------------------------------------------------------------
  # First-order wire codec (20-byte little-endian binary + hex framing)
  # ---------------------------------------------------------------------------

  @doc "Encode a first-order state to a 20-byte little-endian wire frame."
  def encode_state(%{step: s, phase: p, checksum: c})
      when is_integer(s) and s >= 0 and s <= @max_exact_f32_int and
             is_integer(p) and p >= 0 and p <= @max_phase and
             is_integer(c) and c >= 0 and c <= @max_exact_f32_int do
    {:ok,
     <<@wire_magic::binary, @wire_version::little-unsigned-32, s::little-unsigned-32,
       p::little-unsigned-32, c::little-unsigned-32>>}
  end

  def encode_state(other), do: {:error, {:invalid_state, other}}

  @doc "Decode a 20-byte wire frame into a first-order state."
  def decode_state(
        <<@wire_magic::binary, @wire_version::little-unsigned-32, s::little-unsigned-32,
          p::little-unsigned-32, c::little-unsigned-32>>
      ) do
    cond do
      s > @max_exact_f32_int -> {:error, {:step_out_of_range, s}}
      p > @max_phase -> {:error, {:phase_out_of_range, p}}
      c > @max_exact_f32_int -> {:error, {:checksum_out_of_range, c}}
      true -> {:ok, %{step: s, phase: p, checksum: c}}
    end
  end

  def decode_state(<<magic::binary-size(4), _::binary>> = bin) when magic != @wire_magic do
    {:error, {:bad_magic, magic, byte_size(bin)}}
  end

  def decode_state(<<@wire_magic::binary, ver::little-unsigned-32, _::binary>>)
      when ver != @wire_version do
    {:error, {:bad_version, ver}}
  end

  def decode_state(bin) when is_binary(bin) do
    {:error, {:bad_wire_length, byte_size(bin)}}
  end

  def decode_state(other), do: {:error, {:bad_wire_value, other}}

  @doc "Encode a state as a 40-character lowercase hex wire frame."
  def encode_hex(state) do
    with {:ok, raw} <- encode_state(state) do
      {:ok, Base.encode16(raw, case: :lower)}
    end
  end

  @doc "Decode a 40-character hex wire frame into a state."
  def decode_hex(hex) when is_binary(hex) do
    case Base.decode16(hex, case: :mixed) do
      {:ok, raw} -> decode_state(raw)
      :error -> {:error, {:invalid_hex, hex}}
    end
  end

  def decode_hex(other), do: {:error, {:invalid_hex, other}}

  @doc "Encode a state to three IEEE-754 binary32 bit patterns `[step, phase, checksum]`."
  def state_to_f32_bits(%{step: s, phase: p, checksum: c})
      when is_integer(s) and s >= 0 and s <= @max_exact_f32_int and
             is_integer(p) and p >= 0 and p <= @max_phase and
             is_integer(c) and c >= 0 and c <= @max_exact_f32_int do
    {:ok, [int_to_f32_bits(s), int_to_f32_bits(p), int_to_f32_bits(c)]}
  end

  def state_to_f32_bits(other), do: {:error, {:invalid_state, other}}

  @doc "Decode three IEEE-754 binary32 bit patterns into a state, rejecting NaN/Inf/fractions."
  def f32_bits_to_state([b0, b1, b2])
      when is_integer(b0) and is_integer(b1) and is_integer(b2) do
    with {:ok, s} <- f32_bits_to_exact_u32(b0),
         {:ok, p} <- f32_bits_to_exact_u32(b1),
         {:ok, c} <- f32_bits_to_exact_u32(b2) do
      if p <= @max_phase do
        {:ok, %{step: s, phase: p, checksum: c}}
      else
        {:error, {:phase_out_of_range, p}}
      end
    end
  end

  def f32_bits_to_state(other), do: {:error, {:bad_f32_lanes, other}}

  @doc "Verify `decode_state(encode_state(s)) == {:ok, s}` and `f32_bits_to_state(state_to_f32_bits(s)) == {:ok, s}`."
  def verify_roundtrip(state) do
    with {:ok, raw} <- encode_state(state),
         {:ok, decoded} <- decode_state(raw),
         true <- decoded == state || {:error, {:wire_roundtrip_mismatch, state, decoded}},
         {:ok, hex} <- encode_hex(state),
         {:ok, decoded_hex} <- decode_hex(hex),
         true <- decoded_hex == state || {:error, {:hex_roundtrip_mismatch, state, decoded_hex}},
         {:ok, bits} <- state_to_f32_bits(state),
         {:ok, decoded_bits} <- f32_bits_to_state(bits),
         true <-
           decoded_bits == state || {:error, {:f32_roundtrip_mismatch, state, decoded_bits}} do
      {:ok, hex}
    end
  end

  # ---------------------------------------------------------------------------
  # Emit and compile all target artifacts from examples/cross_backend_hello.muro
  # ---------------------------------------------------------------------------

  @doc """
  Check the book, build the `Muro.IR.Eval` reference, emit Elixir, C, Rust,
  and (unless `gpu: false`) the WGSL/wgpu crate, and compile the minimal
  boundary binaries.
  """
  def prepare(opts \\ []) do
    book_src = Keyword.get(opts, :book, @default_book)
    gpu_mode = Keyword.get(opts, :gpu, :auto)
    keep_dir? = Keyword.has_key?(opts, :work_dir)

    work_dir =
      Keyword.get_lazy(opts, :work_dir, fn ->
        Path.join(
          System.tmp_dir!(),
          "muro_cross_backend_hello_#{System.unique_integer([:positive])}"
        )
      end)

    File.mkdir_p!(work_dir)
    work_book = Path.join(work_dir, "cross_backend_hello.muro")
    File.cp!(book_src, work_book)

    mod =
      Module.concat([
        Muro,
        CrossBackendHelloEmitted,
        :"M#{System.unique_integer([:positive])}"
      ])

    with {:ok, loaded} <- Muro.Load.file(work_book),
         erased = loaded |> Muro.Prelude.for_emit() |> Muro.Grade.erase_book(),
         {:ok, ir_funs} <- Muro.IR.elaborate(erased, closures: true, refuse_f32: false),
         {:ok, ex_src} <- Muro.emit_file(work_book, mod),
         _ = Code.compile_string(ex_src),
         {:ok, c_bin} <- build_c_hop(work_book, work_dir),
         {:ok, rust_bin} <- build_rust_hop(work_book, work_dir),
         {:ok, gpu_info} <- maybe_build_gpu_hop(work_book, work_dir, gpu_mode) do
      {:ok,
       %{
         book: book_src,
         work_book: work_book,
         work_dir: work_dir,
         keep_dir?: keep_dir?,
         elixir_mod: mod,
         ir_funs: ir_funs,
         c_bin: c_bin,
         rust_bin: rust_bin,
         gpu: gpu_info
       }}
    else
      {:error, reason} ->
        if not keep_dir?, do: File.rm_rf(work_dir)
        {:error, reason}
    end
  end

  @doc "Unload the dynamically compiled Elixir module and remove temporary files."
  def cleanup(env) when is_map(env) do
    if mod = Map.get(env, :elixir_mod) do
      :code.purge(mod)
      :code.delete(mod)
    end

    if not Map.get(env, :keep_dir?, false) and is_binary(Map.get(env, :work_dir)) do
      File.rm_rf(env.work_dir)
    end

    :ok
  end

  # ---------------------------------------------------------------------------
  # Reference evaluator (Muro.IR.Eval on stepVec and stepWord)
  # ---------------------------------------------------------------------------

  @doc "Evaluate one step via `Muro.IR.Eval` on the book's `stepVec` definition."
  def reference_step_vec(ir_funs, state) do
    with {:ok, bits} <- state_to_f32_bits(state),
         xs = mk_ir_vec(bits),
         ys = mk_ir_vec(selector_bits()),
         {:ok, out_v} <- Muro.IR.Eval.call(ir_funs, "stepVec", [xs, ys]),
         {:ok, out_bits} <- read_ir_vec(out_v) do
      f32_bits_to_state(out_bits)
    end
  end

  @doc "Evaluate one step via `Muro.IR.Eval` on the book's algebraic `stepWord` definition."
  def reference_step_word(ir_funs, %{step: s, phase: p, checksum: c}) do
    ir_st = {:con, "MachineState", "mState", [{:word, :u32, s}, ir_phase(p), {:word, :u32, c}]}

    with {:ok, {:con, "MachineState", "mState", [{:word, :u32, ns}, np, {:word, :u32, nc}]}} <-
           Muro.IR.Eval.call(ir_funs, "stepWord", [ir_st]),
         {:ok, np_code} <- phase_code_from_ir(np) do
      {:ok, %{step: ns, phase: np_code, checksum: nc}}
    else
      {:error, reason} -> {:error, reason}
      other -> {:error, {:unexpected_ir_state, other}}
    end
  end

  # ---------------------------------------------------------------------------
  # End-to-end tour
  # ---------------------------------------------------------------------------

  @doc """
  Run the full cross-backend tour:

      BEAM (Elixir) -> C -> Rust -> GPU (WGSL, if available) -> BEAM (Elixir)

  Options:
    * `:book` - path to `.muro` file (default `examples/cross_backend_hello.muro`)
    * `:gpu` - `:auto` (default, skip if unavailable), `true` (require GPU, error if unavailable), or `false` (skip GPU)
    * `:steps_per_hop` - positive integer (default `1`)
    * `:initial_state` - starting state (default `initial_state/0`)
    * `:work_dir` - optional build directory (preserved on exit when set)
    * `:env` - reuse a pre-built environment from `prepare/1`
    * `:tamper` - optional test hook `%{target: atom, kind: ...}` to inject faults
  """
  def run_tour(opts \\ []) do
    steps_per_hop = Keyword.get(opts, :steps_per_hop, 1)
    gpu_mode = Keyword.get(opts, :gpu, :auto)
    init = Keyword.get(opts, :initial_state, initial_state())
    tamper = Keyword.get(opts, :tamper)

    cond do
      not (is_integer(steps_per_hop) and steps_per_hop >= 1) ->
        {:error, {:invalid_steps_per_hop, steps_per_hop}}

      gpu_mode not in [:auto, true, false] ->
        {:error, {:invalid_gpu_option, gpu_mode}}

      true ->
        case Keyword.get(opts, :env) do
          nil ->
            case prepare(Keyword.take(opts, [:book, :gpu, :work_dir])) do
              {:ok, env} ->
                try do
                  execute_tour(env, init, steps_per_hop, gpu_mode, tamper)
                after
                  cleanup(env)
                end

              {:error, reason} ->
                {:error, reason}
            end

          env when is_map(env) ->
            execute_tour(env, init, steps_per_hop, gpu_mode, tamper)
        end
    end
  end

  defp execute_tour(env, init, steps_per_hop, gpu_mode, tamper) do
    plan = [
      {:beam, "BEAM (Elixir)", steps_per_hop},
      {:c, "C", steps_per_hop},
      {:rust, "Rust", steps_per_hop},
      {:gpu, "GPU (WGSL)", steps_per_hop},
      {:beam_return, "BEAM (Elixir)", steps_per_hop}
    ]

    with {:ok, _} <- verify_roundtrip(init) do
      walk_plan(plan, env, init, gpu_mode, tamper, %{
        initial_state: init,
        hops: [],
        lines: [],
        steps_checked: 0,
        roundtrips_checked: 0,
        gpu_ran?: false,
        gpu_skipped_reason: nil,
        gpu_adapter: nil
      })
    end
  end

  defp walk_plan([], env, state, _gpu_mode, _tamper, acc) do
    initial_phase_name = emitted_phase_name(env.elixir_mod, acc.initial_state.phase)
    final_phase_name = emitted_phase_name(env.elixir_mod, state.phase)

    {:ok,
     %{
       book: env.book,
       initial_state: acc.initial_state,
       initial_phase_name: initial_phase_name,
       final_state: state,
       final_phase_name: final_phase_name,
       hops: Enum.reverse(acc.hops),
       lines: Enum.reverse(acc.lines),
       steps_checked: acc.steps_checked,
       roundtrips_checked: acc.roundtrips_checked,
       gpu_ran?: acc.gpu_ran?,
       gpu_skipped_reason: acc.gpu_skipped_reason,
       gpu_adapter: acc.gpu_adapter
     }}
  end

  defp walk_plan([{:gpu, label, _steps} | rest], env, state, false, tamper, acc) do
    line = "[#{label}]    skipped (--no-gpu; continuing BEAM -> C -> Rust -> BEAM)"

    hop = %{
      target: :gpu,
      label: label,
      status: :skipped,
      reason: "disabled by --no-gpu",
      in_state: state,
      out_state: state,
      step_states: [],
      lines: [line]
    }

    acc2 = %{
      acc
      | hops: [hop | acc.hops],
        lines: [line | acc.lines],
        gpu_skipped_reason: "disabled by --no-gpu"
    }

    walk_plan(rest, env, state, false, tamper, acc2)
  end

  defp walk_plan([{:gpu, label, steps} | rest], env, state, gpu_mode, tamper, acc) do
    case env.gpu do
      {:unavailable, reason} when gpu_mode == true ->
        {:error, {:gpu_unavailable, reason}}

      {:unavailable, reason} ->
        line = "[#{label}]    skipped: #{reason} (continuing BEAM -> C -> Rust -> BEAM)"

        hop = %{
          target: :gpu,
          label: label,
          status: :skipped,
          reason: reason,
          in_state: state,
          out_state: state,
          step_states: [],
          lines: [line]
        }

        acc2 = %{
          acc
          | hops: [hop | acc.hops],
            lines: [line | acc.lines],
            gpu_skipped_reason: reason
        }

        walk_plan(rest, env, state, gpu_mode, tamper, acc2)

      {:ok, gpu_bin} ->
        case run_external_hop(env, :gpu, label, gpu_bin, state, steps, tamper) do
          {:skipped_no_adapter, _msg} when gpu_mode == true ->
            {:error, {:gpu_unavailable, "no adapter found"}}

          {:skipped_no_adapter, msg} ->
            line = "[#{label}]    #{msg} (continuing BEAM -> C -> Rust -> BEAM)"

            hop = %{
              target: :gpu,
              label: label,
              status: :skipped,
              reason: msg,
              in_state: state,
              out_state: state,
              step_states: [],
              lines: [line]
            }

            acc2 = %{
              acc
              | hops: [hop | acc.hops],
                lines: [line | acc.lines],
                gpu_skipped_reason: msg
            }

            walk_plan(rest, env, state, gpu_mode, tamper, acc2)

          {:ok, hop_result} ->
            acc2 = %{
              acc
              | hops: [hop_result | acc.hops],
                lines: Enum.reverse(hop_result.lines) ++ acc.lines,
                steps_checked: acc.steps_checked + length(hop_result.step_states),
                roundtrips_checked: acc.roundtrips_checked + 1,
                gpu_ran?: true,
                gpu_adapter: hop_result.adapter
            }

            walk_plan(rest, env, hop_result.out_state, gpu_mode, tamper, acc2)

          {:error, reason} ->
            {:error, reason}
        end
    end
  end

  defp walk_plan([{target, label, steps} | rest], env, state, gpu_mode, tamper, acc)
       when target in [:beam, :beam_return] do
    case run_beam_hop(env, target, label, state, steps, tamper) do
      {:ok, hop_result} ->
        acc2 = %{
          acc
          | hops: [hop_result | acc.hops],
            lines: Enum.reverse(hop_result.lines) ++ acc.lines,
            steps_checked: acc.steps_checked + length(hop_result.step_states),
            roundtrips_checked: acc.roundtrips_checked + 1
        }

        walk_plan(rest, env, hop_result.out_state, gpu_mode, tamper, acc2)

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp walk_plan([{target, label, steps} | rest], env, state, gpu_mode, tamper, acc)
       when target in [:c, :rust] do
    bin = if target == :c, do: env.c_bin, else: env.rust_bin

    case run_external_hop(env, target, label, bin, state, steps, tamper) do
      {:ok, hop_result} ->
        acc2 = %{
          acc
          | hops: [hop_result | acc.hops],
            lines: Enum.reverse(hop_result.lines) ++ acc.lines,
            steps_checked: acc.steps_checked + length(hop_result.step_states),
            roundtrips_checked: acc.roundtrips_checked + 1
        }

        walk_plan(rest, env, hop_result.out_state, gpu_mode, tamper, acc2)

      {:error, reason} ->
        {:error, reason}
    end
  end

  # ---------------------------------------------------------------------------
  # Individual hop runners with encode/decode + reference verification
  # ---------------------------------------------------------------------------

  defp run_beam_hop(env, target, label, in_state, steps, tamper) do
    with {:ok, in_hex} <- verify_roundtrip(in_state),
         wire_in = maybe_tamper_wire(in_hex, target, tamper),
         {:ok, recv_state} <- decode_hex(wire_in),
         :ok <- assert_receiver_matches_sender(target, in_state, recv_state),
         {:ok, step_records, out_state} <-
           step_elixir_n(env, recv_state, steps, target, tamper),
         {:ok, out_hex} <- encode_hex(out_state),
         {:ok, decoded_out} <- decode_hex(out_hex),
         :ok <-
           if(decoded_out == out_state,
             do: :ok,
             else: {:error, {:post_hop_roundtrip_mismatch, target, out_state, decoded_out}}
           ),
         :ok <- verify_steps_against_reference(env.ir_funs, target, in_state, step_records) do
      lines =
        Enum.map(step_records, fn %{state: st} ->
          format_hop_line(env.elixir_mod, label, "BEAM", st)
        end)

      {:ok,
       %{
         target: target,
         label: label,
         status: :ok,
         in_state: in_state,
         out_state: out_state,
         step_states: Enum.map(step_records, & &1.state),
         wire_in: in_hex,
         wire_out: out_hex,
         lines: lines,
         adapter: nil
       }}
    end
  end

  defp step_elixir_n(env, state, steps, target, tamper) do
    ys = mk_elixir_vec(selector_bits())

    Enum.reduce_while(1..steps, {:ok, [], state}, fn k, {:ok, acc, cur} ->
      with {:ok, bits} <- state_to_f32_bits(cur),
           xs = mk_elixir_vec(bits),
           out_v = apply(env.elixir_mod, :stepVec, [xs, ys]),
           {:ok, out_bits} <- read_elixir_vec(out_v),
           {:ok, next_st} <- f32_bits_to_state(out_bits),
           next_st = maybe_tamper_state(next_st, target, k, tamper),
           {:ok, step_hex} <- encode_hex(next_st) do
        {:cont, {:ok, acc ++ [%{k: k, state: next_st, hex: step_hex}], next_st}}
      else
        {:error, reason} -> {:halt, {:error, reason}}
      end
    end)
  end

  defp run_external_hop(env, target, label, bin, in_state, steps, tamper) do
    with {:ok, in_hex} <- verify_roundtrip(in_state) do
      wire_in = maybe_tamper_wire(in_hex, target, tamper)

      {out, status} =
        System.cmd(bin, [wire_in, Integer.to_string(steps)], stderr_to_stdout: true)

      cond do
        target == :gpu and status == 2 and String.contains?(out, "skipped: no adapter") ->
          {:skipped_no_adapter, "skipped: no adapter found"}

        status != 0 ->
          {:error, {:hop_failed, target, status, String.trim(out)}}

        true ->
          parse_and_verify_external(env, target, label, in_state, in_hex, steps, out, tamper)
      end
    end
  end

  defp parse_and_verify_external(env, target, label, in_state, in_hex, steps, out, tamper) do
    lines = String.split(out, "\n", trim: true)

    with {:ok, decoded_in_hex} <- extract_single(lines, "DECODED_IN "),
         {:ok, decoded_in_state} <- decode_hex(decoded_in_hex),
         decoded_in_state = maybe_tamper_decoded_in(decoded_in_state, target, tamper),
         :ok <- assert_receiver_matches_sender(target, in_state, decoded_in_state),
         :ok <-
           if(decoded_in_hex == in_hex,
             do: :ok,
             else: {:error, {:receiver_wire_echo_mismatch, target, in_hex, decoded_in_hex}}
           ),
         {:ok, step_records} <- extract_steps(lines, target, steps, tamper),
         {:ok, out_hex} <- extract_single(lines, "ENCODED_OUT "),
         {:ok, out_state} <- decode_hex(out_hex),
         out_state = maybe_tamper_final(out_state, target, tamper),
         {:ok, _} <- verify_roundtrip(out_state),
         :ok <-
           if(List.last(step_records).state == out_state,
             do: :ok,
             else:
               {:error, {:final_step_mismatch, target, List.last(step_records).state, out_state}}
           ),
         :ok <- verify_steps_against_reference(env.ir_funs, target, in_state, step_records),
         :ok <- verify_external_display_text(env.elixir_mod, target, label, step_records) do
      adapter = extract_adapter(lines)
      formatted = format_external_lines(env.elixir_mod, target, label, adapter, step_records)

      {:ok,
       %{
         target: target,
         label: label,
         status: :ok,
         in_state: in_state,
         out_state: out_state,
         step_states: Enum.map(step_records, & &1.state),
         wire_in: in_hex,
         wire_out: out_hex,
         lines: formatted,
         adapter: adapter
       }}
    end
  end

  defp assert_receiver_matches_sender(_target, expected, got) when expected == got, do: :ok

  defp assert_receiver_matches_sender(target, expected, got) do
    {:error, {:receiver_decode_mismatch, target, expected, got}}
  end

  defp verify_steps_against_reference(ir_funs, target, start_state, step_records) do
    Enum.reduce_while(step_records, {:ok, start_state}, fn rec, {:ok, prev} ->
      with {:ok, ref_vec} <- reference_step_vec(ir_funs, prev),
           {:ok, ref_word} <- reference_step_word(ir_funs, prev),
           :ok <-
             if(ref_vec == ref_word,
               do: :ok,
               else: {:error, {:reference_internal_mismatch, prev, ref_vec, ref_word}}
             ) do
        if rec.state == ref_vec do
          {:cont, {:ok, rec.state}}
        else
          {:halt, {:error, {:hop_result_mismatch, target, rec.k, ref_vec, rec.state}}}
        end
      else
        {:error, reason} -> {:halt, {:error, reason}}
      end
    end)
    |> case do
      {:ok, _} -> :ok
      {:error, _} = err -> err
    end
  end

  # ---------------------------------------------------------------------------
  # Building target binaries from Muro's existing emitters
  # ---------------------------------------------------------------------------

  defp build_c_hop(work_book, work_dir) do
    cc = System.find_executable("cc")

    if is_nil(cc) do
      {:error, :missing_c_compiler}
    else
      with {:ok, _files} <- Muro.emit_c(work_book, nif: false) do
        glue_dst = Path.join(work_dir, "c_hop.c")
        File.cp!(Path.join(@glue_dir, "c_hop.c"), glue_dst)
        bin = Path.join(work_dir, "c_hop")

        {out, status} =
          System.cmd(
            cc,
            [
              "-Wall",
              "-Wextra",
              "-Werror",
              "-std=c11",
              "-Wpedantic",
              "cross_backend_hello.c",
              "c_hop.c",
              "-o",
              bin
            ],
            cd: work_dir,
            stderr_to_stdout: true
          )

        if status == 0, do: {:ok, bin}, else: {:error, {:c_compile_failed, out}}
      end
    end
  end

  defp build_rust_hop(work_book, work_dir) do
    rustc = System.find_executable("rustc")

    if is_nil(rustc) do
      {:error, :missing_rust_compiler}
    else
      with {:ok, [rs_path | _]} <- Muro.emit_rust(work_book) do
        emitted_rs = File.read!(rs_path)
        glue_rs = File.read!(Path.join(@glue_dir, "rust_hop.rs"))
        main_rs = Path.join(work_dir, "rust_hop_main.rs")
        File.write!(main_rs, emitted_rs <> "\n" <> glue_rs)
        bin = Path.join(work_dir, "rust_hop")

        {out, status} =
          System.cmd(
            rustc,
            ["--edition", "2021", "-D", "warnings", "rust_hop_main.rs", "-o", bin],
            cd: work_dir,
            stderr_to_stdout: true
          )

        if status == 0, do: {:ok, bin}, else: {:error, {:rust_compile_failed, out}}
      end
    end
  end

  defp maybe_build_gpu_hop(_work_book, _work_dir, false), do: {:ok, {:unavailable, "disabled"}}

  defp maybe_build_gpu_hop(work_book, work_dir, gpu_mode) do
    cargo = System.find_executable("cargo")

    cond do
      is_nil(cargo) ->
        unavailable_gpu(gpu_mode, "cargo not found")

      not gpu_driver_likely_available?() ->
        unavailable_gpu(gpu_mode, "no adapter found")

      true ->
        wgsl_dir = Path.join(work_dir, "wgsl")
        File.mkdir_p!(wgsl_dir)

        with {:ok, _paths} <- Muro.emit_wgsl(work_book, out: wgsl_dir) do
          bin_dir = Path.join(wgsl_dir, "src/bin")
          File.mkdir_p!(bin_dir)
          File.cp!(Path.join(@glue_dir, "gpu_hop.rs"), Path.join(bin_dir, "gpu_hop.rs"))

          target_dir = gpu_target_dir()
          File.mkdir_p!(target_dir)
          env = System.get_env() |> Map.put("CARGO_TARGET_DIR", target_dir) |> Map.to_list()

          {out, status} =
            System.cmd(
              cargo,
              ["build", "--quiet", "--release", "--bin", "gpu_hop", "-j", "2"],
              cd: wgsl_dir,
              stderr_to_stdout: true,
              env: env
            )

          if status == 0 do
            {:ok, {:ok, Path.join([target_dir, "release", "gpu_hop"])}}
          else
            {:error, {:gpu_compile_failed, out}}
          end
        end
    end
  end

  defp unavailable_gpu(true, reason), do: {:error, {:gpu_unavailable, reason}}
  defp unavailable_gpu(_gpu_mode, reason), do: {:ok, {:unavailable, reason}}

  @doc "Shared Cargo target directory used to avoid cold wgpu rebuilds."
  def gpu_target_dir do
    System.get_env("MURO_GPU_TARGET_DIR") ||
      Path.join(System.get_env("MURO_TEST_SHARED_TMP") || System.tmp_dir!(), "muro_gpu_target")
  end

  defp gpu_driver_likely_available? do
    case :os.type() do
      {:unix, :linux} ->
        env_icd? =
          Enum.any?(~w(VK_ICD_FILENAMES VK_DRIVER_FILES WGPU_BACKEND), fn var ->
            case System.get_env(var) do
              val when is_binary(val) and val != "" -> true
              _ -> false
            end
          end)

        icd_dirs = [
          "/usr/share/vulkan/icd.d",
          "/etc/vulkan/icd.d",
          "/usr/local/share/vulkan/icd.d",
          Path.expand("~/.config/vulkan/icd.d")
        ]

        icd_file? =
          Enum.any?(icd_dirs, fn dir ->
            case File.ls(dir) do
              {:ok, files} -> Enum.any?(files, &String.ends_with?(&1, ".json"))
              _ -> false
            end
          end)

        dri_device? =
          case File.ls("/dev/dri") do
            {:ok, entries} ->
              Enum.any?(
                entries,
                &(String.starts_with?(&1, "renderD") or String.starts_with?(&1, "card"))
              )

            _ ->
              false
          end

        env_icd? or icd_file? or dri_device?

      _ ->
        true
    end
  end

  # ---------------------------------------------------------------------------
  # Formatting and parsing helpers
  # ---------------------------------------------------------------------------

  @doc "Format a tour report as printable text."
  def format_report(report) when is_map(report) do
    init = report.initial_state
    fin = report.final_state

    header = [
      "Cross-backend hello world tour (tested, not certified; see issue #679 after #673)",
      "Book: #{Path.relative_to_cwd(report.book)}",
      "Initial state: step=#{init.step} phase=#{report.initial_phase_name} checksum=#{init.checksum}",
      ""
    ]

    footer = [
      "",
      "Final state returned to BEAM: step=#{fin.step} phase=#{report.final_phase_name} checksum=#{fin.checksum}",
      "Reference checks (Muro.IR.Eval stepVec + stepWord): #{report.steps_checked}/#{report.steps_checked} steps matched",
      "Wire round-trip checks (encode/decode): #{report.roundtrips_checked}/#{report.roundtrips_checked} hops matched",
      "Note: this demo is tested, not certified. Certification is tracked in #679 after #673."
    ]

    Enum.join(header ++ report.lines ++ footer, "\n") <> "\n"
  end

  defp emitted_phase_name(elixir_mod, phase_code) do
    apply(elixir_mod, :phaseName, [apply(elixir_mod, :phaseOfCode, [phase_code])])
  end

  defp expected_hop_text(elixir_mod, target_name, %{step: s, phase: p, checksum: c}) do
    greet = apply(elixir_mod, :helloWord, [])
    pname = emitted_phase_name(elixir_mod, p)
    "#{greet} from #{target_name}, step #{s} (phase=#{pname}, checksum=#{c})"
  end

  defp format_hop_line(elixir_mod, bracket_label, target_name, state) do
    pad = String.pad_trailing("[#{bracket_label}]", 16)
    "#{pad}#{expected_hop_text(elixir_mod, target_name, state)}"
  end

  defp verify_external_display_text(_elixir_mod, :gpu, _label, step_records) do
    Enum.reduce_while(step_records, :ok, fn %{k: k, text: got}, :ok ->
      if got == "" do
        {:cont, :ok}
      else
        {:halt, {:error, {:hop_display_text_mismatch, :gpu, k, "", got}}}
      end
    end)
  end

  defp verify_external_display_text(elixir_mod, target, label, step_records)
       when target in [:c, :rust] do
    Enum.reduce_while(step_records, :ok, fn %{k: k, state: st, text: got}, :ok ->
      expected = expected_hop_text(elixir_mod, label, st)

      if got == expected do
        {:cont, :ok}
      else
        {:halt, {:error, {:hop_display_text_mismatch, target, k, expected, got}}}
      end
    end)
  end

  defp format_external_lines(elixir_mod, :gpu, label, adapter, step_records) do
    pad = String.pad_trailing("[#{label}]", 16)

    adapter_lines =
      case adapter do
        %{name: n, device_type: dt, backend: bk} ->
          ["#{pad}adapter: #{n} (#{bk} / #{dt})"]

        _ ->
          []
      end

    step_lines =
      Enum.map(step_records, fn %{state: st} ->
        format_hop_line(elixir_mod, label, "GPU (WGSL)", st)
      end)

    adapter_lines ++ step_lines
  end

  defp format_external_lines(_elixir_mod, _target, label, _adapter, step_records) do
    pad = String.pad_trailing("[#{label}]", 16)
    Enum.map(step_records, fn %{text: text} -> "#{pad}#{text}" end)
  end

  defp extract_single(lines, prefix) do
    case Enum.filter(lines, &String.starts_with?(&1, prefix)) do
      [line] -> {:ok, String.trim(String.replace_prefix(line, prefix, ""))}
      [] -> {:error, {:missing_output_line, prefix}}
      many -> {:error, {:duplicate_output_line, prefix, length(many)}}
    end
  end

  defp extract_steps(lines, target, expected_steps, tamper) do
    step_lines = Enum.filter(lines, &String.starts_with?(&1, "STEP "))

    if length(step_lines) != expected_steps do
      {:error, {:step_count_mismatch, target, expected_steps, length(step_lines)}}
    else
      Enum.reduce_while(Enum.with_index(step_lines, 1), {:ok, []}, fn {line, idx}, {:ok, acc} ->
        case String.split(line, " ", parts: 4) do
          ["STEP", k_str, hex | rest] ->
            with {^idx, ""} <- Integer.parse(k_str),
                 {:ok, st} <- decode_hex(hex) do
              st2 = maybe_tamper_state(st, target, idx, tamper)

              text =
                case rest do
                  [t] -> t
                  [] -> ""
                end
                |> maybe_tamper_text(target, idx, tamper)

              {:cont, {:ok, acc ++ [%{k: idx, state: st2, hex: hex, text: text}]}}
            else
              {:error, reason} -> {:halt, {:error, reason}}
              other -> {:halt, {:error, {:bad_step_line, target, line, other}}}
            end

          _ ->
            {:halt, {:error, {:bad_step_line, target, line}}}
        end
      end)
    end
  end

  defp extract_adapter(lines) do
    name = find_prefixed(lines, "adapter: ")
    device_type = find_prefixed(lines, "device_type: ")
    backend = find_prefixed(lines, "backend: ")

    if name && device_type && backend do
      %{name: name, device_type: device_type, backend: backend}
    else
      nil
    end
  end

  defp find_prefixed(lines, prefix) do
    Enum.find_value(lines, fn line ->
      if String.starts_with?(line, prefix) do
        line |> String.replace_prefix(prefix, "") |> String.trim()
      end
    end)
  end

  # ---------------------------------------------------------------------------
  # Tamper hooks (used strictly by negative tests)
  # ---------------------------------------------------------------------------

  defp maybe_tamper_wire(_hex, target, %{target: target, kind: {:corrupt_wire, bad_hex}}),
    do: bad_hex

  defp maybe_tamper_wire(hex, _target, _tamper), do: hex

  defp maybe_tamper_decoded_in(st, target, %{target: target, kind: :corrupt_decoded_in}) do
    %{st | step: st.step + 1}
  end

  defp maybe_tamper_decoded_in(st, _target, _tamper), do: st

  defp maybe_tamper_state(st, target, 1, %{target: target, kind: :corrupt_result}) do
    %{st | checksum: st.checksum + 1}
  end

  defp maybe_tamper_state(st, _target, _k, _tamper), do: st

  defp maybe_tamper_final(st, target, %{target: target, kind: :corrupt_result}) do
    %{st | checksum: st.checksum + 1}
  end

  defp maybe_tamper_final(st, target, %{target: target, kind: :corrupt_final}) do
    %{st | step: st.step + 1}
  end

  defp maybe_tamper_final(st, _target, _tamper), do: st

  defp maybe_tamper_text(
         _text,
         target,
         1,
         %{target: target, kind: {:corrupt_display_text, bad_text}}
       ),
       do: bad_text

  defp maybe_tamper_text(text, target, 1, %{target: target, kind: :corrupt_display_text}) do
    String.replace(text, "phase=", "phase=tampered_")
  end

  defp maybe_tamper_text(text, _target, _k, _tamper), do: text

  # ---------------------------------------------------------------------------
  # Low-level Vec / F32 / Phase representation helpers
  # ---------------------------------------------------------------------------

  defp selector_bits do
    [int_to_f32_bits(0), int_to_f32_bits(1), int_to_f32_bits(2)]
  end

  defp int_to_f32_bits(n) when is_integer(n) and n >= 0 and n <= @max_exact_f32_int do
    <<bits::unsigned-32-native>> = <<n * 1.0::float-32-native>>
    bits
  end

  defp f32_bits_to_exact_u32(0), do: {:ok, 0}

  defp f32_bits_to_exact_u32(bits) when is_integer(bits) and bits >= 0 and bits <= 0xFFFF_FFFF do
    sign = Bitwise.bsr(bits, 31)
    exp = Bitwise.band(Bitwise.bsr(bits, 23), 0xFF)

    cond do
      sign != 0 ->
        {:error, {:negative_or_neg_zero_f32, bits}}

      exp == 0xFF ->
        {:error, {:non_finite_f32, bits}}

      true ->
        <<f::float-32-native>> = <<bits::unsigned-32-native>>

        if f >= 0.0 and f <= @max_exact_f32_int * 1.0 do
          iv = trunc(f)

          if int_to_f32_bits(iv) == bits do
            {:ok, iv}
          else
            {:error, {:non_integer_f32, f, bits}}
          end
        else
          {:error, {:f32_out_of_range, f, bits}}
        end
    end
  end

  defp f32_bits_to_exact_u32(other), do: {:error, {:bad_f32_bits, other}}

  defp mk_ir_vec(bits_list) do
    bits_list
    |> Enum.reverse()
    |> Enum.with_index()
    |> Enum.reduce({:con, "Vec", "vnil", []}, fn {b, k}, acc ->
      {:con, "Vec", "vcons", [{:nat, k}, {:f32, b}, acc]}
    end)
  end

  defp read_ir_vec(v), do: read_ir_vec(v, [])

  defp read_ir_vec({:con, "Vec", "vnil", []}, acc), do: {:ok, Enum.reverse(acc)}

  defp read_ir_vec({:con, "Vec", "vcons", [_, {:f32, b}, rest]}, acc),
    do: read_ir_vec(rest, [b | acc])

  defp read_ir_vec(other, _acc), do: {:error, {:bad_ir_vec, other}}

  defp mk_elixir_vec(bits_list) do
    bits_list
    |> Enum.reverse()
    |> Enum.with_index()
    |> Enum.reduce(:vnil, fn {b, k}, acc -> {:vcons, k, b, acc} end)
  end

  defp read_elixir_vec(v), do: read_elixir_vec(v, [])

  defp read_elixir_vec(:vnil, acc), do: {:ok, Enum.reverse(acc)}
  defp read_elixir_vec({:vcons, _k, b, rest}, acc), do: read_elixir_vec(rest, [b | acc])
  defp read_elixir_vec(other, _acc), do: {:error, {:bad_elixir_vec, other}}

  defp ir_phase(0), do: {:con, "Phase", "pGreet", []}
  defp ir_phase(1), do: {:con, "Phase", "pCount", []}
  defp ir_phase(2), do: {:con, "Phase", "pRelay", []}
  defp ir_phase(3), do: {:con, "Phase", "pReturn", []}

  defp phase_code_from_ir({:con, "Phase", "pGreet", []}), do: {:ok, 0}
  defp phase_code_from_ir({:con, "Phase", "pCount", []}), do: {:ok, 1}
  defp phase_code_from_ir({:con, "Phase", "pRelay", []}), do: {:ok, 2}
  defp phase_code_from_ir({:con, "Phase", "pReturn", []}), do: {:ok, 3}
  defp phase_code_from_ir(other), do: {:error, {:unknown_ir_phase, other}}
end
