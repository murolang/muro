defmodule Muro.CrossBackendSort do
  @moduledoc """
  BEAM controller for the cross-backend odd-even transposition sorting demo.

  Drives one checked Muro book (`examples/cross_backend_sort.muro`) across
  Muro's existing emitters, one pass per hop:

      BEAM (Elixir) -> C -> Rust -> GPU (WGSL via wgpu) -> BEAM (Elixir) ...

  looping around the ring until `n` passes have executed and returning the
  sorted state to BEAM.

  Every hop executes the same emitted `passVec` function (`gfold2u32`),
  exchanges a variable-length first-order wire state frame (`MCS1` v1),
  verifies encode/decode round-trip on both sender and receiver, and compares
  every pass against `Muro.IR.Eval` on the same book (`passVec` and
  `passState`). On return to BEAM, the controller verifies that the final
  output is ordered, has equal length, is a permutation with identical element
  multiplicities, and agrees with `sortU32` on the book.

  `mix muro.check` accepts the book with zero axioms and zero holes (which does
  not make every theorem unconditional). Unconditionally proved for every
  `List U32`: length, permutation (`Perm U32`), and multiplicity (`countU32`);
  the per-pass 0-1 progress invariant is proved for `List Bool` and is not a
  conjunct of `SortSpecU32`. `U32` orderedness (`sortU32-ordered-toNat`,
  `sortU32-ordered`, `sortU32-spec`) assumes `AllPairsLeiSound`, discharged in
  `sortU32-val8-spec` for `Val8` (the eight values `0, 1, 3, 7, 19, 42, 99, 255`,
  not all 8-bit values; `demo-sort-spec` is the demo instance) and not proved
  for an open `U32`. `passVec` agreement is bounded: one pass for lengths `0..5`,
  unconditional full-run equations to `sortU32` for lengths `2..4` (while
  `passVec-N-sort-spec` still takes `AllPairsLeiSound`), plus the eight closed
  default demo hops. Emitted backends and `MCS1` crossings are tested, not
  certified (tracked in issue #679 after #673).
  """

  @wire_magic "MCS1"
  @wire_version 1
  @header_bytes 20
  @max_array_len 1024
  @max_pass 1_000_000
  @max_u32 0xFFFF_FFFF
  @glue_dir __DIR__
  @default_book Path.expand("../../examples/cross_backend_sort.muro", __DIR__)
  @default_demo_elems [42, 7, 19, 7, 3, 99, 1, 0]

  @type state :: %{
          len: non_neg_integer(),
          pass: non_neg_integer(),
          checksum: non_neg_integer(),
          elems: [non_neg_integer()]
        }

  @doc "Path to the default cross-backend sorting Muro book."
  def book_path, do: @default_book

  @doc "Maximum supported array length on the MCS1 v1 wire frame."
  def max_array_len, do: @max_array_len

  @doc "Maximum supported pass counter on the MCS1 v1 wire frame."
  def max_pass, do: @max_pass

  @doc "Default 8-element demo input `[42, 7, 19, 7, 3, 99, 1, 0]`."
  def default_elems, do: @default_demo_elems

  @doc "Construct an initial `SortState` map (`pass=0, checksum=0`) for a list of `U32` integers."
  def initial_state(elems \\ @default_demo_elems)

  def initial_state(elems) when is_list(elems) do
    len = length(elems)

    cond do
      len > @max_array_len ->
        {:error, {:length_out_of_range, len}}

      not Enum.all?(elems, &u32?/1) ->
        {:error, {:invalid_elements, elems}}

      true ->
        {:ok, %{len: len, pass: 0, checksum: 0, elems: elems}}
    end
  end

  def initial_state(other), do: {:error, {:invalid_elements, other}}

  # ---------------------------------------------------------------------------
  # Widened variable-length wire codec (MCS1 v1: 20 + 4 * len little-endian bytes)
  # ---------------------------------------------------------------------------

  @doc """
  Encode a widened sorting state to a `20 + 4 * len` byte little-endian frame:

    * bytes `0..3`: ASCII magic `"MCS1"`
    * bytes `4..7`: `version = 1` (`u32` little-endian)
    * bytes `8..11`: `len` (`u32` little-endian, `0 <= len <= 1024`)
    * bytes `12..15`: `pass` (`u32` little-endian, `0 <= pass <= 1_000_000`)
    * bytes `16..19`: `checksum` (`u32` little-endian, `0 <= checksum <= 2^32 - 1`)
    * bytes `20..`: `len` elements (`u32` little-endian each)
  """
  def encode_state(%{len: len, pass: pass, checksum: chk, elems: elems} = st)
      when is_integer(len) and is_integer(pass) and is_integer(chk) and is_list(elems) do
    cond do
      len < 0 or len > @max_array_len ->
        {:error, {:length_out_of_range, len}}

      length(elems) != len ->
        {:error, {:state_length_mismatch, len, length(elems)}}

      pass < 0 or pass > @max_pass ->
        {:error, {:pass_out_of_range, pass}}

      not u32?(chk) ->
        {:error, {:checksum_out_of_range, chk}}

      not Enum.all?(elems, &u32?/1) ->
        {:error, {:invalid_elements, st}}

      true ->
        elem_bin =
          for x <- elems, into: <<>> do
            <<x::little-unsigned-32>>
          end

        {:ok,
         <<@wire_magic::binary, @wire_version::little-unsigned-32, len::little-unsigned-32,
           pass::little-unsigned-32, chk::little-unsigned-32, elem_bin::binary>>}
    end
  end

  def encode_state(other), do: {:error, {:invalid_state, other}}

  @doc "Decode an `MCS1` v1 wire frame into a state map."
  def decode_state(
        <<@wire_magic::binary, @wire_version::little-unsigned-32, len::little-unsigned-32,
          pass::little-unsigned-32, chk::little-unsigned-32, rest::binary>> = bin
      ) do
    expected_total = @header_bytes + 4 * len

    cond do
      len > @max_array_len ->
        {:error, {:length_out_of_range, len}}

      pass > @max_pass ->
        {:error, {:pass_out_of_range, pass}}

      byte_size(bin) != expected_total ->
        {:error, {:wire_element_length_mismatch, len, byte_size(bin)}}

      true ->
        elems = for <<x::little-unsigned-32 <- rest>>, do: x
        {:ok, %{len: len, pass: pass, checksum: chk, elems: elems}}
    end
  end

  def decode_state(<<magic::binary-size(4), _::binary>> = bin)
      when byte_size(bin) >= @header_bytes and magic != @wire_magic do
    {:error, {:bad_magic, magic, byte_size(bin)}}
  end

  def decode_state(<<@wire_magic::binary, ver::little-unsigned-32, _::binary>> = bin)
      when byte_size(bin) >= @header_bytes and ver != @wire_version do
    {:error, {:bad_version, ver}}
  end

  def decode_state(bin) when is_binary(bin) do
    {:error, {:bad_wire_length, byte_size(bin)}}
  end

  def decode_state(other), do: {:error, {:bad_wire_value, other}}

  @doc "Encode a state as lowercase hexadecimal."
  def encode_hex(state) do
    with {:ok, raw} <- encode_state(state) do
      {:ok, Base.encode16(raw, case: :lower)}
    end
  end

  @doc "Decode a hexadecimal wire frame into a state."
  def decode_hex(hex) when is_binary(hex) do
    case Base.decode16(hex, case: :mixed) do
      {:ok, raw} -> decode_state(raw)
      :error -> {:error, {:invalid_hex, hex}}
    end
  end

  def decode_hex(other), do: {:error, {:invalid_hex, other}}

  @doc "Pack a state into the `len + 3` `U32` lanes `[len, pass, checksum | elems]`."
  def state_to_u32_lanes(%{len: len, pass: pass, checksum: chk, elems: elems} = st) do
    with {:ok, _} <- encode_state(st) do
      {:ok, [len, pass, chk | elems]}
    end
  end

  def state_to_u32_lanes(other), do: {:error, {:invalid_state, other}}

  @doc "Unpack `len + 3` `U32` lanes `[len, pass, checksum | elems]` back into a state."
  def u32_lanes_to_state(lanes, expected_len \\ nil)

  def u32_lanes_to_state([len, pass, chk | elems], expected_len)
      when is_integer(len) and is_integer(pass) and is_integer(chk) and is_list(elems) do
    cond do
      expected_len != nil and len != expected_len ->
        {:error, {:lane_length_header_mismatch, expected_len, len}}

      len < 0 or len > @max_array_len ->
        {:error, {:length_out_of_range, len}}

      length(elems) != len ->
        {:error, {:lane_count_mismatch, len + 3, length(elems) + 3}}

      pass < 0 or pass > @max_pass ->
        {:error, {:pass_out_of_range, pass}}

      not (u32?(chk) and Enum.all?(elems, &u32?/1)) ->
        {:error, {:lane_word_out_of_range, [len, pass, chk | elems]}}

      true ->
        {:ok, %{len: len, pass: pass, checksum: chk, elems: elems}}
    end
  end

  def u32_lanes_to_state(other, _expected_len), do: {:error, {:bad_u32_lanes, other}}

  @doc "Verify binary wire, hex wire, and `U32` lane round-trips for `state`."
  def verify_roundtrip(state) do
    with {:ok, raw} <- encode_state(state),
         {:ok, decoded} <- decode_state(raw),
         true <- decoded == state || {:error, {:wire_roundtrip_mismatch, state, decoded}},
         {:ok, hex} <- encode_hex(state),
         {:ok, decoded_hex} <- decode_hex(hex),
         true <- decoded_hex == state || {:error, {:hex_roundtrip_mismatch, state, decoded_hex}},
         {:ok, lanes} <- state_to_u32_lanes(state),
         {:ok, decoded_lanes} <- u32_lanes_to_state(lanes, state.len),
         true <-
           decoded_lanes == state || {:error, {:lane_roundtrip_mismatch, state, decoded_lanes}} do
      {:ok, hex}
    end
  end

  # ---------------------------------------------------------------------------
  # Emit and compile all target artifacts from examples/cross_backend_sort.muro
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
          "muro_cross_backend_sort_#{System.unique_integer([:positive])}"
        )
      end)

    File.mkdir_p!(work_dir)
    work_book = Path.join(work_dir, "cross_backend_sort.muro")
    File.cp!(book_src, work_book)

    mod =
      Module.concat([
        Muro,
        CrossBackendSortEmitted,
        :"M#{System.unique_integer([:positive])}"
      ])

    with :ok <- Muro.check_file(work_book),
         {:ok, loaded} <- Muro.Load.file(work_book),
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
  # Reference evaluator (Muro.IR.Eval on passVec, passState, runPasses, sortU32)
  # ---------------------------------------------------------------------------

  @doc "Evaluate one pass via `Muro.IR.Eval` on the book's `passVec` definition."
  def reference_pass_vec(ir_funs, %{len: len, pass: pass} = state) do
    with {:ok, lanes} <- state_to_u32_lanes(state),
         m = len + 3,
         xs = mk_ir_vec(lanes),
         ys = mk_ir_vec(selector_words(m)),
         {:ok, out_v} <-
           Muro.IR.Eval.call(ir_funs, "passVec", [
             {:word, :u32, len},
             {:word, :u32, pass},
             xs,
             ys
           ]),
         {:ok, out_lanes} <- read_ir_vec(out_v) do
      u32_lanes_to_state(out_lanes, len)
    end
  end

  @doc "Evaluate one pass via `Muro.IR.Eval` on the book's algebraic `passState` definition."
  def reference_pass_state(ir_funs, %{len: len, pass: pass, checksum: chk, elems: elems}) do
    ir_st =
      {:con, "SortState", "sState",
       [{:word, :u32, len}, {:word, :u32, pass}, {:word, :u32, chk}, mk_ir_list(elems)]}

    with {:ok,
          {:con, "SortState", "sState",
           [{:word, :u32, nlen}, {:word, :u32, npass}, {:word, :u32, nchk}, ir_elems]}} <-
           Muro.IR.Eval.call(ir_funs, "passState", [ir_st]),
         {:ok, out_elems} <- read_ir_list(ir_elems) do
      {:ok, %{len: nlen, pass: npass, checksum: nchk, elems: out_elems}}
    else
      {:error, reason} -> {:error, reason}
      other -> {:error, {:unexpected_ir_state, other}}
    end
  end

  @doc "Evaluate `sortU32` via `Muro.IR.Eval` on a list of `U32` elements."
  def reference_sort_u32(ir_funs, elems) when is_list(elems) do
    with {:ok, out_ir} <- Muro.IR.Eval.call(ir_funs, "sortU32", [mk_ir_list(elems)]) do
      read_ir_list(out_ir)
    end
  end

  # ---------------------------------------------------------------------------
  # End-to-end sorting tour
  # ---------------------------------------------------------------------------

  @doc """
  Run the cross-backend odd-even transposition sort tour, one pass per hop,
  looping around `BEAM (Elixir) -> C -> Rust -> GPU (WGSL)` until `passes`
  passes have completed and returning the final state to BEAM.

  Options:
    * `:book` - path to `.muro` file (default `examples/cross_backend_sort.muro`)
    * `:gpu` - `:auto` (default, skip if unavailable), `true` (require GPU, error if unavailable), or `false` (skip GPU)
    * `:elems` - input list of `U32` integers (default `demoInput` emitted from the book)
    * `:initial_state` - explicit initial state map (overrides `:elems`)
    * `:passes` - total passes to execute (default `len`, i.e. `initial_state.len`)
    * `:work_dir` - optional build directory (preserved on exit when set)
    * `:env` - reuse a pre-built environment from `prepare/1`
    * `:tamper` - optional test hook `%{target: atom, ...}` to inject faults
  """
  def run_tour(opts \\ []) do
    gpu_mode = Keyword.get(opts, :gpu, :auto)
    tamper = Keyword.get(opts, :tamper)

    if gpu_mode not in [:auto, true, false] do
      {:error, {:invalid_gpu_option, gpu_mode}}
    else
      case Keyword.get(opts, :env) do
        nil ->
          case prepare(Keyword.take(opts, [:book, :gpu, :work_dir])) do
            {:ok, env} ->
              try do
                execute_with_env(env, opts, gpu_mode, tamper)
              after
                cleanup(env)
              end

            {:error, reason} ->
              {:error, reason}
          end

        env when is_map(env) ->
          execute_with_env(env, opts, gpu_mode, tamper)
      end
    end
  end

  defp execute_with_env(env, opts, gpu_mode, tamper) do
    with {:ok, init} <- resolve_initial_state(env, opts),
         {:ok, target_passes} <- resolve_target_passes(init, opts),
         :ok <- ensure_gpu_mode_feasible(env, target_passes, gpu_mode),
         {:ok, init_hex} <- verify_roundtrip(init) do
      ring = [
        {:beam, "BEAM (Elixir)"},
        {:c, "C"},
        {:rust, "Rust"},
        {:gpu, "GPU (WGSL)"}
      ]

      initial_ring =
        if gpu_mode == true and target_passes in 1..3 do
          Enum.take(ring, target_passes - 1) ++ [{:gpu, "GPU (WGSL)"}]
        else
          ring
        end

      acc0 = %{
        initial_state: init,
        target_passes: target_passes,
        completed_passes: 0,
        hops: [],
        lines: [],
        passes_checked: 0,
        roundtrips_checked: 1,
        gpu_ran?: false,
        gpu_skipped_reported?: false,
        gpu_skipped_reason: nil,
        gpu_adapter: nil,
        last_wire_hex: init_hex,
        last_active_target: :beam
      }

      walk_ring(initial_ring, ring, env, init, gpu_mode, tamper, acc0)
    end
  end

  defp ensure_gpu_mode_feasible(env, target_passes, true) do
    case env.gpu do
      {:unavailable, reason} ->
        {:error, {:gpu_unavailable, reason}}

      {:ok, _bin} when target_passes == 0 ->
        {:error, {:gpu_requires_positive_passes, 0}}

      {:ok, _bin} ->
        :ok
    end
  end

  defp ensure_gpu_mode_feasible(_env, _target_passes, _gpu_mode), do: :ok

  @doc """
  Return the planned sequence of active hop targets (`:beam`, `:c`, `:rust`, `:gpu`)
  for `target_passes` passes given `gpu_mode` and whether GPU is active in the ring.
  """
  def planned_targets(0, _gpu_mode, _gpu_active?), do: []

  def planned_targets(target_passes, true, true)
      when is_integer(target_passes) and target_passes in 1..3 do
    Enum.take([:beam, :c, :rust], target_passes - 1) ++ [:gpu]
  end

  def planned_targets(target_passes, _gpu_mode, gpu_active?)
      when is_integer(target_passes) and target_passes > 0 and is_boolean(gpu_active?) do
    active_ring = if gpu_active?, do: [:beam, :c, :rust, :gpu], else: [:beam, :c, :rust]
    active_ring |> Stream.cycle() |> Enum.take(target_passes)
  end

  @doc """
  Compute the expected number of `MCS1` wire round-trip checks independently from
  the planned tour parameters: 1 initial check + 1 per planned pass + 1 return
  crossing to BEAM when the final planned hop executes on an external target.
  """
  def expected_roundtrips(target_passes, gpu_mode, gpu_active?)
      when is_integer(target_passes) and target_passes >= 0 and is_boolean(gpu_active?) do
    case planned_targets(target_passes, gpu_mode, gpu_active?) do
      [] ->
        1

      targets ->
        return_crossing = if List.last(targets) == :beam, do: 0, else: 1
        1 + length(targets) + return_crossing
    end
  end

  defp resolve_initial_state(env, opts) do
    cond do
      Keyword.has_key?(opts, :initial_state) ->
        st = opts[:initial_state]

        with {:ok, _} <- encode_state(st) do
          {:ok, st}
        end

      Keyword.has_key?(opts, :elems) ->
        with {:ok, st} <- initial_state(opts[:elems]),
             :ok <- verify_mk_init_state(env, st) do
          {:ok, st}
        end

      true ->
        elems = emitted_demo_input(env.elixir_mod)

        with {:ok, st} <- initial_state(elems),
             :ok <- verify_mk_init_state(env, st) do
          {:ok, st}
        end
    end
  end

  defp verify_mk_init_state(env, %{len: len, pass: 0, checksum: 0, elems: elems}) do
    {:sState, em_len, em_pass, em_chk, em_list} =
      apply(env.elixir_mod, :mkInitState, [mk_elixir_list(elems)])

    {:ok, em_elems} = read_elixir_list(em_list)

    if em_len == len and em_pass == 0 and em_chk == 0 and em_elems == elems do
      :ok
    else
      {:error, {:init_state_mismatch, {len, 0, 0, elems}, {em_len, em_pass, em_chk, em_elems}}}
    end
  end

  defp resolve_target_passes(init, opts) do
    case Keyword.fetch(opts, :passes) do
      :error ->
        {:ok, init.len}

      {:ok, n} when is_integer(n) and n >= 0 and n <= @max_pass ->
        if init.pass + n <= @max_pass do
          {:ok, n}
        else
          {:error, {:pass_out_of_range, init.pass + n}}
        end

      {:ok, bad} ->
        {:error, {:invalid_passes, bad}}
    end
  end

  defp walk_ring(_cur_ring, _full_ring, env, state, gpu_mode, tamper, acc)
       when acc.completed_passes == acc.target_passes do
    gpu_active_in_plan? =
      case {gpu_mode, env.gpu, acc.gpu_skipped_reported?} do
        {false, _, _} -> false
        {_, {:unavailable, _}, _} -> false
        {_, {:ok, _}, true} -> false
        {_, {:ok, _}, false} -> true
      end

    expected_rt = expected_roundtrips(acc.target_passes, gpu_mode, gpu_active_in_plan?)

    with :ok <- ensure_gpu_ran_when_required(gpu_mode, acc),
         {:ok, final_state, rt_extra} <-
           verify_return_to_beam(state, acc.last_wire_hex, acc.last_active_target, tamper),
         actual_rt = acc.roundtrips_checked + rt_extra,
         :ok <-
           if(actual_rt == expected_rt,
             do: :ok,
             else: {:error, {:roundtrip_count_mismatch, expected_rt, actual_rt}}
           ),
         final_state = maybe_tamper_beam_final(final_state, tamper),
         :ok <- verify_final_properties(env, acc.initial_state, final_state, acc.target_passes) do
      {:ok,
       %{
         book: env.book,
         initial_state: acc.initial_state,
         final_state: final_state,
         target_passes: acc.target_passes,
         hops: Enum.reverse(acc.hops),
         lines: Enum.reverse(acc.lines),
         passes_checked: acc.passes_checked,
         roundtrips_checked: actual_rt,
         expected_roundtrips: expected_rt,
         sorted?: ordered?(final_state.elems),
         same_length?:
           final_state.len == acc.initial_state.len and
             length(final_state.elems) == length(acc.initial_state.elems),
         permutation?: permutation?(acc.initial_state.elems, final_state.elems),
         gpu_ran?: acc.gpu_ran?,
         gpu_skipped_reason: acc.gpu_skipped_reason,
         gpu_adapter: acc.gpu_adapter
       }}
    end
  end

  defp walk_ring([], full_ring, env, state, gpu_mode, tamper, acc) do
    walk_ring(full_ring, full_ring, env, state, gpu_mode, tamper, acc)
  end

  defp walk_ring([{:gpu, label} | rest], full_ring, env, state, false, tamper, acc) do
    acc2 =
      if acc.gpu_skipped_reported? do
        acc
      else
        record_gpu_skip(
          acc,
          label,
          state,
          "disabled by --no-gpu",
          "[#{label}]    skipped (--no-gpu; continuing passes across BEAM -> C -> Rust)"
        )
      end

    walk_ring(rest, full_ring, env, state, false, tamper, acc2)
  end

  defp walk_ring([{:gpu, label} | rest], full_ring, env, state, gpu_mode, tamper, acc) do
    if acc.gpu_skipped_reported? do
      walk_ring(rest, full_ring, env, state, gpu_mode, tamper, acc)
    else
      case env.gpu do
        {:unavailable, reason} when gpu_mode == true ->
          {:error, {:gpu_unavailable, reason}}

        {:unavailable, reason} ->
          acc2 =
            record_gpu_skip(
              acc,
              label,
              state,
              reason,
              "[#{label}]    skipped: #{reason} (continuing passes across BEAM -> C -> Rust)"
            )

          walk_ring(rest, full_ring, env, state, gpu_mode, tamper, acc2)

        {:ok, gpu_bin} ->
          hop_no = acc.completed_passes + 1

          case run_external_hop(env, :gpu, label, gpu_bin, state, hop_no, tamper) do
            {:skipped_no_adapter, _msg} when gpu_mode == true ->
              {:error, {:gpu_unavailable, "no adapter found"}}

            {:skipped_no_adapter, msg} ->
              acc2 =
                record_gpu_skip(
                  acc,
                  label,
                  state,
                  msg,
                  "[#{label}]    #{msg} (continuing passes across BEAM -> C -> Rust)"
                )

              walk_ring(rest, full_ring, env, state, gpu_mode, tamper, acc2)

            {:ok, hop_result} ->
              lines_to_add =
                if acc.gpu_ran? do
                  hop_result.step_lines
                else
                  hop_result.lines
                end

              acc2 = %{
                acc
                | completed_passes: acc.completed_passes + 1,
                  hops: [hop_result | acc.hops],
                  lines: Enum.reverse(lines_to_add) ++ acc.lines,
                  passes_checked: acc.passes_checked + 1,
                  roundtrips_checked: acc.roundtrips_checked + 1,
                  gpu_ran?: true,
                  gpu_adapter: acc.gpu_adapter || hop_result.adapter,
                  last_wire_hex: hop_result.wire_out,
                  last_active_target: :gpu
              }

              walk_ring(rest, full_ring, env, hop_result.out_state, gpu_mode, tamper, acc2)

            {:error, reason} ->
              {:error, reason}
          end
      end
    end
  end

  defp walk_ring([{:beam, label} | rest], full_ring, env, state, gpu_mode, tamper, acc) do
    hop_no = acc.completed_passes + 1

    case run_beam_hop(env, :beam, label, state, hop_no, tamper) do
      {:ok, hop_result} ->
        acc2 = %{
          acc
          | completed_passes: acc.completed_passes + 1,
            hops: [hop_result | acc.hops],
            lines: Enum.reverse(hop_result.lines) ++ acc.lines,
            passes_checked: acc.passes_checked + 1,
            roundtrips_checked: acc.roundtrips_checked + 1,
            last_wire_hex: hop_result.wire_out,
            last_active_target: :beam
        }

        walk_ring(rest, full_ring, env, hop_result.out_state, gpu_mode, tamper, acc2)

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp walk_ring([{target, label} | rest], full_ring, env, state, gpu_mode, tamper, acc)
       when target in [:c, :rust] do
    bin = if target == :c, do: env.c_bin, else: env.rust_bin
    hop_no = acc.completed_passes + 1

    case run_external_hop(env, target, label, bin, state, hop_no, tamper) do
      {:ok, hop_result} ->
        acc2 = %{
          acc
          | completed_passes: acc.completed_passes + 1,
            hops: [hop_result | acc.hops],
            lines: Enum.reverse(hop_result.lines) ++ acc.lines,
            passes_checked: acc.passes_checked + 1,
            roundtrips_checked: acc.roundtrips_checked + 1,
            last_wire_hex: hop_result.wire_out,
            last_active_target: target
        }

        walk_ring(rest, full_ring, env, hop_result.out_state, gpu_mode, tamper, acc2)

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp record_gpu_skip(acc, label, state, reason, line) do
    hop = %{
      target: :gpu,
      label: label,
      status: :skipped,
      reason: reason,
      in_state: state,
      out_state: state,
      lines: [line]
    }

    %{
      acc
      | hops: [hop | acc.hops],
        lines: [line | acc.lines],
        gpu_skipped_reported?: true,
        gpu_skipped_reason: reason
    }
  end

  defp ensure_gpu_ran_when_required(true, %{gpu_ran?: false}),
    do: {:error, :gpu_did_not_run}

  defp ensure_gpu_ran_when_required(_gpu_mode, _acc), do: :ok

  defp verify_return_to_beam(state, last_wire_hex, last_target, tamper) do
    wire_back = maybe_tamper_wire(last_wire_hex, :beam_return, 1, tamper)

    with {:ok, returned} <- decode_hex(wire_back),
         :ok <- assert_receiver_matches_sender(:beam_return, state, returned),
         {:ok, reencoded} <- verify_roundtrip(returned),
         :ok <-
           if(reencoded == wire_back,
             do: :ok,
             else: {:error, {:beam_return_roundtrip_mismatch, wire_back, reencoded}}
           ) do
      extra_rt = if last_target == :beam, do: 0, else: 1
      {:ok, returned, extra_rt}
    end
  end

  defp verify_final_properties(env, init, final, target_passes) do
    with :ok <-
           if(final.len == init.len and length(final.elems) == length(init.elems),
             do: :ok,
             else: {:error, {:final_length_mismatch, init.len, final.len, length(final.elems)}}
           ),
         :ok <-
           if(permutation?(init.elems, final.elems),
             do: :ok,
             else: {:error, {:final_not_permutation, init.elems, final.elems}}
           ),
         :ok <- verify_emitted_counts(env.elixir_mod, init.elems, final.elems) do
      if target_passes >= init.len do
        with :ok <-
               if(ordered?(final.elems),
                 do: :ok,
                 else: {:error, {:final_not_ordered, final.elems}}
               ),
             {:ok, ref_sorted} <- reference_sort_u32(env.ir_funs, init.elems),
             em_sorted <- emitted_sort_u32(env.elixir_mod, init.elems),
             :ok <-
               if(ref_sorted == em_sorted,
                 do: :ok,
                 else: {:error, {:sort_reference_mismatch, ref_sorted, em_sorted}}
               ),
             :ok <-
               if(final.elems == ref_sorted,
                 do: :ok,
                 else: {:error, {:final_sorted_mismatch, ref_sorted, final.elems}}
               ) do
          :ok
        end
      else
        :ok
      end
    end
  end

  defp verify_emitted_counts(elixir_mod, init_elems, final_elems) do
    init_list = mk_elixir_list(init_elems)
    final_list = mk_elixir_list(final_elems)

    init_elems
    |> Enum.concat(final_elems)
    |> Enum.uniq()
    |> Enum.reduce_while(:ok, fn v, :ok ->
      c_init = apply(elixir_mod, :countU32, [v, init_list])
      c_final = apply(elixir_mod, :countU32, [v, final_list])

      if c_init == c_final do
        {:cont, :ok}
      else
        {:halt, {:error, {:emitted_count_mismatch, v, c_init, c_final}}}
      end
    end)
  end

  # ---------------------------------------------------------------------------
  # Individual hop runners (1 pass per hop) with round-trip + reference checks
  # ---------------------------------------------------------------------------

  defp run_beam_hop(env, target, label, in_state, hop_no, tamper) do
    with {:ok, in_hex} <- verify_roundtrip(in_state),
         wire_in = maybe_tamper_wire(in_hex, target, hop_no, tamper),
         {:ok, recv_state} <- decode_hex(wire_in),
         :ok <- assert_receiver_matches_sender(target, in_state, recv_state),
         {:ok, out_state} <- pass_elixir_once(env, recv_state, target, hop_no, tamper),
         {:ok, out_hex} <- encode_hex(out_state),
         {:ok, decoded_out} <- decode_hex(out_hex),
         :ok <-
           if(decoded_out == out_state,
             do: :ok,
             else: {:error, {:post_hop_roundtrip_mismatch, target, out_state, decoded_out}}
           ),
         :ok <- verify_pass_against_reference(env.ir_funs, target, hop_no, in_state, out_state) do
      line = format_hop_line(env.elixir_mod, label, "BEAM", in_state.pass, out_state)

      {:ok,
       %{
         hop: hop_no,
         target: target,
         label: label,
         status: :ok,
         in_state: in_state,
         out_state: out_state,
         wire_in: in_hex,
         wire_out: out_hex,
         lines: [line],
         step_lines: [line],
         adapter: nil
       }}
    end
  end

  defp pass_elixir_once(env, state, target, hop_no, tamper) do
    m = state.len + 3
    ys = mk_elixir_vec(selector_words(m))

    with {:ok, lanes} <- state_to_u32_lanes(state),
         xs = mk_elixir_vec(lanes),
         out_v = apply(env.elixir_mod, :passVec, [state.len, state.pass, xs, ys]),
         {:ok, out_lanes} <- read_elixir_vec(out_v),
         {:ok, next_st} <- u32_lanes_to_state(out_lanes, state.len) do
      {:ok, maybe_tamper_state(next_st, target, hop_no, tamper)}
    end
  end

  defp run_external_hop(env, target, label, bin, in_state, hop_no, tamper) do
    with {:ok, in_hex} <- verify_roundtrip(in_state) do
      wire_in = maybe_tamper_wire(in_hex, target, hop_no, tamper)
      {out, status} = System.cmd(bin, [wire_in], stderr_to_stdout: true)

      cond do
        target == :gpu and status == 2 and String.contains?(out, "skipped: no adapter") ->
          {:skipped_no_adapter, "skipped: no adapter found"}

        status != 0 ->
          {:error, {:hop_failed, target, status, String.trim(out)}}

        true ->
          parse_and_verify_external(env, target, label, in_state, in_hex, hop_no, out, tamper)
      end
    end
  end

  defp parse_and_verify_external(env, target, label, in_state, in_hex, hop_no, out, tamper) do
    lines = String.split(out, "\n", trim: true)

    with {:ok, raw_decoded_in_hex} <- extract_single(lines, "DECODED_IN "),
         decoded_in_hex = maybe_tamper_echo_hex(raw_decoded_in_hex, target, hop_no, tamper),
         {:ok, decoded_in_state} <- decode_hex(decoded_in_hex),
         decoded_in_state = maybe_tamper_decoded_in(decoded_in_state, target, hop_no, tamper),
         :ok <- assert_receiver_matches_sender(target, in_state, decoded_in_state),
         :ok <-
           if(decoded_in_hex == in_hex,
             do: :ok,
             else: {:error, {:receiver_wire_echo_mismatch, target, in_hex, decoded_in_hex}}
           ),
         {:ok, pass_rec} <- extract_pass_line(lines, target, hop_no, tamper),
         {:ok, out_hex} <- extract_single(lines, "ENCODED_OUT "),
         {:ok, out_state} <- decode_hex(out_hex),
         out_state = maybe_tamper_final(out_state, target, hop_no, tamper),
         {:ok, _} <- verify_roundtrip(out_state),
         :ok <-
           if(pass_rec.state == out_state,
             do: :ok,
             else: {:error, {:final_pass_mismatch, target, pass_rec.state, out_state}}
           ),
         :ok <-
           verify_pass_against_reference(env.ir_funs, target, hop_no, in_state, pass_rec.state),
         :ok <-
           verify_external_display_text(
             env.elixir_mod,
             target,
             label,
             hop_no,
             in_state.pass,
             pass_rec
           ) do
      adapter = extract_adapter(lines)

      {full_lines, step_lines} =
        format_external_lines(env.elixir_mod, target, label, adapter, in_state.pass, pass_rec)

      {:ok,
       %{
         hop: hop_no,
         target: target,
         label: label,
         status: :ok,
         in_state: in_state,
         out_state: out_state,
         wire_in: in_hex,
         wire_out: out_hex,
         lines: full_lines,
         step_lines: step_lines,
         adapter: adapter
       }}
    end
  end

  defp assert_receiver_matches_sender(_target, expected, got) when expected == got, do: :ok

  defp assert_receiver_matches_sender(target, expected, got) do
    {:error, {:receiver_decode_mismatch, target, expected, got}}
  end

  defp verify_pass_against_reference(ir_funs, target, hop_no, prev_state, got_state) do
    with {:ok, ref_vec} <- reference_pass_vec(ir_funs, prev_state),
         {:ok, ref_state} <- reference_pass_state(ir_funs, prev_state),
         :ok <-
           if(ref_vec == ref_state,
             do: :ok,
             else: {:error, {:reference_internal_mismatch, prev_state, ref_vec, ref_state}}
           ) do
      if got_state == ref_vec do
        :ok
      else
        {:error, {:hop_result_mismatch, target, hop_no, ref_vec, got_state}}
      end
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
              "cross_backend_sort.c",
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

          # Build into a crate-local bin destination or copy out of shared target dir so
          # cross_backend_hello's gpu_hop and cross_backend_sort's gpu_hop never overwrite
          # each other when sharing MURO_GPU_TARGET_DIR.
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
            built = Path.join([target_dir, "release", "gpu_hop"])
            local_bin = Path.join(work_dir, "gpu_hop")
            File.cp!(built, local_bin)
            File.chmod!(local_bin, 0o755)
            {:ok, {:ok, local_bin}}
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
      "Cross-backend odd-even sorting tour (U32 orderedness under AllPairsLeiSound; crossings tested, not certified)",
      "Book: #{Path.relative_to_cwd(report.book)}",
      "Initial state: len=#{init.len} pass=#{init.pass} checksum=#{init.checksum} elems=#{format_elems(init.elems)}",
      ""
    ]

    body =
      if report.lines == [] do
        ["[BEAM (Elixir)] 0 passes needed (len=#{init.len}); state verified on BEAM"]
      else
        report.lines
      end

    footer = [
      "",
      "Final state returned to BEAM: len=#{fin.len} pass=#{fin.pass} checksum=#{fin.checksum} elems=#{format_elems(fin.elems)}",
      "Sorted check: #{report.sorted?} | Same-length check: #{report.same_length?} | Permutation check: #{report.permutation?}",
      "Reference checks (Muro.IR.Eval passVec + passState + sortU32): #{report.passes_checked}/#{report.target_passes} passes matched",
      "Wire round-trip checks (MCS1 encode/decode): #{report.roundtrips_checked}/#{report.expected_roundtrips} crossings matched",
      "Note: the book checks with 0 axioms and 0 holes. Unconditionally proved: length, permutation, and multiplicity for all List U32 (and List Bool per-pass progress, not a SortSpecU32 conjunct). U32 orderedness assumes AllPairsLeiSound (discharged for Val8 = {0,1,3,7,19,42,99,255}, including demo-sort-spec; not for open U32). passVec agreement is bounded (1 pass for n=0..5, unconditional full runs to sortU32 for n=2..4, and the 8 closed demo hops). Emitted backends and MCS1 crossings are tested, not certified (#679 after #673)."
    ]

    Enum.join(header ++ body ++ footer, "\n") <> "\n"
  end

  defp format_elems(elems) do
    "[" <> Enum.map_join(elems, ", ", &Integer.to_string/1) <> "]"
  end

  defp emitted_phase_name_for_pass(elixir_mod, in_pass) do
    apply(elixir_mod, :phaseName, [apply(elixir_mod, :phaseOfPass, [in_pass])])
  end

  defp expected_hop_text(elixir_mod, target_name, in_pass, %{
         len: len,
         pass: out_pass,
         checksum: chk,
         elems: elems
       }) do
    banner = apply(elixir_mod, :bannerWord, [])
    pname = emitted_phase_name_for_pass(elixir_mod, in_pass)

    "#{banner} pass #{out_pass} on #{target_name} (phase=#{pname}, len=#{len}, checksum=#{chk}): #{format_elems(elems)}"
  end

  defp format_hop_line(elixir_mod, bracket_label, target_name, in_pass, out_state) do
    pad = String.pad_trailing("[#{bracket_label}]", 16)
    "#{pad}#{expected_hop_text(elixir_mod, target_name, in_pass, out_state)}"
  end

  defp verify_external_display_text(_elixir_mod, :gpu, _label, hop_no, _in_pass, %{text: got}) do
    if got == "" do
      :ok
    else
      {:error, {:hop_display_text_mismatch, :gpu, hop_no, "", got}}
    end
  end

  defp verify_external_display_text(elixir_mod, target, label, hop_no, in_pass, %{
         state: st,
         text: got
       })
       when target in [:c, :rust] do
    expected = expected_hop_text(elixir_mod, label, in_pass, st)

    if got == expected do
      :ok
    else
      {:error, {:hop_display_text_mismatch, target, hop_no, expected, got}}
    end
  end

  defp format_external_lines(elixir_mod, :gpu, label, adapter, in_pass, %{state: st}) do
    pad = String.pad_trailing("[#{label}]", 16)

    adapter_lines =
      case adapter do
        %{name: n, device_type: dt, backend: bk} ->
          ["#{pad}adapter: #{n} (#{bk} / #{dt})"]

        _ ->
          []
      end

    step_lines = [format_hop_line(elixir_mod, label, "GPU (WGSL)", in_pass, st)]
    {adapter_lines ++ step_lines, step_lines}
  end

  defp format_external_lines(_elixir_mod, _target, label, _adapter, _in_pass, %{text: text}) do
    pad = String.pad_trailing("[#{label}]", 16)
    line = "#{pad}#{text}"
    {[line], [line]}
  end

  defp extract_single(lines, prefix) do
    case Enum.filter(lines, &String.starts_with?(&1, prefix)) do
      [line] -> {:ok, String.trim(String.replace_prefix(line, prefix, ""))}
      [] -> {:error, {:missing_output_line, prefix}}
      many -> {:error, {:duplicate_output_line, prefix, length(many)}}
    end
  end

  defp extract_pass_line(lines, target, hop_no, tamper) do
    case Enum.filter(lines, &String.starts_with?(&1, "PASS ")) do
      [line] ->
        case String.split(line, " ", parts: 3) do
          ["PASS", hex | rest] ->
            with {:ok, st} <- decode_hex(hex) do
              st2 = maybe_tamper_state(st, target, hop_no, tamper)

              text =
                case rest do
                  [t] -> t
                  [] -> ""
                end
                |> maybe_tamper_text(target, hop_no, tamper)

              {:ok, %{state: st2, hex: hex, text: text}}
            end

          _ ->
            {:error, {:bad_pass_line, target, line}}
        end

      [] ->
        {:error, {:missing_output_line, "PASS "}}

      many ->
        {:error, {:duplicate_output_line, "PASS ", length(many)}}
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

  defp match_tamper_hop?(tamper, target, hop_no) when is_map(tamper) do
    Map.get(tamper, :target) == target and
      case Map.get(tamper, :hop) do
        nil -> true
        ^hop_no -> true
        _ -> false
      end
  end

  defp maybe_tamper_wire(hex, target, hop_no, %{kind: {:corrupt_wire, bad_hex}} = tamper) do
    if match_tamper_hop?(tamper, target, hop_no), do: bad_hex, else: hex
  end

  defp maybe_tamper_wire(hex, _target, _hop_no, _tamper), do: hex

  defp maybe_tamper_echo_hex(hex, target, hop_no, %{kind: {:corrupt_echo_hex, bad_hex}} = tamper) do
    if match_tamper_hop?(tamper, target, hop_no), do: bad_hex, else: hex
  end

  defp maybe_tamper_echo_hex(hex, _target, _hop_no, _tamper), do: hex

  defp maybe_tamper_decoded_in(st, target, hop_no, %{kind: :corrupt_decoded_in} = tamper) do
    if match_tamper_hop?(tamper, target, hop_no), do: %{st | pass: st.pass + 1}, else: st
  end

  defp maybe_tamper_decoded_in(st, _target, _hop_no, _tamper), do: st

  defp maybe_tamper_state(st, target, hop_no, %{kind: kind} = tamper) do
    if match_tamper_hop?(tamper, target, hop_no) do
      apply_state_tamper(st, kind)
    else
      st
    end
  end

  defp maybe_tamper_state(st, _target, _hop_no, _tamper), do: st

  defp maybe_tamper_final(st, target, hop_no, %{kind: :corrupt_final} = tamper) do
    if match_tamper_hop?(tamper, target, hop_no), do: %{st | pass: st.pass + 1}, else: st
  end

  defp maybe_tamper_final(st, target, hop_no, %{kind: kind} = tamper)
       when kind in [
              :corrupt_result_checksum,
              :corrupt_result_pass,
              :corrupt_result_len,
              :corrupt_result_elems
            ] do
    if match_tamper_hop?(tamper, target, hop_no), do: apply_state_tamper(st, kind), else: st
  end

  defp maybe_tamper_final(st, _target, _hop_no, _tamper), do: st

  defp apply_state_tamper(st, :corrupt_result_checksum),
    do: %{st | checksum: Bitwise.band(st.checksum + 1, @max_u32)}

  defp apply_state_tamper(st, :corrupt_result_pass),
    do: %{st | pass: st.pass + 1}

  defp apply_state_tamper(st, :corrupt_result_len),
    do: %{st | len: st.len + 1, elems: st.elems ++ [0]}

  defp apply_state_tamper(st, :corrupt_result_elems) do
    case st.elems do
      [x | rest] -> %{st | elems: [Bitwise.band(x + 1, @max_u32) | rest]}
      [] -> %{st | elems: [1]}
    end
  end

  defp apply_state_tamper(st, _other), do: st

  defp maybe_tamper_text(
         text,
         target,
         hop_no,
         %{kind: {:corrupt_display_text, bad_text}} = tamper
       ) do
    if match_tamper_hop?(tamper, target, hop_no), do: bad_text, else: text
  end

  defp maybe_tamper_text(text, target, hop_no, %{kind: :corrupt_display_text} = tamper) do
    if match_tamper_hop?(tamper, target, hop_no) do
      String.replace(text, "phase=", "phase=tampered_")
    else
      text
    end
  end

  defp maybe_tamper_text(text, _target, _hop_no, _tamper), do: text

  defp maybe_tamper_beam_final(st, %{target: :beam_final, kind: :unsorted}) do
    %{st | elems: Enum.reverse(st.elems)}
  end

  defp maybe_tamper_beam_final(st, %{target: :beam_final, kind: :non_permutation}) do
    case st.elems do
      [x | rest] -> %{st | elems: [Bitwise.band(x + 1, @max_u32) | rest]}
      [] -> %{st | len: 1, elems: [99]}
    end
  end

  defp maybe_tamper_beam_final(st, _tamper), do: st

  # ---------------------------------------------------------------------------
  # Low-level Vec / List / order / permutation helpers
  # ---------------------------------------------------------------------------

  @doc "True when `xs` is sorted in non-decreasing order."
  def ordered?([]), do: true
  def ordered?([_]), do: true
  def ordered?([a, b | rest]), do: a <= b and ordered?([b | rest])

  @doc "True when `ys` has the same elements with the same multiplicities as `xs`."
  def permutation?(xs, ys) when is_list(xs) and is_list(ys) do
    length(xs) == length(ys) and Enum.frequencies(xs) == Enum.frequencies(ys)
  end

  defp u32?(x), do: is_integer(x) and x >= 0 and x <= @max_u32

  defp selector_words(0), do: []
  defp selector_words(m) when is_integer(m) and m > 0, do: Enum.to_list(0..(m - 1))

  defp emitted_demo_input(elixir_mod) do
    {:ok, elems} = read_elixir_list(apply(elixir_mod, :demoInput, []))
    elems
  end

  defp emitted_sort_u32(elixir_mod, elems) do
    {:ok, sorted} = read_elixir_list(apply(elixir_mod, :sortU32, [mk_elixir_list(elems)]))
    sorted
  end

  defp mk_ir_vec(words) do
    words
    |> Enum.reverse()
    |> Enum.with_index()
    |> Enum.reduce({:con, "Vec", "vnil", []}, fn {w, k}, acc ->
      {:con, "Vec", "vcons", [{:nat, k}, {:word, :u32, w}, acc]}
    end)
  end

  defp read_ir_vec(v), do: read_ir_vec(v, [])

  defp read_ir_vec({:con, "Vec", "vnil", []}, acc), do: {:ok, Enum.reverse(acc)}

  defp read_ir_vec({:con, "Vec", "vcons", [_, {:word, :u32, w}, rest]}, acc),
    do: read_ir_vec(rest, [w | acc])

  defp read_ir_vec(other, _acc), do: {:error, {:bad_ir_vec, other}}

  defp mk_ir_list(words) do
    Enum.reduce(Enum.reverse(words), {:con, "List", "nil", []}, fn w, acc ->
      {:con, "List", "cons", [{:word, :u32, w}, acc]}
    end)
  end

  defp read_ir_list(v), do: read_ir_list(v, [])
  defp read_ir_list({:con, "List", "nil", []}, acc), do: {:ok, Enum.reverse(acc)}

  defp read_ir_list({:con, "List", "cons", [{:word, :u32, w}, rest]}, acc),
    do: read_ir_list(rest, [w | acc])

  defp read_ir_list(other, _acc), do: {:error, {:bad_ir_list, other}}

  defp mk_elixir_vec(words) do
    words
    |> Enum.reverse()
    |> Enum.with_index()
    |> Enum.reduce(:vnil, fn {w, k}, acc -> {:vcons, k, w, acc} end)
  end

  defp read_elixir_vec(v), do: read_elixir_vec(v, [])
  defp read_elixir_vec(:vnil, acc), do: {:ok, Enum.reverse(acc)}
  defp read_elixir_vec({:vcons, _k, w, rest}, acc), do: read_elixir_vec(rest, [w | acc])
  defp read_elixir_vec(other, _acc), do: {:error, {:bad_elixir_vec, other}}

  defp mk_elixir_list(words) do
    Enum.reduce(Enum.reverse(words), nil, fn w, acc -> {:cons, w, acc} end)
  end

  defp read_elixir_list(v), do: read_elixir_list(v, [])
  defp read_elixir_list(nil, acc), do: {:ok, Enum.reverse(acc)}
  defp read_elixir_list({:cons, w, rest}, acc), do: read_elixir_list(rest, [w | acc])
  defp read_elixir_list(other, _acc), do: {:error, {:bad_elixir_list, other}}
end
