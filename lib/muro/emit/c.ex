defmodule Muro.Emit.C do
  @moduledoc """
  Emit a closed run book to C. Specs and evidence are omitted.
  Run bodies are the image from `Muro.IR`.

  `Nat` is `muro__nat`, a `uint64_t`. `zero` is 0 and `suc` adds one,
  trapping when the value is already 2^64−1. The trap is `muro__NAT_TRAP`,
  `abort` unless the build defines it (the NIF build does). A numeral that
  does not fit is refused. `match` on `Nat` tests zero and otherwise
  binds the predecessor. A data type whose constructors all have no
  live fields is an enum of those tags, passed by value, and `match` is
  a `switch` on the tag. User data with a fieldful constructor is a tag
  plus fields, and `match` is a `switch` on the tag. A field written
  as `Nat`, or as a spec alias of `Nat`, is `muro__nat`. A polymorphic
  field is a `muro__slot`, so a `Nat` stored in it is the integer and
  a pointer is packed. A `Buf` is two words and does not fit in that
  slot. Storing one into a polymorphic slot, or loading one out of a
  match on that slot, is `c:unboxed: buffer in a polymorphic slot`.
  An unboxed struct that contains a buffer is that same refusal: the
  struct does not fit in the slot either. Storing an unboxed struct
  with no buffer is `c:unboxed: unboxed value in a polymorphic slot`.
  A match that reads that struct back out of the slot is refused while
  elaborating (`c:unsupported: run <name>`) and does not emit C. A
  monomorphic `Buf` field stays the struct, passed by value. Erased arguments
  are dropped. `run internal` is `static`. Which of the three a data
  type is, enum, by-value struct, or boxed, is `Muro.IR.Rep`, and so
  are the `c:unboxed` rules.

  A `run` stream is a struct: the seed (`muro__slot`, an unsigned 64-bit
  word), an environment for values the step closes over, and a function
  pointer for the step. `uncons` calls that function and builds a new
  struct for the tail. `Always`, `~`,
  and a raw `ν` in a run are refused (`c:stream`). `U8`, `U32`, `U64`,
  and `I64` are passed by value. Signed wrapping goes through `uint64_t`.
  A shift past the width and a division by zero are not evaluated.
  Scalar `F32` runs are passed by value as `float` using standalone
  `muro__f32_*` helpers matching `Muro.F32` bit for bit (rejecting
  `__FAST_MATH__` and `__FINITE_MATH_ONLY__` with `#error`, disabling FP
  contraction, and requiring no `<math.h>` or `-lm`). `Tensor`, `addt`,
  and `packI` are refused (`c:machine: run <name>`).
  A string is `muro__str`: a pointer and an octet length, passed by value.
  Scalar 0 is an octet in that buffer. A lambda applied on the spot is a
  local. An unapplied lambda, and a call of a local function, are
  `c:lambda: run <name>`. An unboxed product in a pair, a stream seed, or an
  `Opt` is `c:unboxed: run <name>: <reason>`. A pair field, a stream seed, and an environment
  capture are a `muro__slot`. A `Nat` or a word is the integer bits. A
  pointer, a string, or an all-nullary tag is packed through
  `uintptr_t`, so the same word holds a `Nat` on a 32-bit host. An
  `Opt` of all-nullary data stores the tag in `val` by value. An `Opt`
  of ordinary boxed data stores a pointer in `val`. An `Opt` of `Nat`
  stores the integer.

  A byte fold is a `while` over the slice (`Muro.IR.Loop`): the fold
  step's body is inline, its captures are locals bound once, and the
  accumulator is a local. When the step returns the accumulator
  unchanged for the rest of the input (`Muro.IR.Share.stop/2`) the loop
  breaks. When the step's value is a run that updates a by-value
  struct accumulator, the loop calls that run's in-place twin
  `muro__io_N` on the accumulator's address instead of copying the
  struct into the call and back. A run that twin calls in tail
  position, which takes the same struct and returns it on every path,
  is called the same way. When every octet outside a set of one,
  two, or three constant bytes returns that accumulator unchanged, the
  loop advances to the next such byte with `muro__find2` or
  `muro__find3` and runs the body only there. A fold of `U64` whose
  step is the border automaton of a fixed octet string, state in the
  low three bits and the index above them, scans for that string
  instead. The index is a pass-through: the step adds one and packs
  it back, and no condition reads it. A scalar run with no loop that such a byte loop reaches,
  and whose body is no wider than that name step, is `always_inline`
  when the run is `static`. An exported run keeps an ordinary
  definition, and calls in this file use a `static` copy.
  A step the emitter cannot read that way keeps the byte-by-byte loop.
  A fold of a short literal slice whose step is a pure function of one
  octet is a 256-entry table, one load per octet of the literal.
  `sliceUntil` and `sliceAfter` of a short literal, or of a slice whose
  length is a small constant, are a short scan. A longer slice finds
  the octet with `memchr`.
  A match on an enum of two constructors is an `if` on the first tag
  and an `else if` on the second. Any other tag calls `abort`.

  Allocations call `muro__ALLOC`, which is `malloc` unless the caller
  defines it. A constructor of an all-nullary data type is the
  enumerator and does not. A fieldless constructor of a type that also
  has fields is a static object and does not. An `unboxed data`
  constructor with fields returns the struct by value and does not. An
  all-nullary `unboxed data` type is the same enum as ordinary
  all-nullary data.

  A session in the book is a stepper beside the runs. The host passes
  the state and an event. The function returns the next state and the
  action, or refuses an event the protocol does not allow. The host
  keeps the transport. A protocol the machine cannot represent, a repr
  payload, and an unboxed session payload are refused (`c:session`).

  Identifiers come from `Muro.Emit.Name`. A source name is spelled there.
  A helper, a step, a constructor argument, and a temporary are generated
  there. The two spellings share no identifier. A binder is claimed there
  against every name visible in its scope, including type names.
  """

  alias Muro.{Ast, Emit, IR}
  alias Muro.IR.Rep
  alias Muro.Emit.Name

  # Keywords through C23, including the underscore spellings. `bool`,
  # `true`, and `false` are also the `<stdbool.h>` macros.
  @c_keywords ~w(
    alignas alignof auto bool break case char const constexpr continue
    default do double else enum extern false float for goto if inline int
    long nullptr register restrict return short signed sizeof static
    static_assert struct switch thread_local true typedef typeof
    typeof_unqual union unsigned void volatile while
    _Alignas _Alignof _Atomic _BitInt _Bool _Complex _Decimal128 _Decimal32
    _Decimal64 _Generic _Imaginary _Noreturn _Static_assert _Thread_local
  ) |> MapSet.new()

  # Typedefs from `<stdint.h>`, which the header includes, and functions
  # from stdio, stdlib, string, and unistd. `delete` is a C++ keyword.
  # `error` is the GNU `error` function. `spell/3` matches the encoding,
  # which has no underscore, so a source `uint8_t` is `uint8zut` and does
  # not spell the typedef. A name outside this set is unchanged.
  @host_names ~w(
    int8_t int16_t int32_t int64_t uint8_t uint16_t uint32_t uint64_t
    int_least8_t int_least16_t int_least32_t int_least64_t
    uint_least8_t uint_least16_t uint_least32_t uint_least64_t
    int_fast8_t int_fast16_t int_fast32_t int_fast64_t
    uint_fast8_t uint_fast16_t uint_fast32_t uint_fast64_t
    intptr_t uintptr_t intmax_t uintmax_t size_t ptrdiff_t wchar_t
    NULL EOF assert offsetof stdin stdout stderr
    remove rename tmpfile tmpnam fclose fflush fopen freopen setbuf setvbuf
    fprintf fscanf printf scanf snprintf sprintf sscanf
    vfprintf vfscanf vprintf vscanf vsnprintf vsprintf vsscanf
    fgetc fgets fputc fputs getc getchar gets putc putchar puts ungetc
    fread fwrite fgetpos fseek fsetpos ftell rewind clearerr feof ferror perror
    atof atoi atol atoll strtod strtof strtold strtol strtoll strtoul strtoull
    rand srand calloc malloc realloc free aligned_alloc
    abort atexit at_quick_exit exit quick_exit getenv system bsearch qsort
    abs labs llabs div ldiv lldiv mblen mbtowc wctomb mbstowcs wcstombs
    memcpy memmove strcpy strncpy strcat strncat memcmp strcmp strncmp strcoll
    memchr strchr strrchr strcspn strspn strpbrk strstr strtok memset strerror strlen
    access alarm chdir chown close creat dup dup2
    execl execle execlp execv execve execvp
    fork fsync getcwd getegid geteuid getgid getpid getppid getuid
    isatty link lseek open pause pipe read rmdir
    setgid setuid sleep symlink sync unlink write
    delete error
  ) |> MapSet.new()

  @forbidden MapSet.union(@c_keywords, @host_names)

  @doc false
  def source_id(name) when is_binary(name), do: spell(name)

  # Named constants a host can `_Static_assert`. The struct field stays
  # `uint8_t`. The enumerator is the tag the struct already stores.
  # `prefix` is prepended when the host asked for one, and it already
  # includes the separator. Empty is the unprefixed name.
  @doc false
  def ctor_tag_type(type_name, prefix \\ "") when is_binary(type_name) and is_binary(prefix) do
    prefix <> "muro__tag_#{source_id(type_name)}"
  end

  @doc false
  def ctor_tag(type_name, ctor_name, prefix \\ "")
      when is_binary(type_name) and is_binary(ctor_name) and is_binary(prefix) do
    "#{ctor_tag_type(type_name, prefix)}_#{source_id(ctor_name)}"
  end

  # The data struct spelling. Empty `prefix` is the source spelling, which
  # is the ABI an unprefixed book already emits.
  @doc false
  def data_struct(name, prefix \\ "") when is_binary(name) and is_binary(prefix) do
    prefix <> source_id(name)
  end

  # True when every live constructor of `name` is fieldless, so the C
  # type is the tag enum passed by value.
  @doc false
  def enum_type?(book, name) when is_list(book) and is_binary(name) do
    Rep.enum?(book, name)
  end

  # One number space for every data declaration in the book, in book
  # order, constructors in declaration order. The stem keeps two books
  # from defining the same enum. `prefix` is prepended when the host
  # asked for one, and it already includes the separator.
  @doc false
  def ctor_word_type(stem, prefix \\ "") when is_binary(stem) and is_binary(prefix) do
    prefix <> "muro__word_" <> Name.encode(stem)
  end

  @doc false
  def ctor_word(stem, type_name, ctor_name, prefix \\ "")
      when is_binary(stem) and is_binary(type_name) and is_binary(ctor_name) and
             is_binary(prefix) do
    ctor_word_type(stem, prefix) <> "_#{source_id(type_name)}_#{source_id(ctor_name)}"
  end

  @doc false
  def ctor_words(book, stem, prefix \\ "") when is_list(book) and is_binary(stem) do
    book
    |> data_defs()
    |> Enum.flat_map(fn d ->
      Enum.map(d.ctors, fn c ->
        %{type: d.name, ctor: c.name, word: ctor_word(stem, d.name, c.name, prefix)}
      end)
    end)
  end

  @doc false
  def generated_samples do
    tags = ~w(
      nat unit pair stream atom atom_empty slot
      zero suc tt nat_new mk_pair stream_new slot_ptr slot_void
      ALLOC ALLOC_DEFAULT FREE tt_obj
      field_tag field_suc field_fst field_snd field_step field_seed field_env
      as unused
      envp seedp ep p n s
    )

    Enum.map(tags, &Name.gen/1) ++
      [
        Name.gen("step", 0),
        Name.gen("env", 0),
        Name.gen("ep", 0),
        Name.gen("f", 0),
        Name.gen("s", 0),
        Name.gen("t", 0),
        Name.gen("obj_List_nil")
      ]
  end

  defp spell(name), do: Name.spell(name, @forbidden)
  defp g(tag), do: Name.gen(tag)
  defp g(tag, n) when is_integer(n), do: Name.gen(tag, n)
  defp claim(base, used), do: Name.claim(base, used)

  defp nat_ty, do: g("nat") <> " "
  defp slot_ty, do: g("slot") <> " "
  defp unit_ptr, do: g("unit") <> " *"
  defp pair_ptr, do: g("pair") <> " *"
  defp stream_ptr, do: g("stream") <> " *"
  defp atom_ty, do: g("atom") <> " "

  # Struct spellings, then atoms, then constructor functions. A run is
  # claimed after those, so a shared C namespace suffixes inside one
  # space. Generated names are not in this set: they already contain `__`.
  defp name_map(book, prefix \\ "") do
    {structs, taken} =
      Enum.reduce(data_defs(book), {%{}, MapSet.new()}, fn d, {map, used} ->
        {rn, used} = claim(prefix <> spell(d.name), used)
        {Map.put(map, d.name, rn), used}
      end)

    {atoms, taken} =
      Enum.reduce(Ast.atoms(book), {%{}, taken}, fn name, {map, used} ->
        {rn, used} = claim(spell(name), used)
        {Map.put(map, name, rn), used}
      end)

    {ctors, taken} =
      Enum.reduce(data_defs(book), {%{}, taken}, fn d, {map, used} ->
        Enum.reduce(d.ctors, {map, used}, fn c, {map, used} ->
          {rn, used} = claim(spell(c.name), used)
          {Map.put(map, {d.name, c.name}, rn), used}
        end)
      end)

    %{structs: structs, atoms: atoms, ctors: ctors, taken: taken}
  end

  @doc """
  Render `book` as `{header, source}` for a file stem such as `half_ok`.

  Run bodies are printed from `Muro.IR`. A refusal is that elaboration's.
  `opts` are the ones `prepare/3` takes. `path:` is the file a session
  error names. The `Muro.IR.Share.funs/2` options are `share:`,
  `inline:`, `inline_max:`, `grow_max:`, `cost:`, `spec:`, `dup_max:`,
  and `inline_small:`.
  """
  def render(book, stem, opts \\ []) when is_list(book) and is_binary(stem) and is_list(opts) do
    case prepare(book, stem, opts) do
      {:ok, header, source, _sigs} -> {:ok, {header, source}}
      {:error, _} = err -> err
    end
  end

  @doc """
  Names, signatures, layouts, and clause heads of the C file `render/2`
  writes. The signatures are the ones `compile_fun/6` builds for each
  run. No source is written.
  """
  def outline(book, stem) when is_list(book) and is_binary(stem) do
    gfold2_plans = Muro.Emit.Gfold2.plans(book)
    outline_kept(book, stem, gfold2_plans)
  end

  defp outline_kept(book, _stem, gfold2_plans) do
    book = Muro.Emit.Gfold2.filter_book(book, gfold2_plans)

    case IR.elaborate(book,
           refuse_f32: false,
           gfold2: gfold2_plans
         ) do
      {:ok, funs} ->
        book = Muro.Emit.QuotientRaw.prune(book, funs: funs)
        nm = name_map(book)

        with :ok <- Emit.refuse_may_fail(book),
             :ok <- Rep.check(funs, book),
             {:ok, sigs, _texts, _extras} <- compile_funs(funs, book, nm),
             {:ok, groups, _} <- Emit.partition_funs(funs, Emit.run_defs(book)) do
          {:ok, c_outline(book, sigs, groups)}
        end

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp c_outline(book, sigs, groups) do
    user = Enum.map(groups, fn {fun, _} -> fun end)

    signatures =
      Enum.zip(sigs, user)
      |> Enum.map(fn {sig, fun} ->
        %{
          source: fun.name,
          name: sig.name,
          layout: fun.ret,
          param_layouts: Enum.map(fun.params, &Muro.IR.param_lay/1),
          params: Enum.map(sig.params, fn {_ty, cname} -> cname end),
          ret: sig.ret,
          export: sig.export
        }
      end)

    names =
      signatures
      |> Enum.flat_map(fn sig -> [sig.name | sig.params] end)
      |> Enum.uniq()

    %{
      names: names,
      elixir: Emit.elixir_names(book),
      signatures: signatures,
      layouts:
        Enum.map(signatures, &%{name: &1.source, layout: &1.layout, params: &1.param_layouts}) ++
          data_layouts(book),
      clauses: Enum.map(sigs, &decl/1)
    }
  end

  @doc """
  `render/2` plus the signature of each run, in book order.

  A signature is `%{name, export, params, ret}`. `name` is the C spelling.
  `params` is `{ctype, c_name}` for each live argument. `run internal` has
  `export: false`. `opts` may hold `c_prefix:`, `path:`, and the
  `Muro.IR.Share.funs/2` options `share:`, `inline:`, `inline_max:`,
  `grow_max:`, `cost:`, `spec:`, `dup_max:`, and `inline_small:`.
  """
  def prepare(book, stem, opts \\ []) when is_list(book) and is_binary(stem) and is_list(opts) do
    gfold2_plans = Muro.Emit.Gfold2.plans(book)
    prepare_book(book, stem, opts, gfold2_plans)
  end

  defp prepare_book(book, stem, opts, gfold2_plans)
       when is_list(book) and is_binary(stem) and is_list(opts) do
    prefix = Keyword.get(opts, :c_prefix, "")
    path = Keyword.get(opts, :path, stem <> ".muro")
    book = Muro.Emit.Gfold2.filter_book(book, gfold2_plans)

    with :ok <- validate_c_prefix(prefix),
         {:ok, funs} <-
           IR.elaborate(book,
             refuse_f32: false,
             gfold2: gfold2_plans
           ),
         book = Muro.Emit.QuotientRaw.prune(book, funs: funs),
         :ok <- Rep.check(funs, book),
         :ok <- check_ir(funs, book) do
      nm = name_map(book, prefix)

      looped =
        funs
        |> Muro.IR.Share.funs(Keyword.put_new(Muro.IR.Share.opts(opts), :book, book))
        |> Muro.IR.Loop.funs(book: book)

      with :ok <- check_ir(looped, book),
           {:ok, sigs, texts, extras} <- compile_funs(looped, book, nm, prefix) do
        runs =
          book
          |> Emit.run_defs()
          |> Enum.reject(&Map.has_key?(gfold2_plans, &1.name))

        bytes? = bytes_image?(funs) or data_field_bytes?(book)
        strings? = strings_image?(funs) or data_field_string?(book)
        kinds = buf_kinds(funs, book)
        f32? = f32_image?(funs, book) or f32_image?(looped, book)

        with :ok <- Emit.refuse_may_fail(book),
             {:ok, opt_src, emitted_opts} <- opt_typedefs(funs, book, bytes?, prefix),
             {:ok, sess_h, sess_c} <-
               Muro.Emit.C.Session.fragments(book, path, nm, sigs,
                 c_prefix: prefix,
                 stem: stem
               ) do
          atom? = atom_declared?(book, sigs, funs, emitted_opts)
          stream? = stream_declared?(sigs, book, emitted_opts)

          header =
            header(book, sigs, stem, nm, opt_src, bytes?, strings?, kinds, atom?, stream?, prefix)

          source =
            source(
              book,
              runs,
              sigs,
              funs,
              texts,
              extras,
              stem,
              nm,
              opt_src,
              bytes?,
              strings?,
              f32?,
              stream?,
              prefix
            )

          {:ok, splice_session(header, sess_h), source <> sess_c, sigs}
        end
      end
    else
      {:error, reason} -> {:error, reason}
    end
  end

  defp check_ir(funs, book) do
    case Muro.IR.Check.check(funs, book: book, closures: false) do
      :ok -> :ok
      {:error, [msg | _]} -> {:error, "c:ir: #{msg}"}
    end
  end

  # Empty is the 0.21.14 names. Anything else is concatenated, so the
  # caller includes the separator (`admit_`).
  defp validate_c_prefix(""), do: :ok

  defp validate_c_prefix(prefix) when is_binary(prefix) do
    if prefix =~ ~r/\A[A-Za-z_][A-Za-z0-9_]*\z/, do: :ok, else: {:error, "c:prefix"}
  end

  defp validate_c_prefix(_), do: {:error, "c:prefix"}

  # The header's last non-empty line is the file guard. An earlier
  # `#endif` closes `muro__ALLOC`, and a comment may contain the same
  # word. Session declarations go in front of that last line.
  @doc false
  def splice_session(header, ""), do: header

  def splice_session(header, sess) when is_binary(header) and is_binary(sess) do
    lines = String.split(header, "\n")

    case last_content(lines) do
      {i, "#endif"} ->
        {front, back} = Enum.split(lines, i)
        # One blank line before the session block, then the file guard.
        Enum.join(front, "\n") <> "\n\n" <> String.trim(sess) <> "\n" <> Enum.join(back, "\n")

      _ ->
        header <> "\n" <> sess
    end
  end

  defp last_content(lines) do
    lines
    |> Enum.with_index()
    |> Enum.reverse()
    |> Enum.find_value(fn {line, i} ->
      if String.trim(line) != "", do: {i, String.trim(line)}
    end)
  end

  defp compile_funs(funs, book, nm, prefix \\ "") do
    runs = Emit.run_defs(book)

    funs =
      funs |> propagate_io(book) |> Muro.Emit.NatPrim.refine_funs(book, type_param: true)

    with {:ok, groups, step_map} <- Emit.partition_funs(funs, runs) do
      names = Emit.def_names(book, &(prefix <> spell(&1)), nm.taken)
      by_name = Map.new(groups, fn {fun, _} -> {fun.name, fun} end)

      io = io_names(funs)

      Enum.reduce_while(groups, {:ok, [], [], []}, fn {fun, _steps}, {:ok, sigs, texts, extras} ->
        case compile_fun(fun, book, names, by_name, step_map, nm, prefix, io) do
          {:ok, sig, text, extra} ->
            {:cont, {:ok, sigs ++ [sig], texts ++ [text], extras ++ extra}}

          {:error, _} = err ->
            {:halt, err}
        end
      end)
      |> with_io(groups, book, names, by_name, step_map, nm, prefix, io)
    end
  end

  # A run `Muro.IR.Loop` marked `inout: p` also gets an in-place twin,
  # `static void muro__io_N(..., T *p)`, that writes its result through
  # `p` instead of returning it. A loop whose body ends in
  # `{:inout, f, args}` calls the twin on the address of its
  # accumulator, so the by-value struct is neither copied into the call
  # nor copied back out of it. N is the run's place in the image.
  defp io_names(funs) do
    funs
    |> Enum.with_index()
    |> Enum.filter(fn {f, _i} -> Map.get(f, :inout) != nil end)
    |> Map.new(fn {f, i} -> {f.name, g("io", i)} end)
  end

  # A twin's tail call that passes the updated struct to a run which
  # takes that struct and returns it gets a twin of its own. The run
  # Loop already marked is the seed. A callee is added only when every
  # tail path returns that parameter or a constructor of its type, or
  # calls a run this same rule accepts. A loop, a stream, or an
  # in-place update of some other value stays by value. The first
  # parameter a run is asked to update is the one it updates.
  defp propagate_io(funs, book) when is_list(funs) do
    by_name = Map.new(funs, &{&1.name, &1})

    chosen =
      Map.new(for f <- funs, p = Map.get(f, :inout), is_binary(p), do: {f.name, p})

    chosen = prop_io(Map.to_list(chosen), chosen, by_name, book)

    Enum.map(funs, fn f ->
      case Map.get(chosen, f.name) do
        p when is_binary(p) -> Map.put(f, :inout, p)
        _ -> f
      end
    end)
  end

  defp prop_io([], chosen, _by_name, _book), do: chosen

  defp prop_io([{name, param} | rest], chosen, by_name, book) do
    fun = Map.fetch!(by_name, name)
    cands = io_tail_cands(fun.body, MapSet.new([param]), [])

    {rest, chosen} =
      Enum.reduce(cands, {rest, chosen}, fn {fname, i}, {rest, chosen} ->
        case Map.get(by_name, fname) do
          nil ->
            {rest, chosen}

          callee ->
            case io_consider(callee, i, fun.ret, chosen, by_name, book) do
              {:add, p} -> {[{fname, p} | rest], Map.put(chosen, fname, p)}
              _ -> {rest, chosen}
            end
        end
      end)

    prop_io(rest, chosen, by_name, book)
  end

  defp io_consider(callee, i, alay, chosen, by_name, book) do
    param = param_at(callee, i)

    cond do
      not is_binary(param) ->
        :skip

      not Muro.IR.Loop.io_param?(callee, i, alay, book) ->
        :skip

      Map.get(chosen, callee.name) not in [nil, param] ->
        :skip

      Map.get(callee, :inout) == param ->
        :have

      io_body_ok?(callee, param, by_name, book, MapSet.new()) ->
        {:add, param}

      true ->
        :skip
    end
  end

  defp param_at(fun, i) do
    case Enum.at(fun.params, i) do
      nil -> nil
      p -> IR.param_name(p)
    end
  end

  defp io_body_ok?(fun, param, by_name, book, seen) do
    cond do
      MapSet.member?(seen, fun.name) ->
        true

      io_impure?(fun.body) ->
        false

      true ->
        io_paths?(fun.body, MapSet.new([param]), fun.ret, %{
          by_name: by_name,
          book: book,
          seen: MapSet.put(seen, fun.name)
        })
    end
  end

  defp io_impure?({:loop, _, _, _, _, _, _, _, _}), do: true
  defp io_impure?({:bfold, _, _, _, _}), do: true
  defp io_impure?({:stream, _, _, _}), do: true
  defp io_impure?({:inout, _, _}), do: true
  defp io_impure?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&io_impure?/1)
  defp io_impure?(t) when is_list(t), do: Enum.any?(t, &io_impure?/1)
  defp io_impure?(_), do: false

  defp io_paths?({:var, n}, names, _ret, _ctx), do: MapSet.member?(names, n)
  defp io_paths?({:con, d, _, _}, _names, {:data, d}, _ctx), do: true
  defp io_paths?({:con, d, _, _}, _names, {:data, d, _}, _ctx), do: true

  defp io_paths?({:let, x, :erased, _, _, b}, names, ret, ctx),
    do: io_paths?(b, MapSet.delete(names, x), ret, ctx)

  defp io_paths?({:let, x, _, _, {:var, y}, b}, names, ret, ctx),
    do: io_paths?(b, io_rebind(names, x, y), ret, ctx)

  defp io_paths?({:let, x, _, _, _v, b}, names, ret, ctx),
    do: io_paths?(b, MapSet.delete(names, x), ret, ctx)

  defp io_paths?({:letp, a, b, _, body}, names, ret, ctx) do
    names = names |> MapSet.delete(a) |> MapSet.delete(b)
    io_paths?(body, names, ret, ctx)
  end

  defp io_paths?({:match, _, arms}, names, ret, ctx) when is_list(arms) and arms != [],
    do: io_arm_paths?(arms, names, ret, ctx)

  defp io_paths?({:match, _, _, arms}, names, ret, ctx) when is_list(arms) and arms != [],
    do: io_arm_paths?(arms, names, ret, ctx)

  defp io_paths?({:call, f, args}, names, ret, ctx) when is_binary(f) and is_list(args),
    do: io_call_ok?(f, args, names, ret, ctx)

  defp io_paths?({:inout, f, args}, names, ret, ctx),
    do: io_paths?({:call, f, args}, names, ret, ctx)

  defp io_paths?(_, _, _, _), do: false

  defp io_arm_paths?(arms, names, ret, ctx) do
    Enum.all?(arms, fn {:arm, _, ns, tm} ->
      names = Enum.reduce(ns, names, &MapSet.delete(&2, &1))
      io_paths?(tm, names, ret, ctx)
    end)
  end

  defp io_call_ok?(fname, args, names, ret, ctx) do
    with %{} = callee <- Map.get(ctx.by_name, fname),
         {:ok, i} <- alias_slot(args, names),
         true <- Muro.IR.Loop.io_param?(callee, i, ret, ctx.book),
         p when is_binary(p) <- param_at(callee, i) do
      cond do
        Map.get(callee, :inout) == p -> true
        Map.get(callee, :inout) != nil -> false
        true -> io_body_ok?(callee, p, ctx.by_name, ctx.book, ctx.seen)
      end
    else
      _ -> false
    end
  end

  defp io_rebind(names, x, x), do: names

  defp io_rebind(names, x, y) do
    names = MapSet.delete(names, x)
    if MapSet.member?(names, y), do: MapSet.put(names, x), else: names
  end

  defp io_tail_cands({:let, x, :erased, _, _, b}, names, acc),
    do: io_tail_cands(b, MapSet.delete(names, x), acc)

  defp io_tail_cands({:let, x, _, _, {:var, y}, b}, names, acc),
    do: io_tail_cands(b, io_rebind(names, x, y), acc)

  defp io_tail_cands({:let, x, _, _, _v, b}, names, acc),
    do: io_tail_cands(b, MapSet.delete(names, x), acc)

  defp io_tail_cands({:letp, a, b, _, body}, names, acc) do
    names = names |> MapSet.delete(a) |> MapSet.delete(b)
    io_tail_cands(body, names, acc)
  end

  defp io_tail_cands({:match, _, arms}, names, acc) when is_list(arms),
    do: io_arm_cands(arms, names, acc)

  defp io_tail_cands({:match, _, _, arms}, names, acc) when is_list(arms),
    do: io_arm_cands(arms, names, acc)

  defp io_tail_cands({:call, f, args}, names, acc) when is_binary(f) and is_list(args) do
    case alias_slot(args, names) do
      {:ok, i} -> [{f, i} | acc]
      :error -> acc
    end
  end

  defp io_tail_cands({:inout, f, args}, names, acc),
    do: io_tail_cands({:call, f, args}, names, acc)

  defp io_tail_cands(_, _names, acc), do: acc

  defp io_arm_cands(arms, names, acc) do
    Enum.reduce(arms, acc, fn {:arm, _, ns, tm}, acc ->
      names = Enum.reduce(ns, names, &MapSet.delete(&2, &1))
      io_tail_cands(tm, names, acc)
    end)
  end

  defp alias_slot(args, names) do
    hits =
      args
      |> Enum.with_index()
      |> Enum.filter(fn
        {{:var, n}, _} -> MapSet.member?(names, n)
        _ -> false
      end)

    case hits do
      [{_, i}] ->
        others = List.delete_at(args, i)
        if Enum.any?(others, &alias_mentioned?(&1, names)), do: :error, else: {:ok, i}

      _ ->
        :error
    end
  end

  defp alias_mentioned?({:var, n}, names), do: MapSet.member?(names, n)

  defp alias_mentioned?(t, names) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&alias_mentioned?(&1, names))

  defp alias_mentioned?(t, names) when is_list(t), do: Enum.any?(t, &alias_mentioned?(&1, names))
  defp alias_mentioned?(_, _), do: false

  defp alias_let(st, name, val) do
    if is_binary(Map.get(st, :io_param)) do
      alias =
        if match?({:var, _}, val),
          do: io_rebind(io_aliases(st), name, elem(val, 1)),
          else: MapSet.delete(io_aliases(st), name)

      %{st | io_alias: alias}
    else
      st
    end
  end

  defp io_aliases(st) do
    case Map.get(st, :io_param) do
      p when is_binary(p) -> Map.get(st, :io_alias, MapSet.new([p]))
      _ -> MapSet.new()
    end
  end

  defp restore_alias(st, nil), do: Map.delete(st, :io_alias)
  defp restore_alias(st, saved), do: Map.put(st, :io_alias, saved)

  # The call writes through the pointer. Its value is that pointer's
  # referent, so the twin's final store is the call itself.
  defp emit_io_tail({:inout, name, args}, env, st, _expect) do
    with {:ok, {pre, call, acc_c, st}} <- io_call(name, args, env, st) do
      {:ok, {squash([pre, call <> ";"]), acc_c, call_lay(st, name), st}}
    end
  end

  defp emit_io_tail({:call, name, args}, env, st, expect),
    do: emit_io_tail({:inout, name, args}, env, st, expect)

  defp io_tail_call?({:call, name, args}, st) when is_binary(name) and is_list(args) do
    aliases = io_aliases(st)

    with true <- MapSet.size(aliases) > 0,
         %{inout: cin, params: params} <- Map.get(st.funs, name),
         twin when is_binary(twin) <- Map.get(st.io, name),
         {:ok, i} <- alias_slot(args, aliases),
         true <- IR.param_name(Enum.at(params, i)) == cin do
      true
    else
      _ -> false
    end
  end

  defp io_tail_call?({:inout, name, args}, st), do: io_tail_call?({:call, name, args}, st)
  defp io_tail_call?(_, _), do: false

  # `(*p)` is the twin's spelling of the parameter. Its address is `p`.
  defp ref_of("(*" <> rest = c) do
    bare = String.trim_trailing(rest, ")")
    if bare <> ")" == rest, do: bare, else: "&" <> c
  end

  defp ref_of(c), do: "&" <> c

  defp with_io({:ok, sigs, texts, extras}, groups, book, names, by_name, step_map, nm, prefix, io)
       when map_size(io) > 0 do
    groups
    |> Enum.filter(fn {fun, _} -> Map.has_key?(io, fun.name) end)
    |> Enum.reduce_while({:ok, [], []}, fn {fun, _}, {:ok, protos, defs} ->
      case compile_io(fun, book, names, by_name, step_map, nm, prefix, io) do
        {:ok, proto, text, []} ->
          {:cont, {:ok, protos ++ [proto], defs ++ [text]}}

        {:ok, _proto, _text, _more} ->
          {:halt,
           {:error, IR.attach_run("c:unsupported: in-place body is not one call", fun.name)}}

        {:error, msg} when is_binary(msg) ->
          {:halt, {:error, IR.attach_run(msg, fun.name)}}

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, protos, defs} -> {:ok, sigs, texts, [Enum.join(protos, "\n") | extras] ++ defs}
      err -> err
    end
  end

  defp with_io(result, _groups, _book, _names, _by_name, _step_map, _nm, _prefix, _io),
    do: result

  defp compile_fun(fun, book, names, by_name, step_map, nm, prefix, io) do
    case Muro.Emit.NatPrim.op_of(fun.name, book) do
      {:ok, op} -> compile_nat_fun(op, fun, book, names, nm, prefix)
      :error -> compile_fun_ir(fun, book, names, by_name, step_map, nm, prefix, io)
    end
  end

  # Library `Nat` arithmetic is the host integer operation. The signature
  # stays the run's signature. `plus` aborts on overflow. `pred` and
  # `minus` saturate at zero. `compare` calls the `Ordering` constructors.
  defp compile_nat_fun(op, fun, book, names, nm, prefix) do
    file_scope = file_scope(nm, MapSet.new(Map.values(names)))

    {bound, _scope} =
      Enum.map_reduce(fun.params, file_scope, fn {pname, lay, _g}, scope ->
        {c, scope} = Name.bind(spell(pname), scope)
        {{pname, c, lay}, scope}
      end)

    sig = %{
      name: Map.fetch!(names, fun.name),
      source: fun.name,
      export: fun.export,
      params: for({_n, c, lay} <- bound, do: {ctype(lay, book, prefix), c}),
      ret: ctype(fun.ret, book, prefix)
    }

    args = Enum.map(bound, fn {_n, c, _lay} -> c end)
    body = nat_prim_c(op, args, nm)

    {:ok, sig, "#{decl(sig)} {\n#{body}\n}", []}
  end

  defp nat_prim_c(:pred, [x], _nm) do
    "  return #{x} == 0 ? 0 : #{x} - 1;"
  end

  defp nat_prim_c(:plus, [x, y], _nm) do
    r = g("n")

    """
      #{g("nat")} #{r};
      if (__builtin_add_overflow(#{x}, #{y}, &#{r})) #{g("NAT_TRAP")}();
      return #{r};
    """
    |> String.trim_trailing()
  end

  defp nat_prim_c(:max, [x, y], _nm), do: "  return #{x} > #{y} ? #{x} : #{y};"
  defp nat_prim_c(:min, [x, y], _nm), do: "  return #{x} < #{y} ? #{x} : #{y};"
  defp nat_prim_c(:minus, [x, y], _nm), do: "  return #{x} > #{y} ? #{x} - #{y} : 0;"

  defp nat_prim_c(:times, [x, y], _nm) do
    r = g("n")

    """
      #{g("nat")} #{r};
      if (__builtin_mul_overflow(#{x}, #{y}, &#{r})) #{g("NAT_TRAP")}();
      return #{r};
    """
    |> String.trim_trailing()
  end

  defp nat_prim_c(:quot, [x, y], _nm), do: "  if (#{y} == 0) return 0;\n  return #{x} / #{y};"
  defp nat_prim_c(:rem, [x, y], _nm), do: "  if (#{y} == 0) return 0;\n  return #{x} % #{y};"

  defp nat_prim_c(:compare, [x, y], nm) do
    lt = Map.fetch!(nm.ctors, {"Ordering", "lt"})
    eq = Map.fetch!(nm.ctors, {"Ordering", "eq"})
    gt = Map.fetch!(nm.ctors, {"Ordering", "gt"})
    "  if (#{x} < #{y}) return #{lt}();\n  if (#{x} == #{y}) return #{eq}();\n  return #{gt}();"
  end

  defp compile_fun_ir(fun, book, names, by_name, step_map, nm, prefix, io) do
    file_scope = file_scope(nm, MapSet.new(Map.values(names) ++ Map.values(io)))

    {bound, scope} =
      Enum.map_reduce(fun.params, file_scope, fn {pname, lay, _g}, scope ->
        {c, scope} = Name.bind(spell(pname), scope)
        {{pname, c, lay}, scope}
      end)

    sig = %{
      name: Map.fetch!(names, fun.name),
      source: fun.name,
      export: fun.export,
      params: for({_n, c, lay} <- bound, do: {ctype(lay, book, prefix), c}),
      ret: ctype(fun.ret, book, prefix)
    }

    env = Enum.reduce(bound, [], fn {n, c, lay}, env -> [{n, c, lay} | env] end)

    # A match in tail position returns from each arm (`:return`), so no
    # temporary holds the result. A string result is converted by
    # `as_ret/3` after the match, so it keeps the temporary.
    st =
      fun_state(names, book, by_name, step_map, nm, prefix, io, file_scope, scope)
      |> Map.put(:dest, if(fun.ret == :string, do: nil, else: :return))
      |> Map.put(:f32_def, fun.name)
      |> Map.put(:fun_bound, bound)

    with {:ok, {pre, expr, lay, st}} <- emit_ir(fun.body, env, st, sig.ret),
         {:ok, expr} <- fun_result(expr, lay, fun.ret, sig.ret, st) do
      discards =
        bound
        |> Enum.reject(fn {n, _c, _lay} -> uses?(fun.body, n) end)
        |> Enum.map_join("\n", fn {_n, c, _lay} -> "  (void)#{c};" end)

      body =
        cond do
          expr == :return ->
            [discards, indent(pre, 2)] |> Enum.reject(&(&1 == "")) |> Enum.join("\n")

          discards != "" and pre != "" ->
            discards <> "\n" <> indent(pre, 2) <> "\n  return #{expr};"

          discards != "" ->
            discards <> "\n  return #{expr};"

          pre != "" ->
            indent(pre, 2) <> "\n  return #{expr};"

          true ->
            "  return #{expr};"
        end

      {:ok, sig, "#{decl(sig)} {\n#{body}\n}", st.envs ++ st.steps}
    end
    |> name_emit(fun.name)
  end

  defp name_emit({:error, msg}, name) when is_binary(msg), do: {:error, IR.attach_run(msg, name)}
  defp name_emit(other, _name), do: other

  defp fun_state(names, book, by_name, step_map, nm, prefix, io, file_scope, scope) do
    %{
      t: 0,
      dest: nil,
      s: 0,
      steps: [],
      envs: [],
      names: names,
      io: io,
      book: book,
      funs: by_name,
      steps_by_name: step_map,
      fold_done: MapSet.new(),
      nm: nm,
      prefix: prefix,
      file_scope: file_scope,
      base_scope: scope,
      scope: scope
    }
  end

  # The in-place twin of `fun` (see `io_names/1`). The updated parameter
  # is `T *p`, read as `(*p)`. The body is the run's own body, so every
  # read of `(*p)` happens before the one store of the result at the end.
  defp compile_io(fun, book, names, by_name, step_map, nm, prefix, io) do
    file_scope = file_scope(nm, MapSet.new(Map.values(names) ++ Map.values(io)))
    target = Map.fetch!(fun, :inout)

    {bound, scope} =
      Enum.map_reduce(fun.params, file_scope, fn {pname, lay, _g}, scope ->
        {c, scope} = Name.bind(spell(pname), scope)
        {{pname, c, lay}, scope}
      end)

    params =
      for {n, c, lay} <- bound do
        ty = ctype(lay, book, prefix)
        if n == target, do: {String.trim_trailing(ty) <> " *", c}, else: {ty, c}
      end

    env =
      Enum.reduce(bound, [], fn {n, c, lay}, env ->
        [{n, if(n == target, do: "(*#{c})", else: c), lay} | env]
      end)

    {_, ptr, _} = Enum.find(bound, fn {n, _c, _lay} -> n == target end)
    ret = ctype(fun.ret, book, prefix)

    # A match in tail position stores its arms' values through `p`
    # directly, and an arm whose value is `(*p)` stores nothing.
    # A tail call that passes `p` to another in-place twin is that
    # call, and its value is `(*p)` after the call.
    st =
      fun_state(names, book, by_name, step_map, nm, prefix, io, file_scope, scope)
      |> Map.put(:dest, "(*#{ptr})")
      |> Map.put(:io_param, target)
      |> Map.put(:io_alias, MapSet.new([target]))
      |> Map.put(:f32_def, fun.name)

    with {:ok, {pre, expr, lay, st}} <- emit_ir(fun.body, env, st, ret),
         {:ok, expr} <-
           if(expr == "(*#{ptr})", do: {:ok, expr}, else: fit_ok(expr, lay, ret, st)) do
      expr = as_ret(expr, lay, fun.ret)

      discards =
        bound
        |> Enum.reject(fn {n, _c, _lay} -> uses?(fun.body, n) end)
        |> Enum.map_join("\n", fn {_n, c, _lay} -> "  (void)#{c};" end)

      store = if expr == "(*#{ptr})", do: "", else: "  *#{ptr} = #{expr};"

      body =
        [discards, if(pre == "", do: "", else: indent(pre, 2)), store]
        |> Enum.reject(&(&1 == ""))
        |> Enum.join("\n")

      args = Enum.map_join(params, ", ", fn {ty, name} -> "#{ty}#{name}" end)
      head = "__attribute__((unused)) static void #{Map.fetch!(io, fun.name)}(#{args})"
      {:ok, head <> ";", "#{head} {\n#{body}\n}", st.envs ++ st.steps}
    end
    |> name_emit(fun.name)
  end

  defp decl(sig) do
    args =
      case sig.params do
        [] -> "void"
        ps -> Enum.map_join(ps, ", ", fn {ty, name} -> "#{ty}#{name}" end)
      end

    kw = if sig.export, do: "", else: "__attribute__((unused)) static "
    "#{kw}#{sig.ret}#{sig.name}(#{args})"
  end

  defp telescope(t), do: telescope(t, [])
  defp telescope({:pi, q, a, x, b}, acc), do: telescope(b, [{q, a, x} | acc])
  defp telescope(ret, acc), do: {Enum.reverse(acc), ret}

  # A term in tail position of a match arm, or of a `let` body there,
  # writes the arm's value straight into the enclosing match's temporary
  # (`st.dest`) instead of into a fresh temporary that each level copies
  # up. Any other term is emitted with no destination, and the arm
  # assigns its value. The one store on a path is the last statement of
  # its innermost arm.
  defp emit_ir(tm, env, st, expect) do
    case Map.get(st, :dest) do
      nil ->
        emit_ir0(tm, env, st, expect)

      d ->
        cond do
          dest_form?(tm) ->
            emit_ir0(tm, env, st, expect)

          io_tail_call?(tm, st) ->
            with {:ok, {pre, ex, lay, st}} <- emit_io_tail(tm, env, %{st | dest: nil}, expect) do
              {:ok, {pre, ex, lay, %{st | dest: d}}}
            end

          true ->
            with {:ok, {pre, ex, lay, st}} <- emit_ir0(tm, env, %{st | dest: nil}, expect) do
              {:ok, {pre, ex, lay, %{st | dest: d}}}
            end
        end
    end
  end

  defp dest_form?({:match, _, _}), do: true
  defp dest_form?({:let, _, lay, _, _, body}) when lay != :erased and body != :abort, do: true
  defp dest_form?(_), do: false

  # A match's temporary: the destination it inherits, or a fresh one.
  # Its arms are emitted with that temporary as their destination.
  defp slot(st) do
    case Map.get(st, :dest) do
      nil ->
        {t, st} = newt(st)
        {t, true, Map.put(st, :dest, t)}

      d ->
        {d, false, st}
    end
  end

  defp slot_init(true, expect, tname, st), do: init_temp(expect, tname, st)
  defp slot_init(false, _expect, _tname, _st), do: ""

  defp assign(tname, ex) when tname == ex, do: ""
  defp assign(:return, ex), do: "return #{ex};"
  defp assign(tname, ex), do: "#{tname} = #{ex};"

  defp emit_ir0({:var, name}, env, st, expect) do
    case lookup(env, name) do
      {c, lay} ->
        {:ok, {"", adapt(c, lay, expect, st), adapted_lay(lay, expect, st), st}}

      nil ->
        {:error, "c:unsupported: unbound variable"}
    end
  end

  defp emit_ir0(:ze, _env, st, _expect), do: {:ok, {"", "#{g("zero")}()", :nat, st}}
  defp emit_ir0(:tt, _env, st, _expect), do: {:ok, {"", "#{g("tt")}()", :unit, st}}

  defp emit_ir0({:nat, n}, _env, st, _expect) when is_integer(n) and n >= 0 do
    if n > Muro.Emit.NatPrim.u64_max() do
      {:error, Muro.Emit.NatPrim.numeral_error()}
    else
      {:ok, {"", "(#{g("nat")})UINT64_C(#{n})", :nat, st}}
    end
  end

  defp emit_ir0({:su, u}, env, st, _expect) do
    with {:ok, {pre, ex, _lay, st}} <- emit_ir(u, env, st, nat_ty()) do
      {:ok, {pre, "#{g("suc")}(#{ex})", :nat, st}}
    end
  end

  defp emit_ir0({:call, name, args}, env, st, _expect) do
    with {:ok, {pres, exprs, st}} <- emit_args(args, live_ctypes(st, name), env, st) do
      {:ok,
       {squash(pres), "#{ename(st, name)}(#{Enum.join(exprs, ", ")})", call_lay(st, name), st}}
    end
  end

  defp emit_ir0({:con, "Atom", name, []}, _env, st, _expect) do
    {:ok, {"", atom_c(name, st.nm), {:data, "Atom"}, st}}
  end

  defp emit_ir0({:con, dname, cname, args}, env, st, _expect) do
    with {:ok, {pres, exprs, st}} <- emit_args(args, con_ctypes(st, cname), env, st) do
      fun = Map.fetch!(st.nm.ctors, {dname, cname})
      expr = enum_ctor_expr(dname, cname, fun, exprs, st)
      {:ok, {squash(pres), expr, {:data, dname}, st}}
    end
  end

  # An erased constructor field, marked `:erased`. `0`, and the payload
  # is ignored. A zero passed under a spec alias is bound at the
  # argument's layout, so this clause does not see it.
  defp emit_ir0({:let, name, :erased, _g, _val, body}, env, st, expect) do
    {c, scope} = Name.bind(spell(name), st.scope)
    st = %{st | scope: scope}

    with {:ok, {pre, ex, lay, st}} <- emit_ir(body, [{name, c, :opaque} | env], st, expect) do
      void = if uses?(body, name), do: "", else: "(void)#{c};"
      {:ok, {squash(["void *#{c} = 0;", void, pre]), ex, lay, st}}
    end
  end

  # `matchEmpty`. The scrutinee is bound only so the expression is evaluated.
  defp emit_ir0({:let, _name, _lay, _g, val, :abort}, env, st, _expect) do
    with {:ok, {pre, ex, _vlay, st}} <- emit_ir(val, env, st, "void *") do
      stmt = squash([pre, "(void)(#{ex});", "/* unreachable */", "abort();"])
      {:ok, {stmt, "0", :opaque, st}}
    end
  end

  defp emit_ir0({:let, name, lay, _g, val, body}, env, st, expect) do
    ty = ctype(lay, st.book, st.prefix)
    d = Map.get(st, :dest)
    saved_alias = Map.get(st, :io_alias)
    saved_slot_inst = Map.get(st, :slot_inst, %{})

    with {:ok, {pre, ex, vlay, st}} <- emit_ir(val, env, Map.put(st, :dest, nil), ty),
         {:ok, fitted} <- fit_ok(ex, vlay, ty, st) do
      {local, st} = news(Map.put(st, :dest, d))
      st = st |> alias_let(name, val) |> Map.put(:slot_inst, Map.delete(saved_slot_inst, name))

      with {:ok, {pre2, ex2, blay, st}} <-
             emit_ir(body, [{name, local, lay} | env], st, expect) do
        void = if uses?(body, name), do: "", else: "(void)#{local};"
        stmt = squash([pre, "#{ty}#{local} = #{fitted};", void, pre2])

        {:ok,
         {stmt, ex2, blay,
          st |> restore_alias(saved_alias) |> Map.put(:slot_inst, saved_slot_inst)}}
      end
    end
  end

  defp emit_ir0({:pair, a, b}, env, st, _expect) do
    with {:ok, {pre, ea, la, st}} <- emit_ir(a, env, st, "void *"),
         {:ok, {pre2, eb, lb, st}} <- emit_ir(b, env, st, "void *") do
      cond do
        buf_slot_lay?(la, st) or buf_slot_lay?(lb, st) ->
          {:error, "c:unboxed: buffer in a pair"}

        Rep.value_lay?(st.book, la) or Rep.value_lay?(st.book, lb) ->
          {:error, "c:unboxed: unboxed value in a pair"}

        poly_opt_lay?(la) or poly_opt_lay?(lb) ->
          {:error, "c:unsupported: Opt in a pair"}

        true ->
          {:ok,
           {squash([pre, pre2]),
            "#{g("mk_pair")}(#{slot_store(ea, la, st)}, #{slot_store(eb, lb, st)})",
            {:pair, la, lb}, st}}
      end
    end
  end

  # `bufLen`, `bufGet`, and `bufSwap` are pairs. Fusing the `let`
  # keeps both halves in locals. The generic clause below would
  # allocate a `muro__pair` on every read.
  defp emit_ir0({:letp, a, b, {:buf_len, buf}, body}, env, st, expect) do
    with {:ok, ek, pb, eb, st} <- emit_buf_operand(buf, env, st) do
      bty = ctype({:buf, ek}, st.book, st.prefix)
      {tb, st} = news(st)
      {ca, scope} = Name.bind(spell(a), st.scope)
      {cb, scope} = Name.bind(spell(b), scope)
      st = %{st | scope: scope}
      env1 = [{b, cb, {:buf, ek}}, {a, ca, :u64} | env]

      with {:ok, {pre2, ex2, blay, st}} <- emit_ir(body, env1, st, expect) do
        stmt =
          squash([
            pb,
            "#{bty}#{tb} = #{eb};",
            "uint64_t #{ca} = (uint64_t)#{tb}.n;",
            "#{bty}#{cb} = #{tb};",
            unused_binders([{a, ca}, {b, cb}], body),
            pre2
          ])

        {:ok, {stmt, ex2, blay, st}}
      end
    end
  end

  defp emit_ir0({:letp, a, b, {:buf_get, buf, idx}, body}, env, st, expect) do
    with {:ok, ek, pb, eb, st} <- emit_buf_operand(buf, env, st),
         {:ok, {pi, ei, ilay, st}} <- emit_ir(idx, env, st, "uint64_t "),
         {:ok, ei} <- fit_ok(ei, ilay, "uint64_t ", st) do
      fuse_buf_read(a, b, ek, pb, eb, pi, ei, nil, nil, body, env, st, expect)
    end
  end

  defp emit_ir0({:letp, a, b, {:buf_swap, buf, idx, val}, body}, env, st, expect) do
    with {:ok, ek, pb, eb, st} <- emit_buf_operand(buf, env, st),
         ety = ctype(ek, st.book, st.prefix),
         {:ok, {pi, ei, ilay, st}} <- emit_ir(idx, env, st, "uint64_t "),
         {:ok, ei} <- fit_ok(ei, ilay, "uint64_t ", st),
         {:ok, {pv, ev, vlay, st}} <- emit_ir(val, env, st, ety),
         {:ok, ev} <- fit_ok(ev, vlay, ety, st) do
      fuse_buf_read(a, b, ek, pb, eb, pi, ei, pv, ev, body, env, st, expect)
    end
  end

  defp emit_ir0({:letp, a, b, e, body}, env, st, expect) do
    with {:ok, {pre, ex, elay, st}} <- emit_ir(e, env, st, pair_ptr()),
         {:ok, ex} <- fit_ok(ex, elay, pair_ptr(), st),
         {la, lb} = pair_halves(elay) |> then(fn {x, y} -> {slot_lay(x), slot_lay(y)} end),
         :ok <- letp_halves_ok(la, lb, st) do
      {sname, st} = news(st)
      {ca, scope} = Name.bind(spell(a), st.scope)
      {cb, scope} = Name.bind(spell(b), scope)
      st = %{st | scope: scope}
      env1 = [{b, cb, lb}, {a, ca, la} | env]

      with {:ok, {pre2, ex2, blay, st}} <- emit_ir(body, env1, st, expect) do
        unused =
          [{a, ca}, {b, cb}]
          |> Enum.reject(fn {n, _} -> uses?(body, n) end)
          |> Enum.map_join("\n", fn {_n, c} -> "(void)#{c};" end)

        stmt =
          squash([
            pre,
            "#{pair_ptr()}#{sname} = #{ex};",
            bind_half_c(ca, sname, g("field_fst"), la, st),
            bind_half_c(cb, sname, g("field_snd"), lb, st),
            unused,
            pre2
          ])

        {:ok, {stmt, ex2, blay, st}}
      end
    end
  end

  defp emit_ir0({:uncons, e}, env, st, _expect) do
    with {:ok, {pre, ex, elay, st}} <- emit_ir(e, env, st, stream_ptr()),
         {:ok, ex} <- fit_ok(ex, elay, stream_ptr(), st) do
      {sname, st} = news(st)
      {pname, st} = news(st)
      {hname, st} = news(st)
      {nname, st} = news(st)
      {tname, st} = news(st)

      stmt =
        squash([
          "#{stream_ptr()}#{sname} = #{ex};",
          "#{pair_ptr()}#{pname} = #{sname}->#{g("field_step")}(#{sname}->#{g("field_env")}, #{sname}->#{g("field_seed")});",
          "#{slot_ty()}#{hname} = #{pname}->#{g("field_fst")};",
          "#{slot_ty()}#{nname} = #{pname}->#{g("field_snd")};",
          "#{stream_ptr()}#{tname} = #{g("stream_new")}(#{nname}, #{sname}->#{g("field_env")}, #{sname}->#{g("field_step")});"
        ])

      {:ok,
       {squash([pre, stmt]), "#{g("mk_pair")}(#{hname}, #{g("slot_ptr")}(#{tname}))",
        uncons_lay(elay), st}}
    end
  end

  defp emit_ir0({:stream, seed, caps, step_name}, env, st, _expect) do
    with {:ok, step} <- fetch_step(st, step_name),
         {:ok, {seed_p, cap_ps}} <- ok_split(step.params, caps),
         seed_want = seed_domain(seed_p, lay_of(seed, env, st)),
         {:ok, {pre, seed_ex, seed_lay, st}} <-
           emit_ir(seed, env, st, ctype(seed_want, st.book, st.prefix)) do
      id = step_id(step_name)
      slots = capture_slots(caps, cap_ps, st.file_scope)
      pointer_lays = [seed_lay | Enum.map(slots, fn {_n, _f, _tm, lay} -> lay end)]

      cond do
        Enum.any?(
          pointer_lays,
          &(buf_lay?(&1) or Muro.IR.Check.contains_buf_lay?(&1, %{book: st.book}))
        ) ->
          {:error, "c:unboxed: buffer in a stream"}

        Enum.any?(pointer_lays, &Rep.value_lay?(st.book, &1)) ->
          {:error, "c:unboxed: unboxed value in a stream"}

        Enum.any?(pointer_lays, &poly_opt_lay?/1) ->
          {:error, "c:unsupported: Opt in a stream"}

        true ->
          with {:ok, {cpre, outers, st}} <- emit_outers(slots, env, st) do
            {env_ty, env_src, env_ex, st} = alloc_env(slots, outers, id, st)
            saved = st.scope

            with {:ok, {src, st}} <- emit_step_fun(step, slots, seed_p, id, env_ty, st) do
              expr =
                "#{g("stream_new")}(#{slot_store(seed_ex, seed_lay, st)}, #{env_ex}, #{g("step", id)})"

              st = %{st | steps: st.steps ++ [src], scope: saved}

              {:ok,
               {squash([pre, cpre, env_src]), expr, {:stream, seed_domain(seed_p, seed_lay)}, st}}
            end
          end
      end
    end
  end

  defp emit_ir0({:match, scrut, arms} = tm, env, st, expect) do
    slay = lay_of(scrut, env, st)
    scrut_inst = scrut_inst_lay(scrut, slay, st)
    kind = match_kind(slay, arms, st.book)
    rlay = lay_of(tm, env, st)
    # A word operation emits its operand as `void *`. The arms still
    # name a word, so the temporary uses that layout.
    expect = match_expect(expect, rlay, st)

    d = Map.get(st, :dest)
    saved_lay = Map.get(st, :scrut_lay)

    sty = scrut_ty(kind, st.book, st.prefix)

    with :ok <- value_slot_scrut(kind, slay, st),
         {:ok, {pre, ex, elay, st}} <-
           emit_ir(scrut, env, Map.put(st, :dest, nil), sty),
         {:ok, ex} <- fit_ok(ex, elay, sty, st),
         {:ok, {stmt, name, st}} <-
           emit_switch(
             kind,
             pre,
             ex,
             arms,
             env,
             st |> Map.put(:dest, d) |> Map.put(:scrut_lay, scrut_inst),
             expect
           ) do
      {:ok,
       {stmt, name, fitted_lay(rlay, expect, st),
        st |> restore_scrut(saved_lay) |> Map.put(:dest, d)}}
    end
  end

  defp emit_ir0({:wrd, :f32, :some, [arg]}, env, st, _expect) do
    with {:ok, {pre, ex, lay, st}} <- emit_ir(arg, env, st, "float ") do
      ex = store_as(ex, lay, "float ", st)
      {tmp, st} = news(st)
      name = opt_name(:f32)
      more = "#{name} #{tmp};\n#{tmp}.tag = 1;\n#{tmp}.val = #{ex};"
      {:ok, {squash([pre, more]), tmp, {:opt, :f32}, st}}
    end
  end

  defp emit_ir0({:wrd, k, op, args}, env, st, expect) do
    case const_word_shift(k, op, args) do
      {:ok, x, n} ->
        with {:ok, {pre, ex, _lay, st}} <- emit_ir(x, env, st, "void *") do
          {more, expr, st} = shift_const_c(k, op, ex, n, st)
          {:ok, {squash([pre, more]), expr, k, st}}
        end

      :no ->
        with {:ok, {pres, exprs, st}} <- emit_word_args(args, env, st) do
          case word_c(k, op, exprs, st, expect) do
            {:ok, {more, expr, lay, st}} ->
              {:ok, {squash(pres ++ [more]), expr, lay, st}}

            {:error, _} = err ->
              err
          end
        end
    end
  end

  defp emit_ir0(:abort, _env, st, _expect) do
    {:ok, {squash(["/* unreachable */", "abort();"]), "0", :opaque, st}}
  end

  defp emit_ir0({:byt, bin}, _env, st, _expect) when is_binary(bin) do
    if bin == "" do
      {:ok, {"", "#{g("slice_empty")}()", :slice, st}}
    else
      {name, st} = news(st)
      bytes = bin |> :binary.bin_to_list() |> Enum.map_join(", ", &Integer.to_string/1)
      pre = "static const uint8_t #{name}[] = {#{bytes}};"
      expr = "(#{g("slice")}){#{name}, sizeof #{name}}"
      {:ok, {pre, expr, :slice, st}}
    end
  end

  defp emit_ir0({:bcat, a, b}, env, st, _expect) do
    with {:ok, {pa, ea, _, st}} <- emit_ir(a, env, st, slice_ty()),
         {:ok, {pb, eb, _, st}} <- emit_ir(b, env, st, slice_ty()) do
      {:ok, {squash([pa, pb]), "#{g("bytes_cat")}(#{ea}, #{eb})", :slice, st}}
    end
  end

  defp emit_ir0({:blen, a}, env, st, _expect) do
    with {:ok, {pre, ex, _, st}} <- emit_ir(a, env, st, slice_ty()) do
      {:ok, {pre, "(uint64_t)((#{ex}).n)", :u64, st}}
    end
  end

  defp emit_ir0({:beq, a, b}, env, st, _expect) do
    with {:ok, {pa, ea, _, st}} <- emit_ir(a, env, st, slice_ty()),
         {:ok, {pb, eb, _, st}} <- emit_ir(b, env, st, slice_ty()) do
      {:ok, {squash([pa, pb]), "#{g("slice_eq")}(#{ea}, #{eb})", :wbool, st}}
    end
  end

  defp emit_ir0({:bsub, s, off, len}, env, st, _expect) do
    with {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()),
         {:ok, {po, eo, _, st}} <- emit_ir(off, env, st, "uint64_t "),
         {:ok, {pn, en, _, st}} <- emit_ir(len, env, st, "uint64_t ") do
      {:ok, {squash([ps, po, pn]), "#{g("slice_sub")}(#{es}, #{eo}, #{en})", :slice, st}}
    end
  end

  defp emit_ir0({:bget, s, i}, env, st, _expect) do
    with {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()),
         {:ok, {pi, ei, _, st}} <- emit_ir(i, env, st, "uint64_t ") do
      {:ok, {squash([ps, pi]), "#{g("slice_get")}(#{es}, #{ei})", {:opt, :u8}, st}}
    end
  end

  defp emit_ir0({:btil, s, b}, env, st, _expect) do
    if tiny_bound?(s) do
      emit_open_scan(:until, s, b, env, st)
    else
      with {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()),
           {:ok, {pb, eb, _, st}} <- emit_ir(b, env, st, "uint8_t ") do
        {:ok, {squash([ps, pb]), "#{g("slice_until")}(#{es}, #{eb})", :slice, st}}
      end
    end
  end

  defp emit_ir0({:baft, s, b}, env, st, _expect) do
    if tiny_bound?(s) do
      emit_open_scan(:after, s, b, env, st)
    else
      with {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()),
           {:ok, {pb, eb, _, st}} <- emit_ir(b, env, st, "uint8_t ") do
        {:ok, {squash([ps, pb]), "#{g("slice_after")}(#{es}, #{eb})", :slice, st}}
      end
    end
  end

  defp emit_ir0({:sbytes, s}, env, st, _expect) do
    with {:ok, {pre, ex, lay, st}} <- emit_ir(s, env, st, str_ty()) do
      {:ok, {pre, "#{g("str_bytes")}(#{as_str(ex, lay)})", :slice, st}}
    end
  end

  defp emit_ir0({:bunc, s}, env, st, _expect) do
    nothing = Map.get(st.nm.ctors, {"Maybe", "nothing"})
    just = Map.get(st.nm.ctors, {"Maybe", "just"})

    if nothing == nil or just == nil do
      {:error, "c:unsupported: sliceUncons needs the Maybe constructors"}
    else
      with {:ok, {pre, ex, _, st}} <- emit_ir(s, env, st, slice_ty()) do
        {out, st} = news(st)
        {bp, st} = news(st)
        {sp, st} = news(st)
        alloc = g("ALLOC")
        sl = g("slice")

        stmt = """
        #{struct_ptr("Maybe", st.prefix)}#{out};
        if ((#{ex}).n == 0) {
          #{out} = #{nothing}();
        } else {
          uint8_t *#{bp} = #{alloc}(1);
          if (#{bp} == 0) abort();
          *#{bp} = (#{ex}).p[0];
          #{sl} *#{sp} = #{alloc}(sizeof *#{sp});
          if (#{sp} == 0) abort();
          *#{sp} = (#{sl}){(#{ex}).p + 1, (#{ex}).n - 1};
          #{out} = #{just}(#{g("mk_pair")}(#{g("slot_ptr")}(#{bp}), #{g("slot_ptr")}(#{sp})));
        }
        """

        {:ok, {squash([pre, stmt]), out, {:data, "Maybe"}, st}}
      end
    end
  end

  # `Muro.IR.Loop`: the fold step is the loop body. The captures are
  # bound once, the accumulator is a local the body assigns, and a body
  # that returns the accumulator unchanged assigns nothing. A body that
  # ends in `{:inout, f, args}` calls `f`'s in-place twin on the
  # accumulator's address. The body sees only the loop's binders.
  # `inert_skip/5` jumps to the next byte that can change the
  # accumulator, when that set is one, two, or three constants.
  # `needle_loop/3` replaces a fold that is the border automaton of a
  # fixed string. `class_loop/3` replaces a fold that counts bytes in
  # one class and stops at the first byte outside it.
  # `lit_table_loop/3` replaces a fold of a short literal slice whose
  # step is a pure function of one octet. Anything else is the byte loop.
  defp emit_ir0({:loop, _, _, _, _, _, _, _, _} = tm, env, st, expect) do
    case needle_loop(tm, env, st) do
      {:ok, emitted} ->
        {:ok, emitted}

      :no ->
        case class_loop(tm, env, st) do
          {:ok, emitted} ->
            {:ok, emitted}

          :no ->
            case lit_table_loop(tm, env, st) do
              {:ok, emitted} -> {:ok, emitted}
              :no -> emit_byte_loop(tm, env, st, expect)
              {:error, _} = err -> err
            end

          {:error, _} = err ->
            err
        end

      {:error, _} = err ->
        err
    end
  end

  # In expression position (a match arm of a loop body) the in-place
  # call is a comma expression whose value is the updated accumulator.
  defp emit_ir0({:inout, name, args}, env, st, _expect) do
    with {:ok, {pre, call, acc_c, st}} <- io_call(name, args, env, st) do
      {:ok, {pre, "(#{call}, #{acc_c})", call_lay(st, name), st}}
    end
  end

  defp emit_ir0({:bfold, step, caps, z, s}, env, st, _expect) do
    ret_lay = fold_ret(st, step)
    cty = ctype(ret_lay, st.book, st.prefix)

    with {:ok, st} <- ensure_fold_step(step, st),
         {:ok, {cpre, cexs, st}} <- emit_cap_list(step, caps, env, st),
         {:ok, {pz, ez, zlay, st}} <- emit_ir(z, env, st, cty),
         {:ok, ez} <- fit_ok(ez, zlay, cty, st),
         {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()) do
      {acc, st} = news(st)
      {cur, st} = news(st)
      {b, st} = news(st)
      {rest, st} = news(st)
      sl = g("slice")
      call = Enum.join(cexs ++ [b, rest, acc], ", ")

      with {:ok, {stop, st}} <- fold_stop(step, acc, ret_lay, env, st) do
        loop = """
        #{cty}#{acc} = #{ez};
        #{sl} #{cur} = #{es};
        while (#{cur}.n > 0) {
        #{stop}  uint8_t #{b} = #{cur}.p[0];
          #{sl} #{rest} = (#{sl}){#{cur}.p + 1, #{cur}.n - 1};
          #{acc} = #{fold_cname(step)}(#{call});
          #{cur} = #{rest};
        }
        """

        {:ok, {squash([cpre, pz, ps, loop]), acc, ret_lay, st}}
      end
    end
  end

  defp emit_ir0({:str, bin}, _env, st, _expect) when is_binary(bin) do
    if bin == "" do
      {:ok, {"", "#{g("str_empty")}()", :string, st}}
    else
      {name, st} = news(st)
      bytes = bin |> :binary.bin_to_list() |> Enum.map_join(", ", &Integer.to_string/1)
      pre = "static const uint8_t #{name}[] = {#{bytes}};"
      expr = "(#{g("str")}){#{name}, sizeof #{name}}"
      {:ok, {pre, expr, :string, st}}
    end
  end

  defp emit_ir0({:scat, a, b}, env, st, _expect) do
    with {:ok, {pa, ea, la, st}} <- emit_ir(a, env, st, str_ty()),
         {:ok, {pb, eb, lb, st}} <- emit_ir(b, env, st, str_ty()) do
      {:ok,
       {squash([pa, pb]), "#{g("str_cat")}(#{as_str(ea, la)}, #{as_str(eb, lb)})", :string, st}}
    end
  end

  defp emit_ir0({:slen, a}, env, st, _expect) do
    with {:ok, {pre, ex, lay, st}} <- emit_ir(a, env, st, str_ty()) do
      {:ok, {pre, "#{g("str_len")}(#{as_str(ex, lay)})", :nat, st}}
    end
  end

  defp emit_ir0({:f32, {:flit, bits}, []}, _env, st, _expect) when is_integer(bits) do
    hex = bits |> Integer.to_string(16) |> String.pad_leading(8, "0")
    {:ok, {"", "muro__f32_from_bits(0x#{hex}u)", :f32, st}}
  end

  defp emit_ir0({:f32, op, [a]}, env, st, _expect) when op in [:fneg, :frsqrt] do
    with {:ok, {pa, ea, la, st}} <- emit_ir(a, env, st, "float ") do
      ea = store_as(ea, la, "float ", st)
      helper = if op == :fneg, do: "muro__f32_neg", else: "muro__f32_rsqrt"
      {:ok, {pa, "#{helper}(#{ea})", :f32, st}}
    end
  end

  defp emit_ir0({:f32, op, [a, b]}, env, st, _expect)
       when op in [:fadd, :fsub, :fmul, :fdiv, :fmin, :fmax] do
    with {:ok, {pa, ea, la, st}} <- emit_ir(a, env, st, "float "),
         {:ok, {pb, eb, lb, st}} <- emit_ir(b, env, st, "float ") do
      ea = store_as(ea, la, "float ", st)
      eb = store_as(eb, lb, "float ", st)
      helper = c_f32_bin_helper(op)
      {:ok, {squash([pa, pb]), "#{helper}(#{ea}, #{eb})", :f32, st}}
    end
  end

  defp emit_ir0({:f32, op, [a, b]}, env, st, _expect) when op in [:flt, :fle] do
    with {:ok, {pa, ea, la, st}} <- emit_ir(a, env, st, "float "),
         {:ok, {pb, eb, lb, st}} <- emit_ir(b, env, st, "float ") do
      ea = store_as(ea, la, "float ", st)
      eb = store_as(eb, lb, "float ", st)
      sym = if op == :flt, do: "<", else: "<="
      {:ok, {squash([pa, pb]), "(uint8_t)((#{ea}) #{sym} (#{eb}))", :wbool, st}}
    end
  end

  defp emit_ir0({:f32, op, _}, _env, st, _expect) do
    {:error, Muro.Emit.F32Refuse.line(:c, {Map.get(st, :f32_def, "run"), op})}
  end

  defp emit_ir0({:gfold2, plan}, _env, st, _expect) do
    emit_gfold2_c(plan, st)
  end

  defp emit_ir0({:seq, a, b}, env, st, _expect) do
    with {:ok, {pa, ea, la, st}} <- emit_ir(a, env, st, str_ty()),
         {:ok, {pb, eb, lb, st}} <- emit_ir(b, env, st, str_ty()) do
      {:ok,
       {squash([pa, pb]), "#{g("str_eq")}(#{as_str(ea, la)}, #{as_str(eb, lb)})", :wbool, st}}
    end
  end

  defp emit_ir0({:with_buf, elem, len, init, bname, _grade, body}, env, st, expect) do
    if elem in [:u8, :u32, :u64, :i64] do
      emit_with_buf(elem, len, init, bname, body, env, st, expect)
    else
      {:error, "c:unsupported: Buf"}
    end
  end

  defp emit_ir0({:buf_set, buf, idx, val}, env, st, _expect) do
    with {:ok, ek, pb, eb, st} <- emit_buf_operand(buf, env, st),
         ety = ctype(ek, st.book, st.prefix),
         {:ok, {pi, ei, ilay, st}} <- emit_ir(idx, env, st, "uint64_t "),
         {:ok, ei} <- fit_ok(ei, ilay, "uint64_t ", st),
         {:ok, {pv, ev, vlay, st}} <- emit_ir(val, env, st, ety),
         {:ok, ev} <- fit_ok(ev, vlay, ety, st) do
      bty = ctype({:buf, ek}, st.book, st.prefix)
      {tb, st} = news(st)
      {ti, st} = news(st)
      {tv, st} = news(st)

      stmt =
        squash([
          pb,
          pi,
          pv,
          "#{bty}#{tb} = #{eb};",
          "uint64_t #{ti} = #{ei};",
          "#{ety}#{tv} = #{ev};",
          "if (#{ti} < #{tb}.n) { #{tb}.p[#{ti}] = #{tv}; }"
        ])

      {:ok, {stmt, tb, {:buf, ek}, st}}
    end
  end

  # An unfused pair would be a heap `muro__pair` holding a fat pointer.
  # `Muro.IR.Rep` already refuses that shape. This clause is the same
  # refusal if a term reaches the emitter anyway.
  defp emit_ir0({:buf_len, _}, _env, _st, _expect), do: {:error, "c:unboxed: buffer in a pair"}
  defp emit_ir0({:buf_get, _, _}, _env, _st, _expect), do: {:error, "c:unboxed: buffer in a pair"}

  defp emit_ir0({:buf_swap, _, _, _}, _env, _st, _expect),
    do: {:error, "c:unboxed: buffer in a pair"}

  defp emit_ir0(other, _env, _st, _expect), do: {:error, no_c(other)}

  defp no_c(tm) when is_tuple(tm), do: "c:unsupported: #{elem(tm, 0)} has no C lowering"
  defp no_c(tm) when is_atom(tm), do: "c:unsupported: #{tm} has no C lowering"
  defp no_c(_tm), do: "c:unsupported: term has no C lowering"

  # `swap` is a read of the old word followed by the write. `nil` for
  # both value parts is `bufGet`: the header is copied and nothing is stored.
  defp fuse_buf_read(a, b, ek, pb, eb, pi, ei, pv, ev, body, env, st, expect) do
    bty = ctype({:buf, ek}, st.book, st.prefix)
    oty = ctype({:opt, ek}, st.book, st.prefix)
    ety = ctype(ek, st.book, st.prefix)
    {tb, st} = news(st)
    {ti, st} = news(st)
    {tv, st} = if(ev == nil, do: {nil, st}, else: news(st))
    {ca, scope} = Name.bind(spell(a), st.scope)
    {cb, scope} = Name.bind(spell(b), scope)
    st = %{st | scope: scope}
    env1 = [{b, cb, {:buf, ek}}, {a, ca, {:opt, ek}} | env]

    with {:ok, {pre2, ex2, blay, st}} <- emit_ir(body, env1, st, expect) do
      write =
        if ev == nil do
          []
        else
          ["#{ety}#{tv} = #{ev};", "if (#{ti} < #{tb}.n) { #{tb}.p[#{ti}] = #{tv}; }"]
        end

      stmt =
        squash(
          [
            pb,
            pi,
            pv,
            "#{bty}#{tb} = #{eb};",
            "uint64_t #{ti} = #{ei};",
            "#{oty}#{ca};",
            "if (#{ti} < #{tb}.n) { #{ca}.tag = 1; #{ca}.val = #{tb}.p[#{ti}]; } else { #{ca}.tag = 0; #{ca}.val = 0; }"
          ] ++
            write ++
            [
              "#{bty}#{cb} = #{tb};",
              unused_binders([{a, ca}, {b, cb}], body),
              pre2
            ]
        )

      {:ok, {stmt, ex2, blay, st}}
    end
  end

  defp emit_with_buf(elem, len, init, bname, body, env, st, expect) do
    blay = {:buf, elem}
    bty = ctype(blay, st.book, st.prefix)
    ety = ctype(elem, st.book, st.prefix)
    cel = cty(elem)

    with {:ok, {plen, elen, llay, st}} <- emit_ir(len, env, st, "uint64_t "),
         {:ok, elen} <- fit_ok(elen, llay, "uint64_t ", st),
         {:ok, {pinit, einit, ilay, st}} <- emit_ir(init, env, st, ety),
         {:ok, einit} <- fit_ok(einit, ilay, ety, st) do
      {t_len, st} = news(st)
      {t_init, st} = news(st)
      {t_raw, st} = news(st)
      {t_k, st} = news(st)
      {bc, scope} = Name.bind(spell(bname), st.scope)
      st = %{st | scope: scope}
      env1 = [{bname, bc, blay} | env]
      rty = match_expect(expect, lay_of(body, env1, st), st)
      {t_res, st} = news(st)
      saved_slot_inst = Map.get(st, :slot_inst, %{})
      st = Map.put(st, :slot_inst, Map.delete(saved_slot_inst, bname))

      with {:ok, {pbody, ebody, out_lay, st}} <- emit_ir(body, env1, st, rty),
           {:ok, fitted} <- fit_ok(ebody, out_lay, rty, st) do
        void = if uses?(body, bname), do: "", else: "(void)#{bc};"
        empty = g("empty_buf_#{elem}")

        stmt =
          squash([
            plen,
            pinit,
            "uint64_t #{t_len} = #{elen};",
            "#{ety}#{t_init} = #{einit};",
            "#{cel} *#{t_raw} = 0;",
            "#{bty}#{bc} = {#{empty}, 0};",
            "if (#{t_len} > 0) {",
            "if (#{t_len} > (uint64_t)(SIZE_MAX / sizeof(#{cel}))) abort();",
            "#{t_raw} = (#{cel} *)#{g("ALLOC")}((size_t)#{t_len} * sizeof(#{cel}));",
            "if (#{t_raw} == 0) abort();",
            "for (size_t #{t_k} = 0; #{t_k} < (size_t)#{t_len}; #{t_k}++) { #{t_raw}[#{t_k}] = #{t_init}; }",
            "#{bc}.p = #{t_raw};",
            "#{bc}.n = (size_t)#{t_len};",
            "}",
            void,
            pbody,
            "#{String.trim(rty)} #{t_res} = #{fitted};",
            "if (#{t_raw} != 0) #{g("FREE")}(#{t_raw});"
          ])

        {:ok,
         {stmt, t_res, fitted_lay(out_lay, rty, st), Map.put(st, :slot_inst, saved_slot_inst)}}
      end
    end
  end

  defp emit_buf_operand(buf, env, st) do
    case lay_of(buf, env, st) do
      {:buf, ek} = lay when ek in [:u8, :u32, :u64, :i64] ->
        bty = ctype(lay, st.book, st.prefix)

        with {:ok, {pre, ex, elay, st}} <- emit_ir(buf, env, st, bty),
             {:ok, ex} <- fit_ok(ex, elay, bty, st) do
          {:ok, ek, pre, ex, st}
        end

      lay when lay in [:slot, :opaque] ->
        {:error, buf_slot_error()}

      _ ->
        {:error, "c:unboxed: buffer in a pair"}
    end
  end

  defp unused_binders(pairs, body) do
    pairs
    |> Enum.reject(fn {n, _} -> uses?(body, n) end)
    |> Enum.map_join("\n", fn {_n, c} -> "(void)#{c};" end)
  end

  # A nullary constructor of an enum-scalar type is the enumerator.
  # The function is still emitted for a host that calls it.
  defp enum_ctor_expr(dname, cname, fun, [], st) do
    if Rep.enum?(st.book, dname) do
      ctor_tag(dname, cname, st.prefix)
    else
      "#{fun}()"
    end
  end

  defp enum_ctor_expr(_dname, _cname, fun, exprs, _st) do
    "#{fun}(#{Enum.join(exprs, ", ")})"
  end

  defp emit_byte_loop({:loop, caps, octet, rest, acc, z, s, stop, body}, env, st, _expect) do
    {on, _, _} = octet
    {rn, _, _} = rest
    {an, alay, _} = acc
    cty = ctype(alay, st.book, st.prefix)
    cap_tys = Enum.map(caps, fn {_n, lay, _g, _tm} -> ctype(lay, st.book, st.prefix) end)

    with {:ok, {cpres, cexs, st}} <- emit_args(Enum.map(caps, &elem(&1, 3)), cap_tys, env, st),
         {:ok, {pz, ez, zlay, st}} <- emit_ir(z, env, st, cty),
         {:ok, ez} <- fit_ok(ez, zlay, cty, st),
         {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()) do
      {accv, st} = news(st)
      {cur, st} = news(st)
      sl = g("slice")

      {cap_decls, benv, st} =
        caps
        |> Enum.zip(Enum.zip(cap_tys, cexs))
        |> Enum.reduce({[], [], st}, fn {{n, lay, _g, _tm}, {ty, ex}}, {decls, benv, st} ->
          {local, st} = news(st)
          void = if uses?(body, n) or stop_uses?(stop, n), do: "", else: "(void)#{local};"
          {decls ++ ["#{ty}#{local} = #{ex};", void], [{n, local, lay} | benv], st}
        end)

      {bv, st} = news(st)
      {rv, st} = news(st)
      benv = [{an, accv, alay}, {rn, rv, :slice}, {on, bv, :u8} | benv]

      with {:ok, {stop_src, st}} <- loop_stop(stop, accv, alay, st),
           {:ok, {bpre, step, st}} <- loop_body(body, an, accv, benv, cty, st) do
        {skip, st} = inert_skip(body, on, an, cur, st)
        octet_decl = if uses?(body, on), do: "uint8_t #{bv} = #{cur}.p[0];", else: ""
        rest_decl = "#{sl} #{rv} = (#{sl}){#{cur}.p + 1, #{cur}.n - 1};"
        rest_void = if uses?(body, rn), do: "", else: "(void)#{rv};"

        inner =
          squash([
            stop_src,
            skip,
            octet_decl,
            rest_decl,
            rest_void,
            bpre,
            step,
            "#{cur} = #{rv};"
          ])

        loop =
          squash([
            "#{cty}#{accv} = #{ez};",
            "#{sl} #{cur} = #{es};",
            "while (#{cur}.n > 0) {",
            indent(inner, 2),
            "}"
          ])

        {:ok, {squash(cpres ++ cap_decls ++ [pz, ps, loop]), accv, alay, st}}
      end
    end
  end

  # A pair field, a stream seed, and an environment capture are
  # `muro__slot`. A `Nat` or a word is the integer. A pointer is packed
  # through `uintptr_t`. A value that is already a slot passes through.
  # A `Buf` and an unboxed struct are not pointers. `muro__slot_ptr`
  # takes `const void *`, so callers refuse those layouts before this
  # function sees them.
  defp slot_store(ex, :slot, _st), do: ex
  defp slot_store(ex, :string, _st), do: "#{g("slot_ptr")}(#{g("box_str")}(#{ex}))"
  defp slot_store(ex, :slice, _st), do: "#{g("slot_ptr")}(#{g("box_slice")}(#{ex}))"
  defp slot_store(ex, :nat, _st), do: "(#{g("slot")})(#{ex})"
  defp slot_store(ex, :f32, _st), do: "(#{g("slot")})muro__f32_to_bits(#{ex})"

  defp slot_store(ex, {:opt, pay}, _st),
    do: "#{g("slot_ptr")}(#{g("box_opt_" <> lay_tag(pay))}(#{ex}))"

  defp slot_store(ex, {:opt_none, wty}, _st),
    do: "#{g("slot_ptr")}(#{opt_box_fn_of_wty(wty)}(#{ex}))"

  defp slot_store(ex, lay, st) do
    cond do
      enum_or_atom_lay?(st.book, lay) ->
        "(#{g("slot")})(uintptr_t)(#{ex})"

      word_lay?(lay) ->
        "(#{g("slot")})(uint64_t)(#{ex})"

      true ->
        "#{g("slot_ptr")}(#{ex})"
    end
  end

  # A constructor argument or a function argument whose C type is
  # `void *` still packs a pointer. A pair slot is `slot_store`. Word
  # operands are emitted with expect `void *` and keep their natural
  # type, so this path must not turn a `Nat` into a pointer.
  defp store_as(ex, lay, ty, st) do
    cond do
      String.trim(ty) == g("slot") -> slot_store(ex, lay, st)
      String.trim(ty) == "void *" -> pack_void(ex, lay, st)
      true -> adapt(ex, lay, ty, st)
    end
  end

  defp pack_void(ex, :string, _st), do: "#{g("box_str")}(#{ex})"
  defp pack_void(ex, :slice, _st), do: "#{g("box_slice")}(#{ex})"
  defp pack_void(ex, :slot, _st), do: "#{g("slot_void")}(#{ex})"
  defp pack_void(ex, :f32, _st), do: "(void *)(uintptr_t)muro__f32_to_bits(#{ex})"
  defp pack_void(ex, :nat, _st), do: "(void *)(uintptr_t)(#{ex})"
  defp pack_void(ex, {:opt, pay}, _st), do: "#{g("box_opt_" <> lay_tag(pay))}(#{ex})"
  defp pack_void(ex, {:opt_none, wty}, _st), do: "#{opt_box_fn_of_wty(wty)}(#{ex})"

  defp pack_void(ex, lay, st) do
    cond do
      enum_or_atom_lay?(st.book, lay) ->
        "(void *)(uintptr_t)(#{ex})"

      word_lay?(lay) ->
        "(void *)(uintptr_t)(#{ex})"

      true ->
        ex
    end
  end

  defp opt_box_fn_of_wty(wty) when is_binary(wty) do
    tag = String.replace_prefix(wty, g("opt") <> "_", "")
    g("box_opt_" <> tag)
  end

  defp enum_or_atom_lay?(_book, {:data, "Atom"}), do: true
  defp enum_or_atom_lay?(_book, {:data, "Atom", _}), do: true
  defp enum_or_atom_lay?(book, lay), do: Rep.enum_lay?(book, lay)

  defp as_str(ex, :string), do: ex
  defp as_str(ex, :slot), do: "*(#{g("str")} *)#{g("slot_void")}(#{ex})"
  defp as_str(ex, _lay), do: "*(#{g("str")} *)(#{ex})"

  defp as_slice(ex, :slot), do: "*(#{g("slice")} *)#{g("slot_void")}(#{ex})"
  defp as_slice(ex, _lay), do: "*(#{g("slice")} *)(#{ex})"

  defp word_lay?(lay) when lay in [:u8, :u32, :u64, :i64, :wbool], do: true
  defp word_lay?(_), do: false

  # Unpack only. Packing into a slot is `slot_store`, at the store site,
  # so a var read does not pack twice. Expect `void *` means "keep the
  # natural type": word code relies on that.
  defp adapt(ex, lay, ty, st) do
    want = String.trim(ty)

    cond do
      want == "void *" ->
        ex

      want == g("str") and lay != :string ->
        as_str(ex, lay)

      want == g("slice") and lay != :slice ->
        as_slice(ex, lay)

      want == g("nat") and lay == :slot ->
        "(#{g("nat")})(#{ex})"

      want == g("nat") and lay == :opaque ->
        "(#{g("nat")})(uintptr_t)(#{ex})"

      want == g("atom") and not enum_or_atom_lay?(st.book, lay) ->
        "(#{want})(uintptr_t)(#{ex})"

      lay == :slot and String.ends_with?(want, "*") ->
        "(#{want})#{g("slot_void")}(#{ex})"

      lay == :slot and enum_scalar_ctype?(want, st) ->
        "(#{want})(uintptr_t)(#{ex})"

      lay == :slot and want in ["uint8_t", "uint32_t", "uint64_t", "int64_t"] ->
        slot_word(want, ex)

      lay == :opaque and want == "int64_t" ->
        "(int64_t)(uint64_t)(uintptr_t)(#{ex})"

      lay == :opaque and want in ["uint8_t", "uint32_t", "uint64_t"] ->
        "(#{want})(uintptr_t)(#{ex})"

      lay == :slot and want == "float" ->
        "muro__f32_from_bits((uint32_t)(#{ex}))"

      lay == :slot and String.starts_with?(want, g("opt") <> "_") and want != opt_name(:opaque) ->
        "*(#{want} *)#{g("slot_void")}(#{ex})"

      lay == :opaque and want == "float" ->
        "muro__f32_from_bits((uint32_t)(uintptr_t)(#{ex}))"

      String.starts_with?(want, g("opt") <> "_") and want != opt_name(:opaque) and
          not opt_lay?(lay) ->
        "*(#{want} *)(#{ex})"

      # A polymorphic field is `void *`. An all-nullary value packed in
      # that word is restored when the expected type is the enum.
      enum_scalar_ctype?(want, st) and not Rep.enum_lay?(st.book, lay) ->
        "(#{want})(uintptr_t)(#{ex})"

      true ->
        ex
    end
  end

  defp slot_word("int64_t", ex), do: "(int64_t)(uint64_t)(#{ex})"
  defp slot_word(want, ex), do: "(#{want})(#{ex})"

  defp fitted_lay(lay, ty, st) do
    want = String.trim(ty)

    cond do
      want == g("slot") ->
        :slot

      opt_placeholder_lay?(lay) and opt_ctype?(want) and want != opt_name(:opaque) ->
        {:opt_none, want}

      true ->
        adapted_lay(lay, ty, st)
    end
  end

  defp opt_placeholder_lay?({:opt, :opaque}), do: true
  defp opt_placeholder_lay?({:opt, inner}), do: opt_placeholder_lay?(inner)
  defp opt_placeholder_lay?(_), do: false

  defp adapted_lay(lay, ty, st) do
    want = String.trim(ty)

    cond do
      want == "void *" ->
        lay

      want == g("str") and lay != :string ->
        :string

      want == g("slice") and lay != :slice ->
        :slice

      want == g("nat") ->
        :nat

      want == g("atom") ->
        {:data, "Atom"}

      want == "float" ->
        :f32

      String.starts_with?(want, g("opt") <> "_") and want != opt_name(:opaque) and
          not opt_lay?(lay) ->
        opt_lay_of_ctype(want, st)

      enum_scalar_ctype?(want, st) and not Rep.enum_lay?(st.book, lay) ->
        enum_lay_of_ctype(want, st) || lay

      # `adapt` already unpacked this slot to a pointer or a word. Report
      # the unpacked layout so the caller does not unpack it again.
      lay == :slot and String.ends_with?(want, "*") ->
        :opaque

      lay in [:slot, :opaque] and want in ["uint8_t", "uint32_t", "uint64_t", "int64_t"] ->
        slot_word_lay(want)

      true ->
        lay
    end
  end

  defp slot_word_lay("uint8_t"), do: :u8
  defp slot_word_lay("uint32_t"), do: :u32
  defp slot_word_lay("uint64_t"), do: :u64
  defp slot_word_lay("int64_t"), do: :i64

  defp enum_lay_of_ctype(ty, st) do
    Enum.find_value(data_defs(st.book), fn d ->
      if Rep.enum_data?(d) and struct_name(d.name, st.prefix) == ty do
        {:data, d.name}
      end
    end)
  end

  defp opt_lay_of_ctype(ty, st) do
    base =
      Enum.find_value(
        [:f32, :u8, :u32, :u64, :i64, :wbool, :nat, :unit, :slice, :string, {:data, "Atom"}],
        fn p -> if opt_name(p) == ty, do: {:opt, p} end
      )

    base ||
      Enum.find_value(data_defs(st.book), fn d ->
        if opt_name({:data, d.name}) == ty, do: {:opt, {:data, d.name}}
      end) ||
      {:opt_none, ty}
  end

  defp bind_half_c(name, sname, field, lay, st) do
    lay = slot_lay(lay)
    "#{decl_ty(lay, st)}#{name} = #{load_slot("#{sname}->#{field}", lay, st)};"
  end

  defp letp_halves_ok(la, lb, st) do
    cond do
      buf_slot_lay?(la, st) or buf_slot_lay?(lb, st) ->
        {:error, "c:unboxed: buffer in a pair"}

      Rep.value_lay?(st.book, la) or Rep.value_lay?(st.book, lb) ->
        {:error, "c:unboxed: unboxed value in a pair"}

      poly_opt_lay?(la) or poly_opt_lay?(lb) ->
        {:error, "c:unsupported: Opt in a pair"}

      true ->
        :ok
    end
  end

  defp slot_lay(:opaque), do: :slot
  defp slot_lay(lay), do: lay

  defp decl_ty(:slot, _st), do: slot_ty()
  defp decl_ty(lay, st), do: ctype(lay, st.book, st.prefix)

  # Read a `muro__slot`. A `Nat` or a word is the bits. A pointer is
  # unpacked. An unknown half stays a slot so a later use can cast it.
  defp load_slot(src, :string, _st), do: "*(#{g("str")} *)#{g("slot_void")}(#{src})"
  defp load_slot(src, :slice, _st), do: "*(#{g("slice")} *)#{g("slot_void")}(#{src})"
  defp load_slot(src, :nat, _st), do: "(#{g("nat")})(#{src})"
  defp load_slot(src, :f32, _st), do: "muro__f32_from_bits((uint32_t)(#{src}))"
  defp load_slot(src, {:opt, pay}, _st), do: "*(#{opt_name(pay)} *)#{g("slot_void")}(#{src})"
  defp load_slot(src, :slot, _st), do: src

  defp load_slot(src, lay, st) do
    cond do
      enum_or_atom_lay?(st.book, lay) ->
        ty = String.trim(ctype(lay, st.book, st.prefix))
        "(#{ty})(uintptr_t)(#{src})"

      lay == :i64 ->
        "(int64_t)(uint64_t)(#{src})"

      word_lay?(lay) ->
        ty = String.trim(ctype(lay, st.book, st.prefix))
        "(#{ty})(#{src})"

      true ->
        ty = String.trim(ctype(lay, st.book, st.prefix))

        if String.ends_with?(ty, "*") do
          "(#{ty})#{g("slot_void")}(#{src})"
        else
          src
        end
    end
  end

  defp str_ty, do: g("str") <> " "

  defp cap_ref(ep, field, lay, st), do: load_slot("#{ep}->#{field}", slot_lay(lay), st)

  defp seed_load(seedp, lay, st), do: load_slot(seedp, slot_lay(lay), st)

  defp match_expect(expect, lay, st) do
    trimmed = String.trim(expect)

    cond do
      Map.get(st, :dest) != nil ->
        expect

      trimmed == "void *" and not poly_opt_lay?(lay) ->
        ty = ctype(lay, st.book, st.prefix)
        if String.trim(ty) == "void *", do: expect, else: ty

      trimmed == g("slot") and not opaque_lay?(lay) and not poly_opt_lay?(lay) ->
        ty = ctype(lay, st.book, st.prefix)
        if String.trim(ty) in ["void *", g("slot")], do: expect, else: ty

      true ->
        expect
    end
  end

  defp emit_args(args, types, env, st) do
    paired = Enum.zip(args, pad_types(types, length(args)))

    Enum.reduce_while(paired, {:ok, [], [], st}, fn {arg, ty}, {:ok, pres, exprs, st} ->
      case emit_ir(arg, env, st, ty) do
        {:ok, {pre, ex, lay, st}} ->
          case slot_guard(ty, lay, st) do
            {:error, msg} ->
              {:halt, {:error, msg}}

            :ok ->
              {:cont, {:ok, pres ++ [pre], exprs ++ [store_as(ex, lay, ty, st)], st}}
          end

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, pres, exprs, st} -> {:ok, {pres, exprs, st}}
      err -> err
    end
  end

  defp pad_types(types, n) do
    types ++ List.duplicate("void *", max(n - length(types), 0))
  end

  defp scrut_ty(:nat, _book, _prefix), do: nat_ty()
  defp scrut_ty(:atom, _book, _prefix), do: atom_ty()
  defp scrut_ty({:data, name}, book, prefix), do: ctype({:data, name}, book, prefix)
  defp scrut_ty(:wbool, book, prefix), do: ctype(:wbool, book, prefix)
  defp scrut_ty({:opt, pay}, book, prefix), do: ctype({:opt, pay}, book, prefix)
  defp scrut_ty(_, _book, _prefix), do: "void *"

  # A pointer or a scalar accepts 0. A struct does not: `muro__slice t = 0`
  # is a type error. `{0}` is the universal initializer, and a scalar
  # written that way trips -Wbraces-around-scalar under -Wall.
  # A string is a struct whose pointer must not be a bare 0. The empty
  # value is a complete initializer, and the match arms overwrite it.
  defp init_temp(expect, tname, st) do
    ty = String.trim(expect)

    cond do
      ty == g("str") ->
        "#{expect}#{tname} = #{g("str_empty")}();"

      String.ends_with?(ty, "*") ->
        "#{expect}#{tname} = 0;"

      ty in ["float", "uint8_t", "uint32_t", "uint64_t", "int64_t", "size_t", g("nat"), g("slot")] ->
        "#{expect}#{tname} = 0;"

      ty == String.trim(atom_ty()) ->
        "#{expect}#{tname} = 0;"

      enum_scalar_ctype?(ty, st) ->
        "#{expect}#{tname} = 0;"

      true ->
        "#{expect}#{tname} = {0};"
    end
  end

  defp emit_switch(:nat, pre, ex, [{:arm, "zero", [], z}, {:arm, "suc", [y], s}], env, st, expect) do
    {sname, st} = news(st)
    {tname, fresh, st} = slot(st)
    st = %{st | scope: st.base_scope}

    with {:ok, {zpre, zex, zlay, st}} <- emit_ir(z, env, st, expect),
         {:ok, zfit} <- fit_ok(zex, zlay, expect, st) do
      st = %{st | scope: st.base_scope}
      {yname, scope} = Name.bind(spell(y), st.scope)
      st = %{st | scope: scope}

      with {:ok, {spre, sex, slay, st}} <- emit_ir(s, [{y, yname, :nat} | env], st, expect),
           {:ok, sfit} <- fit_ok(sex, slay, expect, st) do
        yline = if uses?(s, y), do: "#{nat_ty()}#{yname} = #{sname} - 1;", else: ""

        stmt =
          squash([
            pre,
            slot_init(fresh, expect, tname, st),
            "{",
            "#{nat_ty()}#{sname} = #{ex};",
            "if (#{sname} == 0) {",
            zpre,
            assign(tname, zfit),
            "} else {",
            yline,
            spre,
            assign(tname, sfit),
            "}",
            "}"
          ])

        {:ok, {stmt, tname, st}}
      end
    end
  end

  defp emit_switch(:atom, pre, ex, arms, env, st, expect) do
    {sname, st} = news(st)
    {tname, fresh, st} = slot(st)

    with {:ok, {cases, st}} <- emit_atom_arms(arms, tname, env, st, expect) do
      stmt =
        squash([
          pre,
          slot_init(fresh, expect, tname, st),
          "{",
          "#{atom_ty()}#{sname} = #{ex};",
          "switch (#{sname}) {",
          cases,
          "default: {",
          "abort();",
          "}",
          "}",
          "}"
        ])

      {:ok, {stmt, tname, st}}
    end
  end

  defp emit_switch({:data, dname}, pre, ex, arms, env, st, expect) do
    case find_data(st.book, dname) do
      nil ->
        {:error, "c:unsupported: match on unknown data"}

      data ->
        if enum_if?(data, arms) do
          emit_enum_if(data, dname, pre, ex, arms, env, st, expect)
        else
          emit_data_switch(data, dname, pre, ex, arms, env, st, expect)
        end
    end
  end

  # WBool is the uint8_t word. 1 is wtrue. The test allocates nothing.
  defp emit_switch(
         :wbool,
         pre,
         ex,
         [{:arm, "wtrue", [], t}, {:arm, "wfalse", [], f}],
         env,
         st,
         expect
       ) do
    {sname, st} = news(st)
    {tname, fresh, st} = slot(st)
    st = %{st | scope: st.base_scope}

    with {:ok, {tpre, tex, tlay, st}} <- emit_ir(t, env, st, expect),
         {:ok, tfit} <- fit_ok(tex, tlay, expect, st) do
      st = %{st | scope: st.base_scope}

      with {:ok, {fpre, fex, flay, st}} <- emit_ir(f, env, st, expect),
           {:ok, ffit} <- fit_ok(fex, flay, expect, st) do
        stmt =
          squash([
            pre,
            slot_init(fresh, expect, tname, st),
            "{",
            "#{ctype(:wbool, st.book, st.prefix)}#{sname} = #{ex};",
            "if (#{sname}) {",
            tpre,
            assign(tname, tfit),
            "} else {",
            fpre,
            assign(tname, ffit),
            "}",
            "}"
          ])

        {:ok, {stmt, tname, st}}
      end
    end
  end

  # Opt is the by-value struct. tag 0 is wnone. The payload is `val`.
  defp emit_switch(
         {:opt, pay},
         pre,
         ex,
         [{:arm, "wsome", [y], s}, {:arm, "wnone", [], n}],
         env,
         st,
         expect
       ) do
    if opaque_opt_payload?({:opt, pay}) do
      {:error, "c:unsupported: Opt of polymorphic payload"}
    else
      {sname, st} = news(st)
      {tname, fresh, st} = slot(st)
      st = %{st | scope: st.base_scope}

      with {:ok, {npre, nex, nlay, st}} <- emit_ir(n, env, st, expect),
           {:ok, nfit} <- fit_ok(nex, nlay, expect, st) do
        st = %{st | scope: st.base_scope}
        saved_slot_inst = Map.get(st, :slot_inst, %{})

        {bind, env1, st} =
          if uses?(s, y) do
            {yname, scope} = Name.bind(spell(y), st.scope)
            st = %{st | scope: scope} |> Map.put(:slot_inst, Map.delete(saved_slot_inst, y))
            decl = "#{ctype(pay, st.book, st.prefix)}#{yname} = #{sname}.val;"
            {decl, [{y, yname, pay} | env], st}
          else
            {"", env, st}
          end

        with {:ok, {spre, sex, slay, st}} <- emit_ir(s, env1, st, expect),
             {:ok, sfit} <- fit_ok(sex, slay, expect, st) do
          stmt =
            squash([
              pre,
              slot_init(fresh, expect, tname, st),
              "{",
              "#{ctype({:opt, pay}, st.book, st.prefix)}#{sname} = #{ex};",
              "if (#{sname}.tag) {",
              bind,
              spre,
              assign(tname, sfit),
              "} else {",
              npre,
              assign(tname, nfit),
              "}",
              "}"
            ])

          {:ok, {stmt, tname, Map.put(st, :slot_inst, saved_slot_inst)}}
        end
      end
    end
  end

  defp emit_switch(_kind, _pre, _ex, _arms, _env, _st, _expect),
    do: {:error, "c:unsupported: match has no C lowering"}

  # All-nullary data is the tag itself. An unboxed struct is matched on
  # `.tag`. A boxed struct is matched on `->tag`.
  defp data_scrut(data, dname, sname, st) do
    tagf = g("field_tag")

    case Rep.kind(Rep.of_data(st.book, data)) do
      :enum -> {struct_name(dname, st.prefix) <> " ", sname, "->"}
      :value -> {struct_name(dname, st.prefix) <> " ", "#{sname}.#{tagf}", "."}
      :boxed -> {struct_ptr(dname, st.prefix), "#{sname}->#{tagf}", "->"}
    end
  end

  # Both tags are the whole type. An out-of-range tag aborts, the same
  # as the default of a wider enum. Bool stays true, then false.
  defp enum_if?(data, arms) do
    Rep.enum_data?(data) and length(data.ctors) == 2 and enum_arms?(data, arms)
  end

  defp enum_arms?(data, [{:arm, a, [], _}, {:arm, b, [], _}]) do
    Enum.map(data.ctors, & &1.name) == [a, b]
  end

  defp enum_arms?(_data, _arms), do: false

  defp emit_enum_if(data, dname, pre, ex, arms, env, st, expect) do
    {sname, st} = news(st)
    {tname, fresh, st} = slot(st)
    [c0, c1] = data.ctors
    [arm0, arm1] = arms
    tag0 = ctor_tag(dname, c0.name, st.prefix)
    tag1 = ctor_tag(dname, c1.name, st.prefix)
    ptr = struct_name(dname, st.prefix) <> " "

    with {:ok, {t0, st}} <- enum_if_arm(arm0, tname, env, st, expect),
         {:ok, {t1, st}} <- enum_if_arm(arm1, tname, env, st, expect) do
      stmt =
        squash([
          pre,
          slot_init(fresh, expect, tname, st),
          "{",
          "#{ptr}#{sname} = #{ex};",
          "if (#{sname} == #{tag0}) {",
          t0,
          "} else if (#{sname} == #{tag1}) {",
          t1,
          "} else {",
          "/* unreachable */",
          "abort();",
          "}",
          "}"
        ])

      {:ok, {stmt, tname, st}}
    end
  end

  defp enum_if_arm({:arm, _cname, [], body}, tname, env, st, expect) do
    st = %{st | scope: st.base_scope}

    with {:ok, {pre, ex, lay, st}} <- emit_ir(body, env, st, expect),
         {:ok, fitted} <- fit_ok(ex, lay, expect, st) do
      {:ok, {squash([pre, assign(tname, fitted)]), st}}
    end
  end

  defp emit_data_switch(data, dname, pre, ex, arms, env, st, expect) do
    {sname, st} = news(st)
    {tname, fresh, st} = slot(st)
    {ptr, switch_on, arrow} = data_scrut(data, dname, sname, st)

    with {:ok, {cases, st}} <-
           emit_data_arms(arms, data, sname, tname, arrow, env, st, expect) do
      stmt =
        squash([
          pre,
          slot_init(fresh, expect, tname, st),
          "{",
          "#{ptr}#{sname} = #{ex};",
          "switch (#{switch_on}) {",
          cases,
          "default: {",
          "/* unreachable */",
          "abort();",
          "}",
          "}",
          "}"
        ])

      {:ok, {stmt, tname, st}}
    end
  end

  defp emit_atom_arms(arms, tname, env, st, expect) do
    emit_arm_list(arms, st, fn {:arm, name, _bs, body}, st ->
      st = %{st | scope: st.base_scope}

      with {:ok, {pre, ex, lay, st}} <- emit_ir(body, env, st, expect),
           {:ok, fitted} <- fit_ok(ex, lay, expect, st) do
        text =
          squash([
            "case #{atom_c(name, st.nm)}: {",
            pre,
            assign(tname, fitted),
            "break;",
            "}"
          ])

        {:ok, {text, st}}
      end
    end)
  end

  defp emit_data_arms(arms, data, sname, tname, arrow, env, st, expect) do
    emit_arm_list(arms, st, fn arm, st ->
      data_arm(arm, data, sname, tname, arrow, env, st, expect)
    end)
  end

  defp emit_arm_list(arms, st, fun) do
    Enum.reduce_while(arms, {:ok, [], st}, fn arm, {:ok, acc, st} ->
      case fun.(arm, st) do
        {:ok, {text, st}} -> {:cont, {:ok, acc ++ [text], st}}
        {:error, _} = err -> {:halt, err}
      end
    end)
    |> case do
      {:ok, cases, st} -> {:ok, {Enum.join(cases, "\n"), st}}
      err -> err
    end
  end

  defp data_arm({:arm, cname, binders, body}, data, sname, tname, arrow, env, st, expect) do
    ctor = Enum.find(data.ctors, &(&1.name == cname))
    tag = Enum.find_index(data.ctors, &(&1.name == cname))
    fields = if ctor, do: live_fields(ctor, st.book, st.prefix), else: []

    if ctor == nil or tag == nil or length(fields) != length(binders) do
      {:error, "c:unsupported: match arm does not bind the constructor"}
    else
      case buf_slot_arm(data.name, cname, binders, fields, body, st) do
        {:error, _} = err ->
          err

        {:ok, inst} ->
          member = spell(cname)
          saved_slot_inst = Map.get(st, :slot_inst, %{})

          {decls, env1, scope, slot_inst1} =
            binders
            |> Enum.zip(fields)
            |> Enum.zip(pad_list(inst, length(binders)))
            |> Enum.reduce({[], env, st.base_scope, saved_slot_inst}, fn {{bname, {ty, lay, k}},
                                                                          ilay},
                                                                         {decls, env, scope,
                                                                          sinst} ->
              if uses?(body, bname) do
                {c, scope} = Name.bind(spell(bname), scope)
                decl = "#{ty}#{c} = #{sname}#{arrow}#{g("as")}.#{member}.#{g("f", k)};"

                sinst =
                  if slot_expect?(ty) and match?({:data, _, args} when is_list(args), ilay) do
                    Map.put(sinst, bname, ilay)
                  else
                    Map.delete(sinst, bname)
                  end

                {decls ++ [decl], [{bname, c, lay} | env], scope, sinst}
              else
                {decls, env, scope, Map.delete(sinst, bname)}
              end
            end)

          st = %{st | scope: scope} |> Map.put(:slot_inst, slot_inst1)

          with {:ok, {pre, ex, lay, st}} <- emit_ir(body, env1, st, expect),
               {:ok, fitted} <- fit_ok(ex, lay, expect, st) do
            text =
              squash([
                "case #{tag}: {",
                Enum.join(decls, "\n"),
                pre,
                assign(tname, fitted),
                "break;",
                "}"
              ])

            {:ok, {text, Map.put(st, :slot_inst, saved_slot_inst)}}
          end
      end
    end
  end

  # A polymorphic field is stored as `muro__slot`. The scrutinee may know
  # that field is a `Buf`, or an unboxed struct. Loading that value out
  # of the slot does not compile, so the arm is refused before the load
  # is printed. An unused binder is not loaded.
  defp buf_slot_arm(dname, cname, binders, fields, body, st) do
    case data_match_args(Map.get(st, :scrut_lay), dname) do
      nil ->
        {:ok, []}

      args ->
        inst =
          case Muro.IR.Check.ctor_field_lays_at(st.book, dname, cname, args) do
            lays when is_list(lays) -> lays
            _ -> []
          end

        err =
          binders
          |> Enum.zip(fields)
          |> Enum.zip(pad_list(inst, length(binders)))
          |> Enum.find_value(fn {{bname, {ty, _lay, _k}}, ilay} ->
            if uses?(body, bname) and slot_expect?(ty) do
              case slot_lay_error(ilay, st) do
                :ok -> nil
                {:error, _} = err -> err
              end
            end
          end)

        err || {:ok, inst}
    end
  end

  defp scrut_inst_lay({:var, name}, :slot, st) do
    Map.get(Map.get(st, :slot_inst, %{}), name, :slot)
  end

  defp scrut_inst_lay(_scrut, slay, _st), do: slay

  defp data_match_args({:data, name, args}, name) when is_list(args), do: args
  defp data_match_args(_, _), do: nil

  defp pad_list(items, n) when is_list(items),
    do: items ++ List.duplicate(nil, max(n - length(items), 0))

  defp restore_scrut(st, nil), do: Map.delete(st, :scrut_lay)
  defp restore_scrut(st, saved), do: Map.put(st, :scrut_lay, saved)

  defp live_fields(ctor, book, prefix) do
    all_specs = IR.spec_defs(book)

    ctor.type
    |> live_telescope(Rep.owner_param_env(book, ctor))
    |> Enum.with_index()
    |> Enum.map(fn {{a, _x, env}, k} ->
      lay = host_field_lay(a, book, env, all_specs)
      {ctype(lay, book, prefix), lay, k}
    end)
  end

  defp fetch_step(st, name) do
    case Map.fetch(st.steps_by_name, name) do
      {:ok, step} -> {:ok, step}
      :error -> {:error, "c:unsupported: stream step has no lowering"}
    end
  end

  defp ok_split(params, caps) do
    {cap_ps, rest} = Enum.split(params, length(caps))

    case rest do
      [] -> {:ok, {nil, cap_ps}}
      [seed] -> {:ok, {seed, cap_ps}}
      _ -> {:error, "c:unsupported: stream step has more than one seed"}
    end
  end

  defp step_id("step" <> n), do: String.to_integer(n)

  defp seed_domain(nil, lay), do: lay
  defp seed_domain(p, _lay), do: Muro.IR.param_lay(p)

  # A capture field shares the struct, not the parameter namespace. Claim
  # it against the file, so a field stays `n` when the arm parameter is `n`.
  defp capture_slots(caps, cap_ps, file_scope) do
    lays = Enum.map(cap_ps, &Muro.IR.param_lay/1)

    {slots, _} =
      caps
      |> Enum.zip(lays)
      |> Enum.map_reduce(file_scope, fn {{name, tm}, lay}, scope ->
        {field, scope} = Name.bind(spell(name), scope)
        {{name, field, tm, lay}, scope}
      end)

    slots
  end

  defp emit_outers(slots, env, st) do
    Enum.reduce_while(slots, {:ok, [], [], st}, fn {_n, _f, tm, _lay}, {:ok, pres, exprs, st} ->
      case emit_ir(tm, env, st, "void *") do
        {:ok, {pre, ex, lay, st}} ->
          case slot_lay_error(lay, st) do
            :ok ->
              {:cont, {:ok, pres ++ [pre], exprs ++ [slot_store(ex, lay, st)], st}}

            {:error, _} = err ->
              {:halt, err}
          end

        {:error, _} = err ->
          {:halt, err}
      end
    end)
    |> case do
      {:ok, pres, exprs, st} -> {:ok, {squash(pres), exprs, st}}
      err -> err
    end
  end

  defp alloc_env([], _outers, _id, st), do: {nil, "", "0", st}

  defp alloc_env(slots, outers, id, st) do
    env_ty = g("env", id)
    var = g("ep", id)

    fields =
      Enum.map_join(slots, "\n", fn {_n, field, _tm, _lay} -> "  #{slot_ty()}#{field};" end)

    typedef = "typedef struct {\n#{fields}\n} #{env_ty};"

    assigns =
      Enum.map_join(Enum.zip(slots, outers), "\n", fn {{_n, field, _tm, _lay}, outer} ->
        "#{var}->#{field} = #{outer};"
      end)

    pre =
      "#{env_ty} *#{var} = #{g("ALLOC")}(sizeof *#{var});\nif (#{var} == 0) abort();\n#{assigns}"

    {env_ty, pre, var, %{st | envs: st.envs ++ [typedef]}}
  end

  defp emit_step_fun(step, slots, seed_p, id, env_ty, st) do
    ep = g("ep")
    envp = g("envp")
    seedp = g("seedp")
    saved_base = st.base_scope

    cap_env =
      Enum.reduce(Enum.reverse(slots), [], fn {name, field, _tm, lay}, env ->
        lay = slot_lay(lay)
        [{name, cap_ref(ep, field, lay, st), lay} | env]
      end)

    visible =
      [ep, envp, seedp | Enum.map(slots, &elem(&1, 1))]
      |> Enum.reduce(st.file_scope, &Name.see(&2, &1))

    {seed_line, env, step_base} =
      case seed_p do
        nil ->
          {"  (void)#{seedp};", cap_env, visible}

        seed ->
          sname = Muro.IR.param_name(seed)
          slay = slot_lay(Muro.IR.param_lay(seed))
          # An unfold binder the body never reads stays out of the step.
          # The parameter is still named; a dead local is -Wunused-variable.
          if uses?(step.body, sname) do
            {local, visible} = Name.bind(spell(sname), visible)
            line = "  #{decl_ty(slay, st)}#{local} = #{seed_load(seedp, slay, st)};"
            {line, [{sname, local, slay} | cap_env], visible}
          else
            {"  (void)#{seedp};", cap_env, visible}
          end
      end

    env_line =
      if slots == [] do
        "  (void)#{envp};"
      else
        "  #{env_ty} *#{ep} = #{envp};"
      end

    saved_dest = Map.get(st, :dest)
    st = %{st | scope: step_base, base_scope: step_base, dest: nil}

    with {:ok, {pre, expr, lay, st}} <- emit_ir(step.body, env, st, pair_ptr()),
         {:ok, expr} <- fit_ok(expr, lay, pair_ptr(), st) do
      st = %{st | base_scope: saved_base, scope: saved_base, dest: saved_dest}
      {:ok, {step_text(id, env_line <> "\n" <> seed_line, pre, expr), st}}
    end
  end

  defp step_text(id, bind, pre, expr) do
    ret =
      if pre == "" do
        "  return #{expr};"
      else
        indent(pre, 2) <> "\n  return #{expr};"
      end

    "static #{pair_ptr()}#{g("step", id)}(void *#{g("envp")}, #{slot_ty()}#{g("seedp")}) {\n" <>
      bind <> "\n" <> ret <> "\n}"
  end

  defp lay_of({:var, name}, env, _st) do
    case lookup(env, name) do
      {_c, lay} -> lay
      nil -> :opaque
    end
  end

  # The mark is `:erased`. A use keeps the opaque layout.
  defp lay_of({:let, name, :erased, _g, _val, body}, env, st) do
    lay_of(body, [{name, "", :opaque} | env], st)
  end

  defp lay_of({:let, name, lay, _g, _val, body}, env, st) do
    lay_of(body, [{name, "", lay} | env], st)
  end

  defp lay_of({:call, name, _}, _env, st), do: call_lay(st, name)
  defp lay_of({:inout, name, _}, _env, st), do: call_lay(st, name)

  defp lay_of({:bfold, step, _, z, _}, env, st),
    do: join_lay(fold_ret(st, step), lay_of(z, env, st))

  defp lay_of({:loop, _, _, _, {_, alay, _}, _, _, _, _}, _env, _st), do: alay
  defp lay_of({:gfold2, _}, _env, _st), do: {:data, "Vec"}
  defp lay_of({:con, d, _, _}, _env, _st), do: {:data, d}
  defp lay_of(:ze, _env, _st), do: :nat
  defp lay_of({:su, _}, _env, _st), do: :nat
  defp lay_of({:nat, n}, _env, _st) when is_integer(n) and n >= 0, do: :nat
  defp lay_of(:tt, _env, _st), do: :unit

  defp lay_of({:pair, a, b}, env, st), do: {:pair, lay_of(a, env, st), lay_of(b, env, st)}

  defp lay_of({:letp, a, b, e, body}, env, st) do
    {la, lb} = pair_halves(lay_of(e, env, st))
    lay_of(body, [{b, "", lb}, {a, "", la} | env], st)
  end

  defp lay_of({:uncons, e}, env, st), do: uncons_lay(lay_of(e, env, st))
  defp lay_of(:abort, _env, _st), do: :opaque

  defp lay_of({:stream, seed, caps, step_name}, env, st) do
    case Map.get(st.steps_by_name, step_name) do
      %{params: params} ->
        case ok_split(params, caps) do
          {:ok, {nil, _}} -> {:stream, lay_of(seed, env, st)}
          {:ok, {{_n, lay, _g}, _}} -> {:stream, lay}
          _ -> {:stream, lay_of(seed, env, st)}
        end

      _ ->
        {:stream, lay_of(seed, env, st)}
    end
  end

  # These forms carry their layout on the term. A match on sliceGet is
  # Opt U8, and a match on bytesEq or eqi is WBool. Reconstructing that
  # here is what the switch uses for the scrutinee type.
  defp lay_of({:bget, _, _}, _env, _st), do: {:opt, :u8}
  defp lay_of({:beq, _, _}, _env, _st), do: :wbool
  defp lay_of({:byt, _}, _env, _st), do: :slice
  defp lay_of({:bcat, _, _}, _env, _st), do: :slice
  defp lay_of({:blen, _}, _env, _st), do: :u64
  defp lay_of({:bsub, _, _, _}, _env, _st), do: :slice
  defp lay_of({:btil, _, _}, _env, _st), do: :slice
  defp lay_of({:baft, _, _}, _env, _st), do: :slice
  defp lay_of({:str, _}, _env, _st), do: :string
  defp lay_of({:scat, _, _}, _env, _st), do: :string
  defp lay_of({:slen, _}, _env, _st), do: :nat
  defp lay_of({:seq, _, _}, _env, _st), do: :wbool
  defp lay_of({:sbytes, _}, _env, _st), do: :slice
  defp lay_of({:wrd, k, op, _}, _env, _st), do: wrd_lay(k, op)
  defp lay_of({:f32, op, _}, _env, _st) when op in [:flt, :fle], do: :wbool
  defp lay_of({:f32, _, _}, _env, _st), do: :f32

  defp lay_of({:with_buf, elem, _, _, bname, _, body}, env, st) do
    lay_of(body, [{bname, "", {:buf, elem}} | env], st)
  end

  defp lay_of({:buf_len, b}, env, st), do: {:pair, :u64, lay_of(b, env, st)}

  defp lay_of({:buf_get, b, _}, env, st) do
    case lay_of(b, env, st) do
      {:buf, ek} -> {:pair, {:opt, ek}, {:buf, ek}}
      _ -> {:pair, {:opt, :opaque}, :opaque}
    end
  end

  defp lay_of({:buf_set, b, _, _}, env, st), do: lay_of(b, env, st)

  defp lay_of({:buf_swap, b, _, _}, env, st) do
    case lay_of(b, env, st) do
      {:buf, ek} -> {:pair, {:opt, ek}, {:buf, ek}}
      _ -> {:pair, {:opt, :opaque}, :opaque}
    end
  end

  defp lay_of({:match, scrut, arms}, env, st) do
    case match_kind(lay_of(scrut, env, st), arms, st.book) do
      :nat -> nat_result(arms, env, st)
      :atom -> arm_result(arms, env, st)
      :wbool -> arm_result(arms, env, st)
      {:opt, pay} -> opt_result(pay, arms, env, st)
      {:data, dname} -> data_result(dname, arms, env, st)
      :unknown -> :opaque
    end
  end

  defp lay_of(_, _env, _st), do: :opaque

  defp wrd_lay(_k, op) when op in [true, false, :eq, :lt, :le], do: :wbool
  defp wrd_lay(_k, :none), do: {:opt, :opaque}
  defp wrd_lay(k, :some), do: {:opt, k}
  defp wrd_lay(_k, :ton), do: :nat
  defp wrd_lay(k, {:lit, _, _}), do: k
  defp wrd_lay(k, {:of, _}), do: k
  defp wrd_lay(k, {:cast, _}), do: k
  defp wrd_lay(k, op) when op in [:add, :sub, :mul, :and, :or, :xor, :not, :shl, :shr], do: k
  defp wrd_lay(k, op) when op in [:cadd, :csub, :cmul, :div, :rem], do: {:opt, k}
  defp wrd_lay(_, _), do: :opaque

  defp arm_result(arms, env, st) when is_list(arms) do
    arms
    |> Enum.map(fn {:arm, _, _, body} -> lay_of(body, env, st) end)
    |> join_lays()
  end

  defp arm_result(_, _env, _st), do: :opaque

  defp nat_result(arms, env, st) when is_list(arms) do
    arms
    |> Enum.map(fn
      {:arm, "suc", [y], body} -> lay_of(body, [{y, "", :nat} | env], st)
      {:arm, _, _, body} -> lay_of(body, env, st)
    end)
    |> join_lays()
  end

  defp nat_result(_, _env, _st), do: :opaque

  defp opt_result(pay, arms, env, st) when is_list(arms) do
    arms
    |> Enum.map(fn
      {:arm, "wsome", [y], body} -> lay_of(body, [{y, "", pay} | env], st)
      {:arm, _, _, body} -> lay_of(body, env, st)
    end)
    |> join_lays()
  end

  defp opt_result(_pay, _, _env, _st), do: :opaque

  defp data_result(dname, arms, env, st) when is_list(arms) do
    arms
    |> Enum.map(fn {:arm, cname, binders, body} ->
      env1 =
        binders
        |> Enum.zip(field_lays(st.book, dname, cname))
        |> Enum.reduce(env, fn {name, lay}, env -> [{name, "", lay} | env] end)

      lay_of(body, env1, st)
    end)
    |> join_lays()
  end

  defp data_result(_dname, _, _env, _st), do: :opaque

  defp join_lays([]), do: :opaque
  defp join_lays(lays), do: Enum.reduce(lays, &join_lay/2)

  defp join_lay(:opaque, b), do: b
  defp join_lay(a, :opaque), do: a
  defp join_lay(:slot, b), do: b
  defp join_lay(a, :slot), do: a
  defp join_lay({:opt, a}, {:opt, b}), do: {:opt, join_lay(a, b)}

  defp join_lay({:pair, a1, b1}, {:pair, a2, b2}),
    do: {:pair, join_lay(a1, a2), join_lay(b1, b2)}

  defp join_lay({:stream, a}, {:stream, b}), do: {:stream, join_lay(a, b)}
  defp join_lay({:data, n}, {:data, n, args}) when is_list(args), do: {:data, n, args}
  defp join_lay({:data, n, args}, {:data, n}) when is_list(args), do: {:data, n, args}

  defp join_lay({:data, n, as}, {:data, n, bs})
       when is_list(as) and is_list(bs) and length(as) == length(bs),
       do: {:data, n, Enum.zip_with(as, bs, &join_lay/2)}

  defp join_lay(a, a), do: a
  defp join_lay(_a, _b), do: :opaque

  defp field_lays(book, dname, cname) do
    data = find_data(book, dname)
    ctor = data && Enum.find(data.ctors, &(&1.name == cname))

    if ctor == nil do
      []
    else
      Rep.live_layouts(book, ctor)
    end
  end

  defp match_kind(:nat, _arms, _book), do: :nat
  defp match_kind(:wbool, _arms, _book), do: :wbool
  defp match_kind({:opt, pay}, _arms, _book), do: {:opt, pay}
  defp match_kind({:data, "Atom"}, _arms, _book), do: :atom
  defp match_kind({:data, "Atom", args}, _arms, _book) when is_list(args), do: :atom
  defp match_kind({:data, name}, _arms, _book), do: {:data, name}
  defp match_kind({:data, name, args}, _arms, _book) when is_list(args), do: {:data, name}
  defp match_kind(_lay, [{:arm, "zero", [], _}, {:arm, "suc", [_], _}], _book), do: :nat
  defp match_kind(_lay, [{:arm, "wtrue", [], _}, {:arm, "wfalse", [], _}], _book), do: :wbool

  defp match_kind(_lay, [{:arm, "wsome", [_], _}, {:arm, "wnone", [], _}], _book),
    do: {:opt, :opaque}

  defp match_kind(_lay, arms, book) do
    cond do
      atom_arms?(arms, book) -> :atom
      name = ctor_data(arms, book) -> {:data, name}
      true -> :unknown
    end
  end

  defp atom_arms?(arms, book) do
    atoms = Ast.atoms(book)

    atoms != [] and
      Enum.all?(arms, fn
        {:arm, name, [], _} -> name in atoms
        _ -> false
      end)
  end

  defp ctor_data([{:arm, cname, _, _} | _], book) do
    case data_of_ctor(book, cname) do
      %{name: name} -> name
      _ -> nil
    end
  end

  defp ctor_data(_, _), do: nil

  defp pair_halves({:pair, a, b}), do: {a, b}
  defp pair_halves(_), do: {:opaque, :opaque}

  defp uncons_lay({:stream, s}), do: {:pair, :opaque, {:stream, s}}
  defp uncons_lay(_), do: {:pair, :opaque, :opaque}

  defp call_lay(st, name) do
    case Map.get(st.funs, name) do
      %{ret: lay} -> lay
      _ -> :opaque
    end
  end

  defp live_ctypes(st, name) do
    case Map.get(st.funs, name) do
      %{params: params} ->
        Enum.map(params, fn p -> ctype(IR.param_lay(p), st.book, st.prefix) end)

      nil ->
        book = st.book

        cond do
          d = find_def(book, name) ->
            live_def_ctypes(d.type, book, st.prefix)

          c = find_ctor(book, name) ->
            host_field_tys(c.type, book, st.prefix, Rep.owner_param_env(book, c))

          true ->
            []
        end
    end
  end

  defp con_ctypes(st, cname) do
    case find_ctor(st.book, cname) do
      nil -> []
      ctor -> host_field_tys(ctor.type, st.book, st.prefix, Rep.owner_param_env(st.book, ctor))
    end
  end

  defp live_def_ctypes(ty, book, prefix) do
    all_specs = IR.spec_defs(book)

    ty
    |> live_telescope_norm(%{}, all_specs, book)
    |> Enum.map(fn {a, env} ->
      lay = Rep.type_layout(book, a, env, all_specs)

      lay =
        if lay == :opaque and def_type_param?(a, book, env, all_specs) do
          :slot
        else
          lay
        end

      ctype(lay, book, prefix)
    end)
  end

  defp live_telescope_norm(ty, env, all_specs, book) do
    case IR.whnf_spec(ty, env, all_specs, MapSet.new(), 4096, book) do
      {:head, {:pi, q, a, x, b}, head_env, [], _seen, _fuel} ->
        next_env = if is_binary(x) and x != "_", do: Map.put(head_env, x, :opaque), else: head_env

        if IR.erased_qty?(q) do
          live_telescope_norm(b, next_env, all_specs, book)
        else
          [{a, head_env} | live_telescope_norm(b, next_env, all_specs, book)]
        end

      _ ->
        []
    end
  end

  defp find_ctor(book, name) do
    Enum.find_value(book, fn
      %{kind: :data, ctors: cs} -> Enum.find(cs, &(&1.name == name))
      _ -> nil
    end)
  end

  defp find_def(book, name) do
    Enum.find(
      book,
      &(Map.get(&1, :kind, :def) not in [:data, :repr, :prefix] and Map.get(&1, :name) == name)
    )
  end

  defp find_data(book, name) when is_list(book) do
    Enum.find(book, &(Map.get(&1, :kind) == :data and &1.name == name))
  end

  defp find_data(_book, _name), do: nil

  defp data_of_ctor(book, name) do
    Enum.find(book, fn
      %{kind: :data, ctors: cs} -> Enum.any?(cs, &(&1.name == name))
      _ -> false
    end)
  end

  defp lookup(env, name) do
    Enum.find_value(env, fn
      {^name, c, lay} -> {c, lay}
      _ -> nil
    end)
  end

  # A loop's body and stop see only the loop's binders.
  defp uses?({:loop, caps, _o, _r, _a, z, s, _stop, _body}, name),
    do: uses?([Enum.map(caps, &elem(&1, 3)), z, s], name)

  defp uses?(t, name) when is_tuple(t) do
    t == {:var, name} or t |> Tuple.to_list() |> Enum.any?(&uses?(&1, name))
  end

  defp uses?(t, name) when is_list(t), do: Enum.any?(t, &uses?(&1, name))
  defp uses?(_, _), do: false

  defp news(st), do: {g("s", st.s), %{st | s: st.s + 1}}
  defp newt(st), do: {g("t", st.t), %{st | t: st.t + 1}}

  defp emit_word_args(args, env, st) do
    Enum.reduce_while(args, {:ok, {[], [], st}}, fn arg, {:ok, {pres, exprs, st}} ->
      case emit_ir(arg, env, st, "void *") do
        {:ok, {pre, ex, _lay, st}} -> {:cont, {:ok, {pres ++ [pre], exprs ++ [ex], st}}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp word_c(k, {:lit, k, n}, [], st, _expect) do
    {:ok, {"", c_word_lit(k, n), k, st}}
  end

  defp word_c(_k, true, [], st, _expect), do: {:ok, {"", "1", :wbool, st}}
  defp word_c(_k, false, [], st, _expect), do: {:ok, {"", "0", :wbool, st}}

  defp word_c(_k, :none, [], st, expect) do
    ty =
      if String.starts_with?(String.trim(expect), g("opt")) do
        String.trim(expect)
      else
        opt_name(:u8)
      end

    {tmp, st} = news(st)

    pre =
      cond do
        ty == opt_name(:string) ->
          "#{ty} #{tmp} = {.tag = 0, .val = #{g("str_empty")}()};"

        ty == opt_name(:slice) ->
          "#{ty} #{tmp} = {.tag = 0, .val = #{g("slice_empty")}()};"

        String.starts_with?(ty, g("opt_opt") <> "_") ->
          "#{ty} #{tmp} = {0};"

        true ->
          "#{ty} #{tmp};\n#{tmp}.tag = 0;\n#{tmp}.val = 0;"
      end

    {:ok, {pre, tmp, {:opt_none, ty}, st}}
  end

  # Every host `Nat` is already below 2^64, so `of` is the residue cast.
  # `toNat` of `I64` −1 is the same 64 bits, which is 2^64−1.
  defp word_c(k, {:of, k}, [nat], st, _expect) do
    {:ok, {"", of_nat_c(k, nat), k, st}}
  end

  defp word_c(_k, :ton, [x], st, _expect) do
    {:ok, {"", "(#{g("nat")})(uint64_t)(#{x})", :nat, st}}
  end

  defp word_c(k, op, [x, y], st, _expect) when op in [:add, :sub, :mul] do
    {:ok, {"", wrap_bin(op, k, x, y), k, st}}
  end

  defp word_c(k, op, [x, y], st, _expect) when op in [:and, :or, :xor] do
    {:ok, {"", bit_bin(op, k, x, y), k, st}}
  end

  defp word_c(k, :not, [x], st, _expect), do: {:ok, {"", bit_not(k, x), k, st}}

  defp word_c(k, op, [x, y], st, _expect) when op in [:eq, :lt, :le] do
    {:ok, {"", cmp_c(op, k, x, y), :wbool, st}}
  end

  defp word_c(k, op, [x, y], st, _expect) when op in [:cadd, :csub, :cmul] do
    checked_c(k, op, x, y, st)
  end

  defp word_c(k, op, [x, y], st, _expect) when op in [:div, :rem] do
    divrem_c(k, op, x, y, st)
  end

  defp word_c(k, op, [x, amt], st, _expect) when op in [:shl, :shr] do
    shift_c(k, op, x, amt, st)
  end

  defp word_c(k, {:cast, k}, [x], st, _expect), do: {:ok, {"", cast_c(k, x), k, st}}

  defp word_c(k, :some, [x], st, _expect) do
    {tmp, st} = news(st)
    name = opt_name(k)
    pre = "#{name} #{tmp};\n#{tmp}.tag = 1;\n#{tmp}.val = #{x};"
    {:ok, {pre, tmp, {:opt, k}, st}}
  end

  defp word_c(_k, _op, _args, _st, _expect),
    do: {:error, "c:unsupported: word operation has no C lowering"}

  defp of_nat_c(:u64, nat), do: "(uint64_t)(#{nat})"
  defp of_nat_c(:u32, nat), do: "(uint32_t)(#{nat})"
  defp of_nat_c(:u8, nat), do: "(uint8_t)(#{nat})"
  defp of_nat_c(:i64, nat), do: "(int64_t)(uint64_t)(#{nat})"

  defp cty(:u8), do: "uint8_t"
  defp cty(:u32), do: "uint32_t"
  defp cty(:u64), do: "uint64_t"
  defp cty(:i64), do: "int64_t"

  defp c_width(:u8), do: 8
  defp c_width(:u32), do: 32
  defp c_width(:u64), do: 64
  defp c_width(:i64), do: 64

  defp c_word_lit(:i64, n) do
    n = rem(n, 18_446_744_073_709_551_616)
    if n >= 9_223_372_036_854_775_808, do: "(int64_t)UINT64_C(#{n})", else: "#{n}LL"
  end

  defp c_word_lit(k, n) do
    mod =
      if k == :u8,
        do: 256,
        else: if(k == :u32, do: 4_294_967_296, else: 18_446_744_073_709_551_616)

    "(#{cty(k)})UINT64_C(#{rem(n, mod)})"
  end

  defp wrap_bin(:add, :i64, x, y), do: "(int64_t)((uint64_t)(#{x}) + (uint64_t)(#{y}))"
  defp wrap_bin(:sub, :i64, x, y), do: "(int64_t)((uint64_t)(#{x}) - (uint64_t)(#{y}))"
  defp wrap_bin(:mul, :i64, x, y), do: "(int64_t)((uint64_t)(#{x}) * (uint64_t)(#{y}))"
  defp wrap_bin(:add, :u64, x, y), do: "(uint64_t)((uint64_t)(#{x}) + (uint64_t)(#{y}))"
  defp wrap_bin(:sub, :u64, x, y), do: "(uint64_t)((uint64_t)(#{x}) - (uint64_t)(#{y}))"
  defp wrap_bin(:mul, :u64, x, y), do: "(uint64_t)((uint64_t)(#{x}) * (uint64_t)(#{y}))"
  defp wrap_bin(:add, :u32, x, y), do: "(uint32_t)((uint64_t)(#{x}) + (uint64_t)(#{y}))"
  defp wrap_bin(:sub, :u32, x, y), do: "(uint32_t)((uint64_t)(#{x}) - (uint64_t)(#{y}))"
  defp wrap_bin(:mul, :u32, x, y), do: "(uint32_t)((uint64_t)(#{x}) * (uint64_t)(#{y}))"
  defp wrap_bin(:add, :u8, x, y), do: "(uint8_t)((uint32_t)(#{x}) + (uint32_t)(#{y}))"
  defp wrap_bin(:sub, :u8, x, y), do: "(uint8_t)((uint32_t)(#{x}) - (uint32_t)(#{y}))"
  defp wrap_bin(:mul, :u8, x, y), do: "(uint8_t)((uint32_t)(#{x}) * (uint32_t)(#{y}))"

  defp bit_bin(op, :i64, x, y) do
    sym = bit_sym(op)
    "(int64_t)((uint64_t)(#{x}) #{sym} (uint64_t)(#{y}))"
  end

  defp bit_bin(op, k, x, y) do
    wide = if k == :u8, do: "uint32_t", else: cty(k)
    "(#{cty(k)})((#{wide})(#{x}) #{bit_sym(op)} (#{wide})(#{y}))"
  end

  defp bit_sym(:and), do: "&"
  defp bit_sym(:or), do: "|"
  defp bit_sym(:xor), do: "^"

  defp bit_not(:i64, x), do: "(int64_t)(~(uint64_t)(#{x}))"

  defp bit_not(k, x) do
    wide = if k == :u8, do: "uint32_t", else: cty(k)
    "(#{cty(k)})(~(#{wide})(#{x}))"
  end

  defp cmp_c(:eq, _k, x, y), do: "(uint8_t)((#{x}) == (#{y}))"
  defp cmp_c(:lt, _k, x, y), do: "(uint8_t)((#{x}) < (#{y}))"
  defp cmp_c(:le, _k, x, y), do: "(uint8_t)((#{x}) <= (#{y}))"

  defp checked_c(k, op, x, y, st) do
    {tmp, st} = news(st)
    {out, st} = news(st)
    name = opt_name(k)
    builtin = checked_builtin(op)

    pre = """
    #{cty(k)} #{tmp};
    #{name} #{out};
    if (#{builtin}(#{x}, #{y}, &#{tmp})) {
      #{out}.tag = 0;
      #{out}.val = 0;
    } else {
      #{out}.tag = 1;
      #{out}.val = #{tmp};
    }
    """

    {:ok, {pre, out, {:opt, k}, st}}
  end

  defp checked_builtin(:cadd), do: "__builtin_add_overflow"
  defp checked_builtin(:csub), do: "__builtin_sub_overflow"
  defp checked_builtin(:cmul), do: "__builtin_mul_overflow"

  # A constant I64 shift is an integer constant expression. `INT64_MIN / -1`
  # written that way is the overflow gcc rejects, including in the arm the
  # guard does not take. Binding the operands keeps `/` and `%` off that
  # constant expression. The guard is the same test.
  defp divrem_c(:i64, op, x, y, st) do
    {a, st} = news(st)
    {b, st} = news(st)
    {out, st} = news(st)
    name = opt_name(:i64)
    sym = if op == :div, do: "/", else: "%"

    pre = """
    int64_t #{a} = (#{x});
    int64_t #{b} = (#{y});
    #{name} #{out};
    if (#{div_guard(:i64, a, b)}) {
      #{out}.tag = 0;
      #{out}.val = 0;
    } else {
      #{out}.tag = 1;
      #{out}.val = #{a} #{sym} #{b};
    }
    """

    {:ok, {pre, out, {:opt, :i64}, st}}
  end

  defp divrem_c(k, op, x, y, st) do
    {out, st} = news(st)
    name = opt_name(k)
    sym = if op == :div, do: "/", else: "%"

    pre = """
    #{name} #{out};
    if (#{div_guard(k, x, y)}) {
      #{out}.tag = 0;
      #{out}.val = 0;
    } else {
      #{out}.tag = 1;
      #{out}.val = (#{x}) #{sym} (#{y});
    }
    """

    {:ok, {pre, out, {:opt, k}, st}}
  end

  defp div_guard(:i64, x, y) do
    "(#{y}) == 0 || ((uint64_t)(#{x}) == (UINT64_C(1) << 63) && (uint64_t)(#{y}) == UINT64_MAX)"
  end

  defp div_guard(_k, _x, y), do: "(#{y}) == 0"

  defp shift_c(k, op, x, amt, st) do
    {av, st} = news(st)
    {out, st} = news(st)
    w = c_width(k)

    pre = """
    #{g("nat")} #{av} = #{amt};
    #{cty(k)} #{out};
    if (#{av} >= #{w}u) {
      #{out} = #{shift_oob(k, op, x)};
    } else {
      #{out} = #{shift_in(k, op, x, "(unsigned)#{av}")};
    }
    """

    {:ok, {pre, out, k, st}}
  end

  defp shift_oob(k, :shl, _x), do: "(#{cty(k)})0"
  defp shift_oob(k, :shr, _x) when k != :i64, do: "(#{cty(k)})0"

  defp shift_oob(:i64, :shr, x) do
    "((uint64_t)(#{x}) >= (UINT64_C(1) << 63)) ? (int64_t)UINT64_MAX : 0"
  end

  defp shift_in(:u8, :shl, x, sh), do: "(uint8_t)((uint32_t)(#{x}) << #{sh})"
  defp shift_in(:u32, :shl, x, sh), do: "(uint32_t)((uint64_t)(#{x}) << #{sh})"
  defp shift_in(:u64, :shl, x, sh), do: "(uint64_t)((uint64_t)(#{x}) << #{sh})"
  defp shift_in(:i64, :shl, x, sh), do: "(int64_t)((uint64_t)(#{x}) << #{sh})"
  defp shift_in(:u8, :shr, x, sh), do: "(uint8_t)((uint32_t)(#{x}) >> #{sh})"
  defp shift_in(:u32, :shr, x, sh), do: "(uint32_t)((uint64_t)(#{x}) >> #{sh})"
  defp shift_in(:u64, :shr, x, sh), do: "(uint64_t)((#{x}) >> #{sh})"

  defp shift_in(:i64, :shr, x, sh) do
    "((#{sh}) == 0) ? (#{x}) : (int64_t)(((uint64_t)(#{x}) >> #{sh}) | (((uint64_t)(#{x}) >= (UINT64_C(1) << 63)) ? (~((UINT64_C(1) << (64u - #{sh})) - 1u)) : 0u))"
  end

  # A closed amount below the width is a host shift. The width test
  # stays for an open amount and for an amount at or above the width.
  # A constant I64 arithmetic shift is unsigned shifts and a sign mask.
  # The variable path above still tests the sign bit.
  defp const_word_shift(k, op, [x, amt])
       when op in [:shl, :shr] and k in [:u8, :u32, :u64, :i64] do
    case Muro.Word.nat_closed(amt) do
      {:ok, n} when is_integer(n) and n >= 0 ->
        if n < c_width(k), do: {:ok, x, n}, else: :no

      _ ->
        :no
    end
  end

  defp const_word_shift(_, _, _), do: :no

  defp shift_const_c(:i64, :shr, x, 0, st), do: {"", "(#{x})", st}

  defp shift_const_c(:i64, :shr, x, n, st) when is_integer(n) and n > 0 and n < 64 do
    fill = 64 - n
    {u, st} = news(st)
    pre = "uint64_t #{u} = (uint64_t)(#{x});\n"
    {pre, "(int64_t)((#{u} >> #{n}) | ((UINT64_C(0) - (#{u} >> 63)) << #{fill}))", st}
  end

  defp shift_const_c(k, op, x, n, st), do: {"", shift_in(k, op, x, Integer.to_string(n)), st}

  defp cast_c(:u8, x), do: "(uint8_t)(uint64_t)(#{x})"
  defp cast_c(:u32, x), do: "(uint32_t)(uint64_t)(#{x})"
  defp cast_c(:u64, x), do: "(uint64_t)(#{x})"
  defp cast_c(:i64, x), do: "(int64_t)(uint64_t)(#{x})"

  defp opt_typedefs(funs, book, bytes?, prefix) do
    extra = if bytes?, do: [{:opt, :u8}], else: []

    raw_lays =
      (funs ++ extra ++ data_field_opts(book))
      |> Enum.flat_map(fn
        fun when is_map(fun) ->
          [fun.ret | Enum.map(fun.params, &Muro.IR.param_lay/1)] ++ collect_opts(fun.body, [])

        lay ->
          [lay]
      end)

    check_payloads =
      raw_lays
      |> Enum.flat_map(&opt_validation_payloads/1)
      |> Enum.uniq()

    emit_payloads =
      raw_lays
      |> Enum.flat_map(&opt_emit_payloads/1)
      |> Enum.uniq()

    cond do
      Enum.any?(check_payloads, &Rep.value_opt_payload?(book, &1)) ->
        {:error, "c:unboxed: Opt of unboxed data"}

      Enum.any?(check_payloads, &buf_opt_payload?/1) ->
        {:error, "c:unboxed: Opt of buffer"}

      err = opaque_opt_fault(funs, book, emit_payloads) ->
        {:error, err}

      true ->
        case emit_opt_typedefs(emit_payloads, book, prefix) do
          {:ok, src} -> {:ok, src, emit_payloads}
          {:error, _} = err -> err
        end
    end
  end

  defp opaque_opt_payload?({:opt, p}), do: opaque_lay?(p)
  defp opaque_opt_payload?(_), do: false

  defp opaque_lay?(p) when p in [:opaque, :slot], do: true
  defp opaque_lay?({:opt, p}), do: opaque_lay?(p)
  defp opaque_lay?({:pair, a, b}), do: opaque_lay?(a) or opaque_lay?(b)
  defp opaque_lay?({:stream, a}), do: opaque_lay?(a)
  defp opaque_lay?(_), do: false

  defp opaque_opt_fault(funs, book, emit_payloads) do
    if Enum.any?(emit_payloads, &opaque_opt_payload?/1) do
      all_specs = IR.spec_defs(book)

      run_hit =
        Enum.find_value(funs, fn fun ->
          if Map.get(fun, :generated, false) do
            nil
          else
            d = find_def(book, fun.name)

            if d != nil and
                 (poly_opt_in_sig?(d.type, %{}, all_specs, book) or
                    poly_opt_in_term?(d.body, %{}, all_specs, book)) do
              "c:unsupported: run #{fun.name}: Opt of polymorphic payload"
            end
          end
        end)

      data_hit =
        run_hit ||
          Enum.find_value(data_defs(book), fn d ->
            param_env =
              for {_q, x, _a} <- Map.get(d, :params, []),
                  is_binary(x) and x != "_",
                  into: %{},
                  do: {x, :opaque}

            hit? =
              Enum.any?(d.ctors, fn ctor ->
                poly_opt_in_ctor?(ctor.type, param_env, all_specs, book)
              end)

            if hit?, do: "c:unsupported: type #{d.name}: Opt of polymorphic payload"
          end)

      data_hit
    else
      nil
    end
  end

  defp poly_opt_in_ctor?({:pi, q, a, x, b}, env, all_specs, book) do
    hit? =
      if Muro.Grade.kernel_qty(q) == :erased do
        false
      else
        book
        |> Rep.type_layout(a, env, all_specs)
        |> opt_emit_payloads()
        |> Enum.any?(&opaque_opt_payload?/1) and
          poly_opt_head?(a, env, all_specs, book)
      end

    hit? or poly_opt_in_ctor?(b, bind_opaque_env(env, x), all_specs, book)
  end

  defp poly_opt_in_ctor?(_ret, _env, _all_specs, _book), do: false

  defp poly_opt_in_sig?({:pi, q, a, x, b}, env, all_specs, book) do
    hit? =
      if Muro.Grade.kernel_qty(q) == :erased do
        false
      else
        poly_opt_head?(a, env, all_specs, book)
      end

    hit? or poly_opt_in_sig?(b, bind_opaque_env(env, x), all_specs, book)
  end

  defp poly_opt_in_sig?(ret, env, all_specs, book) do
    poly_opt_head?(ret, env, all_specs, book)
  end

  defp poly_opt_in_term?({:lam, q, dom, x, body}, env, all_specs, book) do
    hit? =
      if Muro.Grade.kernel_qty(q) == :erased do
        false
      else
        poly_opt_head?(dom, env, all_specs, book)
      end

    hit? or poly_opt_in_term?(body, bind_opaque_env(env, x), all_specs, book)
  end

  defp poly_opt_in_term?({:pi, q, a, x, b}, env, all_specs, book) do
    hit? =
      if Muro.Grade.kernel_qty(q) == :erased do
        false
      else
        poly_opt_head?(a, env, all_specs, book)
      end

    hit? or poly_opt_in_term?(b, bind_opaque_env(env, x), all_specs, book)
  end

  defp poly_opt_in_term?({tag, ty, z, f, s}, env, all_specs, book)
       when tag in [:bfold, :afold] do
    poly_opt_head?(ty, env, all_specs, book) or
      poly_opt_in_term?(z, env, all_specs, book) or
      poly_opt_in_term?(f, env, all_specs, book) or
      poly_opt_in_term?(s, env, all_specs, book)
  end

  defp poly_opt_in_term?({:withbuf, _elem_ty, len, init, res_ty, f}, env, all_specs, book) do
    poly_opt_head?(res_ty, env, all_specs, book) or
      poly_opt_in_term?(len, env, all_specs, book) or
      poly_opt_in_term?(init, env, all_specs, book) or
      poly_opt_in_term?(f, env, all_specs, book)
  end

  defp poly_opt_in_term?({:letp, e, a, b, body}, env, all_specs, book) do
    poly_opt_in_term?(e, env, all_specs, book) or
      poly_opt_in_term?(body, env |> bind_opaque_env(a) |> bind_opaque_env(b), all_specs, book)
  end

  defp poly_opt_in_term?({:mnat, e, mx, mot, z, y, s}, env, all_specs, book) do
    poly_opt_in_term?(e, env, all_specs, book) or
      poly_opt_head?(mot, bind_opaque_env(env, mx), all_specs, book) or
      poly_opt_in_term?(z, env, all_specs, book) or
      poly_opt_in_term?(s, bind_opaque_env(env, y), all_specs, book)
  end

  defp poly_opt_in_term?({tag, e, mx, mot, bs}, env, all_specs, book)
       when tag in [:mdata, :mopt, :matom, :mwbool] and is_list(bs) do
    poly_opt_in_term?(e, env, all_specs, book) or
      poly_opt_head?(mot, bind_opaque_env(env, mx), all_specs, book) or
      Enum.any?(bs, fn
        {_c, names, body} when is_list(names) ->
          env1 = Enum.reduce(names, env, &bind_opaque_env(&2, &1))
          poly_opt_in_term?(body, env1, all_specs, book)

        {_n, body} ->
          poly_opt_in_term?(body, env, all_specs, book)

        other ->
          poly_opt_in_term?(other, env, all_specs, book)
      end)
  end

  defp poly_opt_in_term?({:memp, e, mx, mot}, env, all_specs, book) do
    poly_opt_in_term?(e, env, all_specs, book) or
      poly_opt_head?(mot, bind_opaque_env(env, mx), all_specs, book)
  end

  defp poly_opt_in_term?({:munit, e, mx, mot, u}, env, all_specs, book) do
    poly_opt_in_term?(e, env, all_specs, book) or
      poly_opt_head?(mot, bind_opaque_env(env, mx), all_specs, book) or
      poly_opt_in_term?(u, env, all_specs, book)
  end

  defp poly_opt_in_term?({:ann, e, ty}, env, all_specs, book) do
    poly_opt_head?(ty, env, all_specs, book) or poly_opt_in_term?(e, env, all_specs, book)
  end

  defp poly_opt_in_term?({:rwt, _, _, _, t}, env, all_specs, book),
    do: poly_opt_in_term?(t, env, all_specs, book)

  defp poly_opt_in_term?({:rwt, _, _, t}, env, all_specs, book),
    do: poly_opt_in_term?(t, env, all_specs, book)

  defp poly_opt_in_term?(t, env, all_specs, book) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&poly_opt_in_term?(&1, env, all_specs, book))
  end

  defp poly_opt_in_term?(t, env, all_specs, book) when is_list(t) do
    Enum.any?(t, &poly_opt_in_term?(&1, env, all_specs, book))
  end

  defp poly_opt_in_term?(_t, _env, _all_specs, _book), do: false

  defp poly_opt_head?({:ann, t, _}, env, all_specs, book),
    do: poly_opt_head?(t, env, all_specs, book)

  defp poly_opt_head?({:rwt, _, _, _, t}, env, all_specs, book),
    do: poly_opt_head?(t, env, all_specs, book)

  defp poly_opt_head?({:rwt, _, _, t}, env, all_specs, book),
    do: poly_opt_head?(t, env, all_specs, book)

  defp poly_opt_head?({:word, :opt, [pay]}, env, all_specs, book) do
    poly_opt_payload?(pay, env, all_specs, book, MapSet.new(), 512)
  end

  defp poly_opt_head?(t, env, all_specs, book) do
    case book
         |> Rep.type_layout(t, env, all_specs)
         |> opt_emit_payloads()
         |> Enum.any?(&opaque_opt_payload?/1) do
      true ->
        case IR.whnf_spec(t, env, all_specs, MapSet.new(), 512) do
          {:head, {:word, :opt, [pay]}, head_env, [], head_seen, rem} ->
            poly_opt_payload?(pay, head_env, all_specs, book, head_seen, rem)

          _ ->
            false
        end

      false ->
        false
    end
  end

  defp poly_opt_payload?(term, env, all_specs, book, seen, fuel) do
    case IR.whnf_spec(term, env, all_specs, seen, fuel) do
      :out_of_fuel ->
        true

      {:bound_opaque, _name, _args, _head_seen, _rem} ->
        true

      {:bound_lay, lay, [], _head_seen, _rem} ->
        opaque_lay?(lay)

      {:bound_lay, _lay, _args, _head_seen, _rem} ->
        true

      {:head, {:word, :opt, [a]}, head_env, [], head_seen, rem} ->
        poly_opt_payload?(a, head_env, all_specs, book, head_seen, rem)

      {:head, {:prod, a, b}, head_env, [], head_seen, rem} ->
        poly_opt_payload?(a, head_env, all_specs, book, head_seen, rem) or
          poly_opt_payload?(b, head_env, all_specs, book, head_seen, rem)

      {:head, {:stream, a}, head_env, [], head_seen, rem} ->
        poly_opt_payload?(a, head_env, all_specs, book, head_seen, rem)

      {:head, {:nu, x, {:prod, a, {:var, x}}}, head_env, [], head_seen, rem} ->
        poly_opt_payload?(a, drop_opaque_env(head_env, x), all_specs, book, head_seen, rem)

      {:head, head, _head_env, [], _head_seen, _rem}
      when head in [:nat, :unit, :atom, :bytes, :slice, :string, :i64, :f32ty, :empty] ->
        false

      {:head, {:word, _, _}, _head_env, [], _head_seen, _rem} ->
        false

      {:head, {:bufty, _}, _head_env, [], _head_seen, _rem} ->
        false

      {:free, name, _args, head_seen, _rem} when is_binary(name) ->
        cond do
          MapSet.member?(head_seen, name) -> true
          Enum.any?(data_defs(book), &(&1.name == name)) -> false
          true -> true
        end

      {:head, other, head_env, args, _head_seen, _rem} ->
        mentions_opaque_var?(other, head_env) or
          Enum.any?(args, fn {a, ae, _} -> mentions_opaque_var?(a, ae) end)
    end
  end

  defp bind_opaque_env(env, x) when is_binary(x) and x != "_", do: Map.put(env, x, :opaque)
  defp bind_opaque_env(env, _), do: env

  defp drop_opaque_env(env, x) when is_binary(x), do: Map.delete(env, x)
  defp drop_opaque_env(env, _), do: env

  defp mentions_opaque_var?(_term, env) when map_size(env) == 0, do: false

  defp mentions_opaque_var?({tag, name}, env) when tag in [:var, :def] and is_binary(name) do
    case Map.fetch(env, name) do
      {:ok, :opaque} -> true
      {:ok, {:val, vt, venv, _}} -> mentions_opaque_var?(vt, venv)
      _ -> false
    end
  end

  defp mentions_opaque_var?({tag, _q, a, x, b}, env) when tag in [:pi, :lam] do
    mentions_opaque_var?(a, env) or mentions_opaque_var?(b, drop_opaque_env(env, x))
  end

  defp mentions_opaque_var?({:nu, x, b}, env),
    do: mentions_opaque_var?(b, drop_opaque_env(env, x))

  defp mentions_opaque_var?({:letp, e, a, b, body}, env) do
    mentions_opaque_var?(e, env) or
      mentions_opaque_var?(body, env |> drop_opaque_env(a) |> drop_opaque_env(b))
  end

  defp mentions_opaque_var?({:mnat, e, mx, mot, z, y, s}, env) do
    mentions_opaque_var?(e, env) or
      mentions_opaque_var?(mot, drop_opaque_env(env, mx)) or
      mentions_opaque_var?(z, env) or
      mentions_opaque_var?(s, drop_opaque_env(env, y))
  end

  defp mentions_opaque_var?({tag, e, mx, mot, bs}, env)
       when tag in [:mdata, :mopt, :matom, :mwbool] and is_list(bs) do
    mentions_opaque_var?(e, env) or
      mentions_opaque_var?(mot, drop_opaque_env(env, mx)) or
      Enum.any?(bs, fn
        {_c, names, body} when is_list(names) ->
          env1 = Enum.reduce(names, env, &drop_opaque_env(&2, &1))
          mentions_opaque_var?(body, env1)

        {_n, body} ->
          mentions_opaque_var?(body, env)

        other ->
          mentions_opaque_var?(other, env)
      end)
  end

  defp mentions_opaque_var?({:memp, e, mx, mot}, env),
    do: mentions_opaque_var?(e, env) or mentions_opaque_var?(mot, drop_opaque_env(env, mx))

  defp mentions_opaque_var?({:munit, e, mx, mot, u}, env) do
    mentions_opaque_var?(e, env) or
      mentions_opaque_var?(mot, drop_opaque_env(env, mx)) or
      mentions_opaque_var?(u, env)
  end

  defp mentions_opaque_var?(t, env) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&mentions_opaque_var?(&1, env))

  defp mentions_opaque_var?(t, env) when is_list(t),
    do: Enum.any?(t, &mentions_opaque_var?(&1, env))

  defp mentions_opaque_var?(_t, _env), do: false

  # Deduplicate option structs by emitted C type name while verifying that
  # colliding payloads produce the exact same typedef and that shared
  # header guards never collide across distinct C type names.
  defp emit_opt_typedefs(payloads, book, prefix) do
    payloads
    |> Enum.reduce_while({:ok, {%{}, %{}, []}}, fn {:opt, pay} = opt_lay,
                                                   {:ok, {by_name, by_guard, acc}} ->
      name = opt_name(pay)
      text = opt_typedef(opt_lay, book, prefix)
      guard = if opt_shared?(pay, prefix), do: opt_guard(pay), else: nil

      case Map.fetch(by_name, name) do
        {:ok, ^text} ->
          {:cont, {:ok, {by_name, by_guard, acc}}}

        {:ok, _other} ->
          {:halt, {:error, "c:unsupported: conflicting Opt typedef #{name}"}}

        :error ->
          case guard && Map.fetch(by_guard, guard) do
            {:ok, other_name} when other_name != name ->
              {:halt, {:error, "c:unsupported: conflicting Opt header guard #{guard}"}}

            _ ->
              by_name = Map.put(by_name, name, text)
              by_guard = if guard, do: Map.put(by_guard, guard, name), else: by_guard
              {:cont, {:ok, {by_name, by_guard, [text | acc]}}}
          end
      end
    end)
    |> case do
      {:ok, {_by_name, _by_guard, acc}} -> {:ok, acc |> Enum.reverse() |> Enum.join("\n")}
      {:error, _} = err -> err
    end
  end

  defp buf_opt_payload?({:opt, {:buf, _}}), do: true
  defp buf_opt_payload?({:opt, inner}), do: buf_opt_payload?(inner)
  defp buf_opt_payload?(_), do: false

  defp collect_opts(tm, acc) when is_tuple(tm) do
    acc =
      case carried_opt(tm) do
        nil -> acc
        lay -> [lay | acc]
      end

    Enum.reduce(Tuple.to_list(tm), acc, &collect_opts/2)
  end

  defp collect_opts(tm, acc) when is_list(tm), do: Enum.reduce(tm, acc, &collect_opts/2)
  defp collect_opts(_tm, acc), do: acc

  # A checked word, division, or wsome is Opt even when no binder mentions Opt.
  defp carried_opt({:opt, _} = lay), do: lay
  defp carried_opt({:bget, _, _}), do: {:opt, :u8}
  defp carried_opt({:aget, _, _}), do: {:opt, :u8}
  defp carried_opt({:wrd, k, :some, _}) when k != :opaque, do: {:opt, k}
  defp carried_opt({:wrd, k, op, _}) when op in [:div, :rem, :cadd, :csub, :cmul], do: {:opt, k}

  defp carried_opt({:with_buf, elem, _, _, _, _, _}) when elem in [:u8, :u32, :u64, :i64],
    do: {:opt, elem}

  defp carried_opt(_), do: nil

  # A field of Opt is that struct even when no run returns Opt.
  defp data_field_opts(book) do
    book
    |> data_defs()
    |> Enum.flat_map(fn d ->
      Enum.flat_map(d.ctors, &Rep.live_layouts(book, &1))
    end)
  end

  # Full recursive walk for validation so invalid Opt payloads nested under
  # Pair, Stream, or polymorphic Data arguments are always refused.
  defp opt_validation_payloads({:opt, p} = lay), do: opt_validation_payloads(p) ++ [lay]

  defp opt_validation_payloads({:pair, a, b}),
    do: opt_validation_payloads(a) ++ opt_validation_payloads(b)

  defp opt_validation_payloads({:stream, a}), do: opt_validation_payloads(a)

  defp opt_validation_payloads({:data, _, args}) when is_list(args),
    do: Enum.flat_map(args, &opt_validation_payloads/1)

  defp opt_validation_payloads(_), do: []

  # Collect Opt structs that generated C code actually references.
  # Pair and Stream slots box and unbox monomorphic Opt values; polymorphic
  # 3-tuple Data arguments do not emit unused Opt typedefs when no value of
  # that Opt type is constructed or matched.
  defp opt_emit_payloads({:opt, p} = lay), do: opt_emit_payloads(p) ++ [lay]
  defp opt_emit_payloads({:pair, a, b}), do: opt_emit_payloads(a) ++ opt_emit_payloads(b)
  defp opt_emit_payloads({:stream, a}), do: opt_emit_payloads(a)
  defp opt_emit_payloads({:buf, k}) when k in [:u8, :u32, :u64, :i64], do: [{:opt, k}]
  defp opt_emit_payloads(_), do: []

  # The option struct is printed before the data structs. A boxed
  # payload is a pointer, so the later struct completes it. A by-value
  # payload would be that struct while it is still incomplete
  # (`Muro.IR.Rep.value_opt_payload?/2`).
  # A word, a nat, unit, a string, or a slice is the same struct in every
  # book, so the guard lets two headers share it. An option that names
  # book data stays unguarded: two headers naming the same data type are
  # a redefinition rather than a silent mismatch, and distinct data names
  # that differ only in case never share a guard.
  defp opt_typedef({:opt, pay}, book, prefix) do
    name = opt_name(pay)

    body = """
    typedef struct #{name} #{name};
    struct #{name} { uint8_t tag; #{ctype(pay, book, prefix)}val; };
    """

    text =
      if opt_shared?(pay, prefix) do
        guard = opt_guard(pay)

        """
        #ifndef #{guard}
        #define #{guard}
        #{String.trim(body)}
        #endif
        """
      else
        body
      end

    text |> String.trim()
  end

  defp opt_shared?(pay, _prefix), do: not opt_names_data?(pay)

  defp opt_names_data?({:data, _}), do: true
  defp opt_names_data?({:data, _, _}), do: true
  defp opt_names_data?({:var, _}), do: true
  defp opt_names_data?({:def, _}), do: true
  defp opt_names_data?({:app, f, _}), do: opt_names_data?(f)
  defp opt_names_data?({:opt, inner}), do: opt_names_data?(inner)
  defp opt_names_data?({:pair, a, b}), do: opt_names_data?(a) or opt_names_data?(b)
  defp opt_names_data?({:stream, a}), do: opt_names_data?(a)
  defp opt_names_data?(_), do: false

  defp opt_guard(pay), do: "MURO__OPT_" <> String.upcase(lay_tag(pay))

  defp opt_name(pay), do: g("opt_" <> lay_tag(pay))

  defp lay_tag(:u8), do: "u8"
  defp lay_tag(:u32), do: "u32"
  defp lay_tag(:u64), do: "u64"
  defp lay_tag(:i64), do: "i64"
  defp lay_tag(:f32), do: "f32"
  defp lay_tag(:nat), do: "nat"
  defp lay_tag(:wbool), do: "bool"
  defp lay_tag(:unit), do: "unit"
  defp lay_tag(:slice), do: "slice"
  defp lay_tag(:string), do: "str"
  defp lay_tag(:opaque), do: "opaque"
  defp lay_tag({:opt, p}), do: "opt_" <> lay_tag(p)
  defp lay_tag({:data, name}), do: "d_" <> Name.encode(to_string(name))
  defp lay_tag({:data, name, _args}), do: "d_" <> Name.encode(to_string(name))
  defp lay_tag({:pair, a, b}), do: "pair_#{lay_tag(a)}_#{lay_tag(b)}"
  defp lay_tag({:stream, a}), do: "stream_#{lay_tag(a)}"
  defp lay_tag({:buf, k}), do: "buf_#{k}"
  defp lay_tag(other), do: Name.encode(to_string(other))

  defp ctype(lay, book, prefix)

  defp ctype(:nat, _book, _prefix), do: nat_ty()
  defp ctype(:slot, _book, _prefix), do: slot_ty()
  defp ctype(:unit, _book, _prefix), do: unit_ptr()
  defp ctype({:stream, _}, _book, _prefix), do: stream_ptr()
  defp ctype({:data, "Atom"}, _book, _prefix), do: atom_ty()

  defp ctype({:data, name}, book, prefix) do
    cond do
      Rep.enum?(book, name) -> struct_val(name, prefix)
      Rep.unboxed?(book, name) -> struct_val(name, prefix)
      true -> struct_ptr(name, prefix)
    end
  end

  defp ctype({:data, name, args}, book, prefix) when is_list(args),
    do: ctype({:data, name}, book, prefix)

  defp ctype(:u8, _book, _prefix), do: "uint8_t "
  defp ctype(:u32, _book, _prefix), do: "uint32_t "
  defp ctype(:u64, _book, _prefix), do: "uint64_t "
  defp ctype(:i64, _book, _prefix), do: "int64_t "
  defp ctype(:f32, _book, _prefix), do: "float "
  defp ctype(:wbool, _book, _prefix), do: "uint8_t "
  defp ctype(:slice, _book, _prefix), do: g("slice") <> " "
  defp ctype(:string, _book, _prefix), do: str_ty()
  defp ctype({:opt, pay}, _book, _prefix), do: opt_name(pay) <> " "
  defp ctype({:opt_none, ty}, _book, _prefix) when is_binary(ty), do: ty <> " "
  defp ctype({:word, {:ty, :u8}, []}, book, prefix), do: ctype(:u8, book, prefix)
  defp ctype({:word, {:ty, :u32}, []}, book, prefix), do: ctype(:u32, book, prefix)
  defp ctype({:word, {:ty, :u64}, []}, book, prefix), do: ctype(:u64, book, prefix)
  defp ctype({:word, :bool, []}, book, prefix), do: ctype(:wbool, book, prefix)
  defp ctype({:word, {:optk, k}, []}, book, prefix), do: ctype({:opt, k}, book, prefix)

  defp ctype({:word, :opt, [a]}, book, prefix),
    do: ctype({:opt, Rep.type_layout(book, a)}, book, prefix)

  defp ctype({:buf, k}, _book, _prefix) when k in [:u8, :u32, :u64, :i64],
    do: g("buf_#{k}") <> " "

  defp ctype({:bufty, e}, book, prefix) do
    case Rep.type_layout(book, {:bufty, e}) do
      {:buf, k} -> ctype({:buf, k}, book, prefix)
      _ -> "void *"
    end
  end

  defp ctype(_, _book, _prefix), do: "void *"

  # The C type of one constructor field. The session builder passes
  # arguments of this type, so a polymorphic field is a `muro__slot`
  # on both sides.
  @doc false
  def field_ctype(ty, book, prefix, env \\ %{})
      when is_list(book) and is_binary(prefix) and is_map(env) do
    host_field_ty(ty, book, prefix, env, nil)
  end

  @doc false
  def ctor_field_ctypes(data, ctor, book, prefix)
      when is_map(data) and is_map(ctor) and is_list(book) and is_binary(prefix) do
    host_field_tys(ctor.type, book, prefix, Rep.data_param_env(data))
  end

  # Every constructor field's C type is derived from `host_field_lay/4`,
  # which delegates layout resolution to `Muro.IR.Rep.type_layout/4`
  # (sharing `Muro.IR`'s normalizer and lexical `env`). A polymorphic or
  # otherwise opaque field becomes `:slot` (`muro__slot`), except a `Nat`
  # spec alias which stays `muro__nat`.
  defp host_field_ty(a, book, prefix, env, all_specs) do
    ctype(host_field_lay(a, book, env, all_specs), book, prefix)
  end

  defp host_field_lay(a, book, env, all_specs) do
    case Rep.type_layout(book, a, env, all_specs) do
      :opaque -> :slot
      lay -> lay
    end
  end

  defp host_field_tys(ty, book, prefix, env0) do
    all_specs = IR.spec_defs(book)

    ty
    |> live_telescope(env0)
    |> Enum.map(fn {a, _x, env} -> host_field_ty(a, book, prefix, env, all_specs) end)
  end

  defp live_telescope(ty, env0) do
    {pis, _} = telescope(ty)

    {rev, _env} =
      Enum.reduce(pis, {[], env0}, fn {q, a, x}, {acc, env} ->
        acc = if q == :erased, do: acc, else: [{a, x, env} | acc]
        next_env = if is_binary(x) and x != "_", do: Map.put(env, x, :opaque), else: env
        {acc, next_env}
      end)

    Enum.reverse(rev)
  end

  defp def_type_param?(a, book, env, all_specs) do
    case IR.whnf_spec(a, env, all_specs, MapSet.new(), 4096, book) do
      {:bound_opaque, _name, _args, _seen, _fuel} ->
        true

      {:free, name, _args, seen, _fuel} ->
        not MapSet.member?(seen, name) and type_param_name?(book, name)

      _ ->
        false
    end
  end

  defp type_param_name?(book, name) do
    not Enum.any?(book, fn d ->
      Map.get(d, :name) == name and
        (Map.get(d, :kind) == :data or
           (Map.get(d, :mode) == :spec and Map.get(d, :type) == :typ))
    end)
  end

  defp struct_ptr(name, prefix), do: struct_name(name, prefix) <> " *"
  defp struct_val(name, prefix), do: struct_name(name, prefix) <> " "

  # `spell/1` is injective. A prefix, when the host asked for one, is
  # prepended and already includes the separator. Empty keeps the source
  # spelling an unprefixed book already emits.
  defp struct_name(name, prefix), do: data_struct(name, prefix)

  defp ename(st, name), do: Map.get(st.names, name, spell(name))

  defp squash(parts) do
    parts
    |> Enum.flat_map(fn
      nil -> []
      "" -> []
      s when is_binary(s) -> String.split(s, "\n")
    end)
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
  end

  defp indent(s, n) do
    pad = String.duplicate(" ", n)
    s |> String.split("\n") |> Enum.map_join("\n", &(pad <> &1))
  end

  defp header(book, sigs, stem, nm, opts, bytes?, strings?, kinds, atom?, stream?, prefix) do
    guard = guard(stem)

    parts = [
      "/* generated by muro — do not edit */",
      "#ifndef #{guard}",
      "#define #{guard}",
      "#include <stdint.h>",
      alloc_macro(kinds != []),
      prelude_guard(),
      if(bytes?, do: bytes_header(), else: ""),
      if(strings?, do: string_header(), else: ""),
      if(kinds != [], do: buf_header(kinds), else: ""),
      data_typedefs(book, prefix),
      if(atom?, do: atom_enum(book, nm), else: ""),
      if(stream?, do: stream_typedef(), else: ""),
      opts,
      data_bodies(book, prefix),
      word_enum(book, stem, prefix),
      prototypes(sigs),
      "#endif"
    ]

    join_parts(parts)
  end

  # `muro__nat`, `muro__slot`, and `muro__unit` are the same in every book.
  # One guard lets two headers share a translation unit.
  defp prelude_guard do
    """
    #ifndef MURO__PRELUDE
    #define MURO__PRELUDE
    #{nat_struct()}
    #{unit_struct()}
    #endif
    """
    |> String.trim()
  end

  defp source(
         book,
         runs,
         sigs,
         ir_funs,
         funs,
         extras,
         stem,
         nm,
         _opt_src,
         bytes?,
         strings?,
         f32?,
         stream_declared?,
         prefix
       ) do
    {funs, extras, helpers} = inline_hot(funs, extras, book, prefix)

    internals =
      sigs
      |> Enum.reject(& &1.export)
      |> Enum.map_join("\n", &"#{decl(&1)};")

    all_code = Enum.join(helpers ++ extras ++ funs, "\n")

    f32_block =
      if f32? do
        inc = if(bytes? or strings?, do: "", else: "#include <string.h>\n")
        inc <> f32_contract() <> "\n\n" <> f32_helpers()
      else
        ""
      end

    box_block = slot_box_helpers(all_code, book, prefix)

    parts = [
      "/* generated by muro — do not edit */",
      "#include \"#{stem}.h\"",
      "#include <stdlib.h>",
      if(bytes?, do: "#include <string.h>\n" <> bytes_helpers(), else: ""),
      find_helpers(Enum.join(funs ++ extras, "\n")),
      nat_helpers(),
      unit_helpers(),
      if(strings?, do: "#include <string.h>\n" <> string_helpers(bytes?), else: ""),
      f32_block,
      box_block,
      pair_helpers(runs),
      stream_helpers(runs, sigs, ir_funs, stream_declared?),
      data_ctors(book, nm, sigs, prefix),
      internals,
      Enum.join(helpers, "\n"),
      Enum.join(extras, "\n\n"),
      Enum.join(funs, "\n\n")
    ]

    join_parts(parts)
  end

  defp c_f32_bin_helper(:fadd), do: "muro__f32_add"
  defp c_f32_bin_helper(:fsub), do: "muro__f32_sub"
  defp c_f32_bin_helper(:fmul), do: "muro__f32_mul"
  defp c_f32_bin_helper(:fdiv), do: "muro__f32_div"
  defp c_f32_bin_helper(:fmin), do: "muro__f32_min"
  defp c_f32_bin_helper(:fmax), do: "muro__f32_max"

  defp f32_image?(funs, book) do
    Muro.Emit.Gfold2.any_in_funs?(funs) or
      Enum.any?(funs, fn fun ->
        f32_lay?(fun.ret) or Enum.any?(fun.params, fn p -> f32_lay?(Muro.IR.param_lay(p)) end) or
          ir_has_f32?(fun.body)
      end) or
      data_field_f32?(book)
  end

  defp f32_lay?(:f32), do: true
  defp f32_lay?({:opt, a}), do: f32_lay?(a)
  defp f32_lay?({:pair, a, b}), do: f32_lay?(a) or f32_lay?(b)
  defp f32_lay?({:stream, a}), do: f32_lay?(a)
  defp f32_lay?(_), do: false

  defp ir_has_f32?(:f32), do: true
  defp ir_has_f32?({:f32, _, _}), do: true
  defp ir_has_f32?({:wrd, :f32, _, _}), do: true
  defp ir_has_f32?({:gfold2, _}), do: true

  defp ir_has_f32?({:let, _, lay, _, val, body}),
    do: f32_lay?(lay) or ir_has_f32?(val) or ir_has_f32?(body)

  defp ir_has_f32?(tm) when is_tuple(tm), do: Enum.any?(Tuple.to_list(tm), &ir_has_f32?/1)
  defp ir_has_f32?(tm) when is_list(tm), do: Enum.any?(tm, &ir_has_f32?/1)
  defp ir_has_f32?(_), do: false

  defp data_field_f32?(book) do
    Enum.any?(data_defs(book), fn d ->
      env0 = Rep.data_param_env(d)

      Enum.any?(d.ctors, fn ctor ->
        Enum.any?(Rep.live_layouts(book, ctor, env0), &f32_lay?/1)
      end)
    end)
  end

  defp slot_box_helpers(code, _book, _prefix) do
    alloc = g("ALLOC")

    box_fn = fn box_name, ty ->
      """
      __attribute__((unused)) static #{ty} *#{box_name}(#{ty} muro__v) {
        #{ty} *muro__p = #{alloc}(sizeof *muro__p);
        if (muro__p == 0) abort();
        *muro__p = muro__v;
        return muro__p;
      }
      """
      |> String.trim()
    end

    slice_h =
      if String.contains?(code, g("box_slice") <> "(") do
        [box_fn.(g("box_slice"), g("slice"))]
      else
        []
      end

    opt_prefix = Regex.escape(g("box_opt") <> "_")

    opt_hs =
      Regex.scan(~r/\b#{opt_prefix}([A-Za-z0-9_]+)\(/, code)
      |> Enum.map(fn [_, tag] -> tag end)
      |> Enum.uniq()
      |> Enum.map(fn tag -> box_fn.(g("box_opt_" <> tag), g("opt_" <> tag)) end)

    Enum.join(slice_h ++ opt_hs, "\n\n")
  end

  defp f32_contract do
    """
    #if defined(__FAST_MATH__) || (defined(__FINITE_MATH_ONLY__) && __FINITE_MATH_ONLY__)
    #error "muro F32 requires IEEE-754 semantics; do not compile with -ffast-math"
    #endif
    #if defined(__clang__) || !defined(__GNUC__)
    #pragma STDC FP_CONTRACT OFF
    #elif defined(__GNUC__)
    #pragma GCC optimize("fp-contract=off")
    #endif
    """
    |> String.trim()
  end

  defp f32_helpers do
    """
    __attribute__((unused)) static uint32_t muro__f32_to_bits(float muro__a) {
      uint32_t muro__b;
      memcpy(&muro__b, &muro__a, sizeof muro__b);
      return muro__b;
    }

    __attribute__((unused)) static float muro__f32_from_bits(uint32_t muro__b) {
      float muro__a;
      memcpy(&muro__a, &muro__b, sizeof muro__a);
      return muro__a;
    }

    __attribute__((unused)) static float muro__f32_canon(float muro__a) {
      if ((muro__f32_to_bits(muro__a) & 0x7FFFFFFFu) > 0x7F800000u) {
        return muro__f32_from_bits(0x7FC00000u);
      }
      return muro__a;
    }

    __attribute__((unused)) static float muro__f32_neg(float muro__a) {
      return muro__f32_from_bits(muro__f32_to_bits(muro__a) ^ 0x80000000u);
    }

    __attribute__((unused)) static float muro__f32_add(float muro__a, float muro__b) {
      return muro__f32_canon(muro__a + muro__b);
    }

    __attribute__((unused)) static float muro__f32_sub(float muro__a, float muro__b) {
      return muro__f32_canon(muro__a - muro__b);
    }

    __attribute__((unused)) static float muro__f32_mul(float muro__a, float muro__b) {
      return muro__f32_canon(muro__a * muro__b);
    }

    __attribute__((unused)) static float muro__f32_div(float muro__a, float muro__b) {
      return muro__f32_canon(muro__a / muro__b);
    }

    __attribute__((unused)) static float muro__f32_min(float muro__a, float muro__b) {
      uint32_t muro__ab = muro__f32_to_bits(muro__a);
      uint32_t muro__bb = muro__f32_to_bits(muro__b);
      int muro__an = (muro__ab & 0x7FFFFFFFu) > 0x7F800000u;
      int muro__bn = (muro__bb & 0x7FFFFFFFu) > 0x7F800000u;
      if (muro__an && muro__bn) return muro__f32_from_bits(0x7FC00000u);
      if (muro__an) return muro__b;
      if (muro__bn) return muro__a;
      if (muro__a < muro__b) return muro__a;
      if (muro__b < muro__a) return muro__b;
      return ((muro__ab >> 31) == 1u) ? muro__a : muro__b;
    }

    __attribute__((unused)) static float muro__f32_max(float muro__a, float muro__b) {
      uint32_t muro__ab = muro__f32_to_bits(muro__a);
      uint32_t muro__bb = muro__f32_to_bits(muro__b);
      int muro__an = (muro__ab & 0x7FFFFFFFu) > 0x7F800000u;
      int muro__bn = (muro__bb & 0x7FFFFFFFu) > 0x7F800000u;
      if (muro__an && muro__bn) return muro__f32_from_bits(0x7FC00000u);
      if (muro__an) return muro__b;
      if (muro__bn) return muro__a;
      if (muro__a > muro__b) return muro__a;
      if (muro__b > muro__a) return muro__b;
      return ((muro__ab >> 31) == 0u) ? muro__a : muro__b;
    }

    __attribute__((unused)) static float muro__f32_rsqrt(float muro__a) {
      uint32_t muro__bits = muro__f32_to_bits(muro__a);
      uint32_t muro__mag = muro__bits & 0x7FFFFFFFu;
      if (muro__mag > 0x7F800000u) return muro__f32_from_bits(0x7FC00000u);
      if (muro__mag == 0u) {
        return muro__f32_from_bits(((muro__bits >> 31) == 1u) ? 0xFF800000u : 0x7F800000u);
      }
      if ((muro__bits >> 31) == 1u) return muro__f32_from_bits(0x7FC00000u);
      if (muro__mag == 0x7F800000u) return muro__f32_from_bits(0u);
      double muro__x = (double)muro__a;
      uint64_t muro__xb;
      memcpy(&muro__xb, &muro__x, sizeof muro__xb);
      int muro__exp = (int)((muro__xb >> 52) & 0x7FFu) - 1023;
      uint64_t muro__sig = (muro__xb & 0x000FFFFFFFFFFFFFULL) | 0x0010000000000000ULL;
      uint64_t muro__m;
      int muro__qexp;
      if ((muro__exp % 2) != 0) {
        muro__m = muro__sig << 1;
        muro__qexp = (muro__exp > 0) ? (muro__exp / 2) : ((muro__exp - 1) / 2);
      } else {
        muro__m = muro__sig;
        muro__qexp = muro__exp / 2;
      }
      uint64_t muro__q = 0ULL;
      uint64_t muro__rem = 0ULL;
      for (int muro__k = 53; muro__k >= 0; muro__k--) {
        uint64_t muro__pair = (muro__k >= 27) ? ((muro__m >> (2 * muro__k - 54)) & 3ULL) : 0ULL;
        muro__rem = (muro__rem << 2) | muro__pair;
        uint64_t muro__trial = (muro__q << 2) | 1ULL;
        if (muro__rem >= muro__trial) {
          muro__rem -= muro__trial;
          muro__q = (muro__q << 1) | 1ULL;
        } else {
          muro__q <<= 1;
        }
      }
      uint64_t muro__mant = muro__q >> 1;
      if ((muro__q & 1ULL) != 0ULL) {
        muro__mant += 1ULL;
      }
      if (muro__mant == (1ULL << 53)) {
        muro__mant >>= 1;
        muro__qexp += 1;
      }
      uint64_t muro__sb =
        ((uint64_t)(muro__qexp + 1023) << 52) | (muro__mant & 0x000FFFFFFFFFFFFFULL);
      double muro__s;
      memcpy(&muro__s, &muro__sb, sizeof muro__s);
      return muro__f32_canon((float)(1.0 / muro__s));
    }
    """
    |> String.trim()
  end

  defp emit_gfold2_c(plan, st) do
    bound = Map.fetch!(st, :fun_bound)

    param_vars =
      bound
      |> Enum.with_index()
      |> Map.new(fn {{_src, cname, _lay}, idx} -> {idx, cname} end)

    xs_c = Map.fetch!(param_vars, plan.xs_idx)
    ys_c = Map.fetch!(param_vars, plan.ys_idx)

    vec_s = Map.fetch!(st.nm.structs, "Vec")
    vnil_fn = Map.fetch!(st.nm.ctors, {"Vec", "vnil"})
    vcons_fn = Map.fetch!(st.nm.ctors, {"Vec", "vcons"})
    vcons_tag = ctor_tag("Vec", "vcons", st.prefix)
    tag_f = g("field_tag")
    as_f = g("as")
    vcons_m = spell("vcons")
    f1 = g("f", 1)
    f2 = g("f", 2)

    xi_v = c_gf_var(plan.xi_id, param_vars)
    yi_v = c_gf_var(plan.yi_id, param_vars)
    xj_v = c_gf_var(plan.xj_id, param_vars)
    yj_v = c_gf_var(plan.yj_id, param_vars)
    acc_v = c_gf_var(plan.acc_id, param_vars)

    {zero_stmts, zero_expr, tmp0} = c_gf_emit(plan.zero, param_vars, 0)
    {step_stmts, step_expr, _tmp1} = c_gf_emit(plan.step, param_vars, tmp0)

    zero_block =
      (zero_stmts ++ ["float #{acc_v} = #{zero_expr};"])
      |> Enum.map_join("\n", &("  " <> &1))

    step_block =
      (step_stmts ++ ["#{acc_v} = #{step_expr};"])
      |> Enum.map_join("\n", &("    " <> &1))

    nat_t = g("nat")
    same_vec? = plan.xs_idx == plan.ys_idx

    count_loop =
      if same_vec? do
        """
        #{nat_t} muro__n = 0;
        for (#{vec_s} *muro__cx = #{xs_c};
             muro__cx->#{tag_f} == #{vcons_tag};
             muro__cx = muro__cx->#{as_f}.#{vcons_m}.#{f2}) {
          muro__n++;
        }
        """
      else
        """
        #{nat_t} muro__n = 0;
        for (#{vec_s} *muro__cx = #{xs_c}, *muro__cy = #{ys_c};
             muro__cx->#{tag_f} == #{vcons_tag} && muro__cy->#{tag_f} == #{vcons_tag};
             muro__cx = muro__cx->#{as_f}.#{vcons_m}.#{f2},
             muro__cy = muro__cy->#{as_f}.#{vcons_m}.#{f2}) {
          muro__n++;
        }
        """
      end

    pre =
      """
      #{String.trim_trailing(count_loop)}
      #{vec_s} *muro__head = NULL;
      #{vec_s} **muro__tail = &muro__head;
      #{vec_s} *muro__rx = #{xs_c};
      #{vec_s} *muro__ry = #{ys_c};
      for (#{nat_t} muro__i = 0; muro__i < muro__n;
           muro__i++,
           muro__rx = muro__rx->#{as_f}.#{vcons_m}.#{f2},
           muro__ry = muro__ry->#{as_f}.#{vcons_m}.#{f2}) {
        float #{xi_v} = muro__f32_from_bits((uint32_t)(muro__rx->#{as_f}.#{vcons_m}.#{f1}));
        float #{yi_v} = muro__f32_from_bits((uint32_t)(muro__ry->#{as_f}.#{vcons_m}.#{f1}));
        (void)#{xi_v};
        (void)#{yi_v};
      #{zero_block}
        #{vec_s} *muro__jx = #{xs_c};
        #{vec_s} *muro__jy = #{ys_c};
        for (#{nat_t} muro__j = 0; muro__j < muro__n;
             muro__j++,
             muro__jx = muro__jx->#{as_f}.#{vcons_m}.#{f2},
             muro__jy = muro__jy->#{as_f}.#{vcons_m}.#{f2}) {
          float #{xj_v} = muro__f32_from_bits((uint32_t)(muro__jx->#{as_f}.#{vcons_m}.#{f1}));
          float #{yj_v} = muro__f32_from_bits((uint32_t)(muro__jy->#{as_f}.#{vcons_m}.#{f1}));
          (void)#{xj_v};
          (void)#{yj_v};
      #{step_block}
        }
        #{vec_s} *muro__node = #{vcons_fn}(muro__n - 1 - muro__i, (#{g("slot")})muro__f32_to_bits(#{acc_v}), NULL);
        *muro__tail = muro__node;
        muro__tail = &muro__node->#{as_f}.#{vcons_m}.#{f2};
      }
      *muro__tail = #{vnil_fn}();
      """
      |> String.trim_trailing()

    {:ok, {pre, "muro__head", {:data, "Vec"}, st}}
  end

  defp c_gf_var(id, pv) do
    case Map.fetch(pv, id) do
      {:ok, cname} -> cname
      :error -> "muro__gf_#{id}"
    end
  end

  defp c_gf_ty(:f32), do: "float"
  defp c_gf_ty(:wbool), do: "uint8_t"
  defp c_gf_ty(:u8), do: "uint8_t"
  defp c_gf_ty(:u32), do: "uint32_t"
  defp c_gf_ty(:u64), do: "uint64_t"
  defp c_gf_ty(:i64), do: "int64_t"

  defp c_gf_emit({:var, id, _ty}, pv, tmp), do: {[], c_gf_var(id, pv), tmp}

  defp c_gf_emit({:flit, bits}, _pv, tmp) do
    hex = bits |> Integer.to_string(16) |> String.pad_leading(8, "0")
    {[], "muro__f32_from_bits(0x#{hex}u)", tmp}
  end

  defp c_gf_emit({:fop1, op, a}, pv, tmp) do
    {sa, ea, tmp} = c_gf_emit(a, pv, tmp)
    fn_name = if op == :fneg, do: "muro__f32_neg", else: "muro__f32_rsqrt"
    {sa, "#{fn_name}(#{ea})", tmp}
  end

  defp c_gf_emit({:fop2, op, a, b}, pv, tmp) do
    {sa, ea, tmp} = c_gf_emit(a, pv, tmp)
    {sb, eb, tmp} = c_gf_emit(b, pv, tmp)

    fn_name =
      case op do
        :fadd -> "muro__f32_add"
        :fsub -> "muro__f32_sub"
        :fmul -> "muro__f32_mul"
        :fdiv -> "muro__f32_div"
        :fmin -> "muro__f32_min"
        :fmax -> "muro__f32_max"
      end

    {sa ++ sb, "#{fn_name}(#{ea}, #{eb})", tmp}
  end

  defp c_gf_emit({:fcmp, op, a, b}, pv, tmp) do
    {sa, ea, tmp} = c_gf_emit(a, pv, tmp)
    {sb, eb, tmp} = c_gf_emit(b, pv, tmp)
    sym = if op == :flt, do: "<", else: "<="
    {sa ++ sb, "(uint8_t)((#{ea}) #{sym} (#{eb}))", tmp}
  end

  defp c_gf_emit({:wbool, true}, _pv, tmp), do: {[], "(uint8_t)1", tmp}
  defp c_gf_emit({:wbool, false}, _pv, tmp), do: {[], "(uint8_t)0", tmp}
  defp c_gf_emit({:wlit, k, n}, _pv, tmp), do: {[], c_word_lit(k, n), tmp}

  defp c_gf_emit({:wop1, k, :not, a}, pv, tmp) do
    {sa, ea, tmp} = c_gf_emit(a, pv, tmp)
    {sa, bit_not(k, ea), tmp}
  end

  defp c_gf_emit({:wop2, k, op, a, b}, pv, tmp) when op in [:add, :sub, :mul] do
    {sa, ea, tmp} = c_gf_emit(a, pv, tmp)
    {sb, eb, tmp} = c_gf_emit(b, pv, tmp)
    {sa ++ sb, wrap_bin(op, k, ea, eb), tmp}
  end

  defp c_gf_emit({:wop2, k, op, a, b}, pv, tmp) when op in [:and, :or, :xor] do
    {sa, ea, tmp} = c_gf_emit(a, pv, tmp)
    {sb, eb, tmp} = c_gf_emit(b, pv, tmp)
    {sa ++ sb, bit_bin(op, k, ea, eb), tmp}
  end

  defp c_gf_emit({:wcmp, k, op, a, b}, pv, tmp) do
    {sa, ea, tmp} = c_gf_emit(a, pv, tmp)
    {sb, eb, tmp} = c_gf_emit(b, pv, tmp)

    case op do
      :eq ->
        {sa ++ sb, "(uint8_t)((#{ea}) == (#{eb}))", tmp}

      op when op in [:lt, :le] ->
        sym = if op == :lt, do: "<", else: "<="
        va = "muro__gfc_#{tmp}"
        vb = "muro__gfc_#{tmp + 1}"
        ty = cty(k)

        {sa ++ sb ++ ["#{ty} #{va} = #{ea};", "#{ty} #{vb} = #{eb};"],
         "(uint8_t)(#{va} #{sym} #{vb})", tmp + 2}
    end
  end

  defp c_gf_emit({:wshift, k, op, a, amt}, pv, tmp) do
    w = Muro.Emit.Gfold2.word_width(k)

    if amt >= w and not (op == :shr and k == :i64) do
      {[], "(#{cty(k)})0", tmp}
    else
      {sa, ea, tmp} = c_gf_emit(a, pv, tmp)

      cond do
        amt == 0 ->
          {sa, "(#{ea})", tmp}

        amt < w and k == :i64 and op == :shr ->
          v = "muro__gfs_#{tmp}"
          mask = "((uint64_t)0 - (#{v} >> 63))"
          shifted = "(int64_t)((#{v} >> #{amt}) | (#{mask} << #{64 - amt}))"
          {sa ++ ["uint64_t #{v} = (uint64_t)(#{ea});"], shifted, tmp + 1}

        amt < w ->
          {sa, shift_in(k, op, ea, amt), tmp}

        true ->
          {sa, "((#{ea}) < 0 ? (int64_t)-1 : (int64_t)0)", tmp}
      end
    end
  end

  defp c_gf_emit({:let, id, ty, rhs, body}, pv, tmp) do
    if MapSet.member?(Muro.Emit.Gfold2.used_ids(body), id) do
      {sr, er, tmp} = c_gf_emit(rhs, pv, tmp)
      {sb, eb, tmp} = c_gf_emit(body, pv, tmp)
      v = "muro__gf_#{id}"
      {sr ++ ["#{c_gf_ty(ty)} #{v} = #{er};", "(void)#{v};"] ++ sb, eb, tmp}
    else
      c_gf_emit(body, pv, tmp)
    end
  end

  defp c_gf_emit({:if, cond_e, then_e, else_e, ty}, pv, tmp) do
    {sc, ec, tmp} = c_gf_emit(cond_e, pv, tmp)
    {st_l, et, tmp} = c_gf_emit(then_e, pv, tmp)
    {sf_l, ef, tmp} = c_gf_emit(else_e, pv, tmp)
    out = "muro__gft_#{tmp}"

    if_stmts =
      [
        "#{c_gf_ty(ty)} #{out};",
        "if (#{ec}) {"
      ] ++
        Enum.map(st_l ++ ["#{out} = #{et};"], &("  " <> &1)) ++
        ["} else {"] ++
        Enum.map(sf_l ++ ["#{out} = #{ef};"], &("  " <> &1)) ++
        ["}"]

    {sc ++ if_stmts, out, tmp + 1}
  end

  # A scalar run the byte loops reach, with no loop of its own and a
  # body no wider than the name step. Inlining it removes the call
  # around each octet. A run past that width, or one the loops do not
  # reach, stays a call: inlining it bloated the request step.
  @inline_body 700

  defp inline_hot(funs, extras, book, prefix) do
    texts = funs ++ extras
    parsed = Enum.flat_map(texts, &parse_cfun/1)
    by = Map.new(parsed, fn p -> {p.name, p} end)
    chosen = inline_names(parsed, by, scalar_rets(book, prefix))

    exported =
      texts
      |> Enum.flat_map(fn text ->
        case parse_cfun(text) do
          [%{name: name}] ->
            if MapSet.member?(chosen, name) and not static_cfun?(text), do: [name], else: []

          _ ->
            []
        end
      end)
      |> MapSet.new()

    helpers = Enum.flat_map(texts, &helper_def(&1, exported))
    protos = Enum.map(helpers, &helper_proto/1)

    {
      Enum.map(funs, &finish_fun(&1, chosen, exported)),
      Enum.map(extras, &finish_fun(&1, chosen, exported)),
      protos ++ helpers
    }
  end

  defp static_cfun?(text), do: String.starts_with?(text, "__attribute__((unused)) static ")

  defp inl_name(name), do: "muro__inl_" <> name

  # The calls in this file use the static copy. The exported name stays
  # a plain function, so a later translation unit still links to it.
  defp helper_def(text, exported) do
    with [%{name: name}] <- parse_cfun(text),
         true <- MapSet.member?(exported, name),
         {:ok, head, body} <- split_cfun(text) do
      helper = inl_name(name)

      head =
        String.replace(head, ~r/\b#{Regex.escape(name)}\s*\(/, helper <> "(", global: false)

      body = rewrite_calls(body, exported)

      [
        "__attribute__((always_inline, unused)) static inline " <>
          String.trim_leading(head) <> "{" <> body <> "}"
      ]
    else
      _ -> []
    end
  end

  defp helper_proto(defn) do
    case Regex.run(~r/\A(.*?)\{/s, defn) do
      [_, head] -> String.trim_trailing(head) <> ";"
      _ -> ""
    end
  end

  defp finish_fun(text, chosen, exported) do
    case split_cfun(text) do
      {:ok, head, body} ->
        body = rewrite_calls(body, exported)
        rebuilt = head <> "{" <> body <> "}"

        case parse_cfun(rebuilt) do
          [%{name: name}] ->
            cond do
              MapSet.member?(exported, name) -> export_wrapper(head, name)
              MapSet.member?(chosen, name) -> prefix_inline(rebuilt)
              true -> rebuilt
            end

          _ ->
            rebuilt
        end

      :no ->
        text
    end
  end

  defp export_wrapper(head, name) do
    call = inl_name(name) <> "(" <> Enum.join(param_names(head), ", ") <> ")"
    String.trim_trailing(head) <> " {\n  return " <> call <> ";\n}"
  end

  defp param_names(head) do
    case Regex.run(~r/\((.*)\)/s, head) do
      [_, params] ->
        params
        |> String.split(",")
        |> Enum.map(&String.trim/1)
        |> Enum.reject(&(&1 in ["", "void"]))
        |> Enum.map(fn p ->
          [_, n] = Regex.run(~r/([A-Za-z_][A-Za-z0-9_]*)\s*$/, p)
          n
        end)

      _ ->
        []
    end
  end

  defp rewrite_calls(body, exported) do
    exported
    |> Enum.sort_by(&byte_size/1, :desc)
    |> Enum.reduce(body, fn name, body ->
      String.replace(body, ~r/\b#{Regex.escape(name)}\s*\(/, inl_name(name) <> "(")
    end)
  end

  defp split_cfun(text) do
    case Regex.run(~r/\A(.*?)\{(.*)\}\s*\z/s, text) do
      [_, head, body] -> {:ok, head, body}
      _ -> :no
    end
  end

  defp scalar_rets(book, prefix) do
    enums =
      book
      |> data_defs()
      |> Enum.filter(&Rep.enum_data?/1)
      |> Enum.map(&struct_name(&1.name, prefix))

    MapSet.new(["uint8_t", "uint32_t", "uint64_t", "int64_t" | enums])
  end

  defp inline_names(parsed, by, scalar) do
    small =
      parsed
      |> Enum.filter(fn p ->
        MapSet.member?(scalar, p.ret) and not p.loop and not p.field and p.size <= @inline_body
      end)
      |> MapSet.new(& &1.name)

    parsed
    |> hot_steps()
    |> Enum.reduce(MapSet.new(), fn name, seen -> inline_walk(name, by, seen) end)
    |> MapSet.intersection(small)
  end

  defp hot_steps(parsed) do
    Enum.reduce(parsed, MapSet.new(), fn p, acc ->
      if p.loop, do: MapSet.union(acc, assigned_in_loops(p.body, p.name)), else: acc
    end)
  end

  defp inline_walk(name, by, seen) do
    cond do
      MapSet.member?(seen, name) ->
        seen

      match?(%{loop: true}, Map.get(by, name)) ->
        seen

      is_map(Map.get(by, name)) ->
        seen = MapSet.put(seen, name)
        Enum.reduce(Map.fetch!(by, name).calls, seen, &inline_walk(&1, by, &2))

      true ->
        seen
    end
  end

  defp assigned_in_loops(body, self) do
    body
    |> String.split("\n")
    |> Enum.reduce({MapSet.new(), 0, false}, fn line, {set, depth, pending} ->
      pending = pending or Regex.match?(~r/\b(while|for)\s*\(/, line)
      opens = length(:binary.matches(line, "{"))
      closes = length(:binary.matches(line, "}"))

      set =
        if depth > 0 or pending do
          ~r/=\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(/
          |> Regex.scan(line)
          |> Enum.reduce(set, fn [_, n], s ->
            if n == self, do: s, else: MapSet.put(s, n)
          end)
        else
          set
        end

      {depth, pending} =
        cond do
          pending and opens > 0 -> {depth + opens, false}
          depth > 0 -> {max(depth + opens - closes, 0), false}
          true -> {depth, pending}
        end

      {set, depth, pending}
    end)
    |> elem(0)
  end

  defp parse_cfun(text) when is_binary(text) do
    case Regex.run(~r/\A(.*?)\{(.*)\}\s*\z/s, text) do
      [_, head, body] ->
        cleaned =
          head
          |> String.replace(~r/__attribute__\(\([^)]*\)\)/, "")
          |> String.replace(~r/\b(static|inline)\b/, "")
          |> String.trim()

        case Regex.run(~r/\A(.+?)\s+([A-Za-z_][A-Za-z0-9_]*)\s*\(/s, cleaned) do
          [_, ret, name] ->
            [
              %{
                name: name,
                ret: String.trim(ret),
                size: byte_size(text),
                loop: Regex.match?(~r/\b(while|for)\s*\(/, body),
                field: String.contains?(body, "muro__field_tag"),
                calls: c_calls(body, name),
                body: body
              }
            ]

          _ ->
            []
        end

      _ ->
        []
    end
  end

  defp c_calls(body, self) do
    ~r/\b([A-Za-z_][A-Za-z0-9_]*)\s*\(/
    |> Regex.scan(body)
    |> Enum.map(fn [_, n] -> n end)
    |> Enum.reject(&(&1 == self))
    |> MapSet.new()
  end

  defp prefix_inline("__attribute__((unused)) static " <> rest) do
    "__attribute__((always_inline, unused)) static inline " <> rest
  end

  defp prefix_inline(text), do: text

  defp join_parts(parts) do
    parts
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
    |> Kernel.<>("\n")
  end

  defp prototypes(sigs) do
    sigs
    |> Enum.filter(& &1.export)
    |> Enum.map_join("\n", &"#{decl(&1)};")
  end

  # `encode/1` has no underscore, so the tag cannot contain `__`.
  defp guard(stem), do: g("H_" <> Name.encode(stem))

  defp atom_declared?(book, sigs, funs, emitted_opts) do
    Ast.atoms(book) != [] or
      Enum.any?(sigs, &sig_uses_atom?/1) or
      data_field_atom?(book) or
      Enum.any?(emitted_opts, &opt_uses_atom?/1) or
      funs_use_atom?(funs)
  end

  defp sig_uses_atom?(sig) do
    atom_ctype?(sig.ret) or Enum.any?(sig.params, fn {ty, _} -> atom_ctype?(ty) end)
  end

  defp atom_ctype?(ty), do: String.trim(ty) == String.trim(atom_ty())

  defp data_field_atom?(book) do
    Enum.any?(data_defs(book), fn d ->
      Enum.any?(d.ctors, fn ctor ->
        Enum.any?(ctor_field_ctypes(d, ctor, book, ""), &atom_ctype?/1)
      end)
    end)
  end

  defp opt_uses_atom?({:opt, {:data, "Atom"}}), do: true
  defp opt_uses_atom?({:opt, {:data, "Atom", _}}), do: true
  defp opt_uses_atom?({:opt, :atom}), do: true
  defp opt_uses_atom?({:opt, inner}), do: opt_uses_atom?(inner)
  defp opt_uses_atom?(_), do: false

  defp funs_use_atom?(funs) do
    Enum.any?(funs, fn fun ->
      atom_lay?(fun.ret) or
        Enum.any?(fun.params, &atom_lay?(IR.param_lay(&1))) or
        ir_has_atom?(fun.body)
    end)
  end

  defp atom_lay?(:atom), do: true
  defp atom_lay?({:data, "Atom"}), do: true
  defp atom_lay?({:data, "Atom", _}), do: true
  defp atom_lay?({:opt, a}), do: atom_lay?(a)
  defp atom_lay?({:pair, a, b}), do: atom_lay?(a) or atom_lay?(b)
  defp atom_lay?({:stream, a}), do: atom_lay?(a)
  defp atom_lay?(_), do: false

  defp ir_has_atom?(:atom), do: true
  defp ir_has_atom?({:data, "Atom"}), do: true
  defp ir_has_atom?({:data, "Atom", _}), do: true
  defp ir_has_atom?({:con, "Atom", _, _}), do: true
  defp ir_has_atom?({:data, _, _}), do: false
  defp ir_has_atom?(tm) when is_tuple(tm), do: Enum.any?(Tuple.to_list(tm), &ir_has_atom?/1)
  defp ir_has_atom?(tm) when is_list(tm), do: Enum.any?(tm, &ir_has_atom?/1)
  defp ir_has_atom?(_), do: false

  defp atom_enum(book, nm) do
    case Ast.atoms(book) do
      [] ->
        """
        typedef enum {
          #{g("atom_empty")} = 0
        } #{g("atom")};
        """
        |> String.trim()

      names ->
        consts = Enum.map_join(names, ",\n  ", &atom_c(&1, nm))

        """
        typedef enum {
          #{consts}
        } #{g("atom")};
        """
        |> String.trim()
    end
  end

  defp atom_c(name, nm), do: Map.fetch!(nm.atoms, name)

  # A book with no buffer defines `muro__ALLOC` and marks that default
  # with `muro__ALLOC_DEFAULT`, without defining `muro__FREE`. A buffer
  # header included in the same translation unit after a non-buffer
  # header still defines `muro__FREE` as `free(p)`, while a host that
  # defined its own `muro__ALLOC` (a bump arena) without `muro__FREE`
  # gets the no-op `muro__FREE`.
  defp alloc_macro(false) do
    alloc = g("ALLOC")
    def_flag = g("ALLOC_DEFAULT")

    """
    #ifndef #{alloc}
    #define #{alloc}(n) malloc(n)
    #define #{def_flag} 1
    #endif
    """
    |> String.trim()
  end

  defp alloc_macro(true) do
    alloc = g("ALLOC")
    def_flag = g("ALLOC_DEFAULT")
    free = g("FREE")

    """
    #ifndef #{alloc}
    #define #{alloc}(n) malloc(n)
    #define #{def_flag} 1
    #endif
    #ifndef #{free}
    #ifdef #{def_flag}
    #define #{free}(p) free(p)
    #else
    #define #{free}(p) ((void)(p))
    #endif
    #endif
    """
    |> String.trim()
  end

  # `muro__nat` is the checked natural. `muro__slot` is the pair, stream
  # seed, and environment word: wide enough for a `Nat` on a 32-bit host,
  # and wide enough for a pointer packed through `uintptr_t`.
  defp nat_struct do
    nat = g("nat")
    slot = g("slot")

    """
    typedef uint64_t #{nat};
    typedef uint64_t #{slot};
    """
    |> String.trim()
  end

  defp unit_struct do
    unit = g("unit")
    tag = g("field_tag")

    """
    typedef struct #{unit} #{unit};
    struct #{unit} { uint8_t #{tag}; };
    """
    |> String.trim()
  end

  defp nat_helpers do
    nat = g("nat")
    slot = g("slot")
    n = g("n")
    r = g("p")
    zero = g("zero")
    suc = g("suc")
    ptr = g("slot_ptr")
    void = g("slot_void")
    trap = g("NAT_TRAP")

    """
    #ifndef #{trap}
    #define #{trap}() abort()
    #endif

    __attribute__((unused)) static #{nat} #{zero}(void) { return 0; }

    __attribute__((unused)) static #{nat} #{suc}(#{nat} #{n}) {
      #{nat} #{r};
      if (__builtin_add_overflow(#{n}, (#{nat})1, &#{r})) #{trap}();
      return #{r};
    }

    __attribute__((unused)) static #{slot} #{ptr}(const void *#{p_name()}) {
      return (#{slot})(uintptr_t)#{p_name()};
    }

    __attribute__((unused)) static void *#{void}(#{slot} #{n}) {
      return (void *)(uintptr_t)#{n};
    }
    """
    |> String.trim()
  end

  defp p_name, do: g("p")

  defp unit_helpers do
    unit = g("unit")
    obj = g("tt_obj")
    tt = g("tt")

    """
    static #{unit} #{obj} = {0};

    __attribute__((unused)) static #{unit} *#{tt}(void) { return &#{obj}; }
    """
    |> String.trim()
  end

  defp slice_ty, do: g("slice") <> " "

  defp as_ret(expr, lay, :string) when lay != :string, do: as_str(expr, lay)
  defp as_ret(expr, _lay, _ret), do: expr

  # A match arm writes its value into the temporary of the expected C
  # type. A `muro__slot` becomes a `Nat`, a word, or a pointer there.
  # A `Buf` and an unboxed struct do not fit in a polymorphic slot, and
  # a slot is not an unboxed struct.
  defp fit_ok(:return, _lay, _expect, _st), do: {:ok, :return}

  defp fit_ok(ex, lay, expect, st) do
    case slot_guard(expect, lay, st) do
      {:error, _} = err -> err
      :ok -> {:ok, store_as(ex, lay, expect, st)}
    end
  end

  defp fun_result(expr, lay, :string, _sig_ret, _st), do: {:ok, as_ret(expr, lay, :string)}
  defp fun_result(expr, lay, _ret, sig_ret, st), do: fit_ok(expr, lay, sig_ret, st)

  defp slot_expect?(ty) when is_binary(ty), do: String.trim(ty) == g("slot")
  defp slot_expect?(_), do: false

  defp opaque_expect?(ty) when is_binary(ty), do: String.trim(ty) == "void *"
  defp opaque_expect?(_), do: false

  defp buf_ctype?(ty) when is_binary(ty) do
    String.trim(ty) in [g("buf_u8"), g("buf_u32"), g("buf_u64"), g("buf_i64")]
  end

  defp buf_ctype?(_), do: false

  defp buf_lay?({:buf, k}) when k in [:u8, :u32, :u64, :i64], do: true
  defp buf_lay?(_), do: false

  defp opt_lay?({:opt, _}), do: true
  defp opt_lay?({:opt_none, _}), do: true
  defp opt_lay?(_), do: false

  defp poly_opt_lay?({:opt, pay}), do: opaque_lay?(pay)
  defp poly_opt_lay?({:opt_none, wty}), do: wty == opt_name(:opaque)
  defp poly_opt_lay?(_), do: false

  defp opt_ctype?(ty) when is_binary(ty),
    do: String.starts_with?(String.trim(ty), g("opt") <> "_")

  defp opt_ctype?(_), do: false

  defp opt_ctype_mismatch?({:opt, pay}, ty), do: String.trim(ty) != opt_name(pay)
  defp opt_ctype_mismatch?({:opt_none, wty}, ty), do: String.trim(ty) != wty

  # `muro__slot_ptr` takes a pointer. A bare buffer, an unboxed struct
  # (whether or not a field holds a buffer), and a polymorphic Opt cannot
  # live in a polymorphic slot; monomorphic Opt structs are heap-boxed.
  defp slot_guard(ty, lay, st) do
    cond do
      slot_expect?(ty) or opaque_expect?(ty) ->
        slot_lay_error(lay, st)

      lay in [:slot, :opaque] and buf_ctype?(ty) ->
        {:error, buf_slot_error()}

      lay in [:slot, :opaque] and value_struct_ctype?(ty, st) ->
        value_from_slot_error(ty, st)

      lay in [:slot, :opaque] and String.trim(ty) == opt_name(:opaque) ->
        {:error, opt_slot_error()}

      opt_lay?(lay) and opt_ctype?(ty) and opt_ctype_mismatch?(lay, ty) ->
        {:error, "c:unsupported: mismatched Opt layout"}

      true ->
        :ok
    end
  end

  defp slot_lay_error(lay, st) do
    cond do
      buf_slot_lay?(lay, st) -> {:error, buf_slot_error()}
      Rep.value_lay?(st.book, lay) -> {:error, value_slot_error()}
      poly_opt_lay?(lay) -> {:error, opt_slot_error()}
      true -> :ok
    end
  end

  defp buf_slot_lay?(lay, st) do
    buf_lay?(lay) or
      (Rep.value_lay?(st.book, lay) and
         Muro.IR.Check.contains_buf_lay?(lay, %{book: st.book}))
  end

  # A match on a polymorphic field sees a slot. The arm may still name
  # an unboxed struct or an Opt struct, which would initialize that
  # struct from the slot.
  defp value_slot_scrut({:data, name}, lay, st) when lay in [:slot, :opaque] do
    if Rep.value?(st.book, name), do: slot_lay_error({:data, name}, st), else: :ok
  end

  defp value_slot_scrut({:opt, _}, lay, _st) when lay in [:slot, :opaque],
    do: {:error, opt_slot_error()}

  defp value_slot_scrut(_, _, _), do: :ok

  defp value_from_slot_error(ty, st) do
    case value_struct_name(ty, st) do
      nil -> {:error, value_slot_error()}
      name -> slot_lay_error({:data, name}, st)
    end
  end

  defp value_struct_ctype?(ty, st), do: value_struct_name(ty, st) != nil

  defp value_struct_name(ty, st) when is_binary(ty) do
    want = String.trim(ty)

    Enum.find_value(data_defs(st.book), fn d ->
      if Rep.value?(st.book, d.name) and struct_name(d.name, st.prefix) == want do
        d.name
      end
    end)
  end

  defp value_struct_name(_, _), do: nil

  defp buf_slot_error, do: "c:unboxed: buffer in a polymorphic slot"
  defp value_slot_error, do: "c:unboxed: unboxed value in a polymorphic slot"
  defp opt_slot_error, do: "c:unsupported: Opt in a polymorphic slot"

  defp strings_image?(funs) do
    Enum.any?(funs, fn fun ->
      string_lay?(fun.ret) or Enum.any?(fun.params, fn p -> string_lay?(Muro.IR.param_lay(p)) end) or
        ir_has_string?(fun.body)
    end)
  end

  defp string_lay?(:string), do: true
  defp string_lay?({:opt, a}), do: string_lay?(a)
  defp string_lay?({:pair, a, b}), do: string_lay?(a) or string_lay?(b)
  defp string_lay?({:stream, a}), do: string_lay?(a)
  defp string_lay?(_), do: false

  defp ir_has_string?(:string), do: true
  defp ir_has_string?({:str, _}), do: true
  defp ir_has_string?({:scat, _, _}), do: true
  defp ir_has_string?({:slen, _}), do: true
  defp ir_has_string?({:seq, _, _}), do: true
  defp ir_has_string?({:sbytes, _}), do: true
  defp ir_has_string?({:data, _, _}), do: false
  defp ir_has_string?(tm) when is_tuple(tm), do: Enum.any?(Tuple.to_list(tm), &ir_has_string?/1)
  defp ir_has_string?(tm) when is_list(tm), do: Enum.any?(tm, &ir_has_string?/1)
  defp ir_has_string?(_), do: false

  defp data_field_string?(book) do
    Enum.any?(data_defs(book), fn d ->
      env0 = Rep.data_param_env(d)

      Enum.any?(d.ctors, fn ctor ->
        mentions_string_ty?(ctor.type) or
          Enum.any?(Rep.live_layouts(book, ctor, env0), &string_lay?/1)
      end)
    end)
  end

  defp mentions_string_ty?(:string), do: true

  defp mentions_string_ty?(t) when is_tuple(t),
    do: Enum.any?(Tuple.to_list(t), &mentions_string_ty?/1)

  defp mentions_string_ty?(t) when is_list(t), do: Enum.any?(t, &mentions_string_ty?/1)
  defp mentions_string_ty?(_), do: false

  defp string_header do
    ty = g("str")
    empty = g("empty_str")
    emp = g("str_empty")

    """
    #ifndef MURO__STR
    #define MURO__STR
    #include <stddef.h>
    typedef struct { const uint8_t *p; size_t n; } #{ty};
    __attribute__((unused)) static const uint8_t #{empty}[1] = {0};
    __attribute__((unused)) static inline #{ty} #{emp}(void) {
      return (#{ty}){#{empty}, 0};
    }
    #endif
    """
    |> String.trim()
  end

  defp string_helpers(bytes?) do
    ty = g("str")
    eq = g("str_eq")
    cat = g("str_cat")
    len = g("str_len")
    box = g("box_str")
    emp = g("str_empty")
    alloc = g("ALLOC")
    nat = g("nat")
    bytes = if bytes?, do: str_bytes_helper(), else: ""

    """
    __attribute__((unused)) static uint8_t #{eq}(#{ty} a, #{ty} b) {
      if (a.n != b.n) return 0;
      if (a.n == 0) return 1;
      return memcmp(a.p, b.p, a.n) == 0;
    }

    __attribute__((unused)) static #{ty} #{cat}(#{ty} a, #{ty} b) {
      size_t n;
      uint8_t *p;
      if (b.n > SIZE_MAX - a.n) abort();
      n = a.n + b.n;
      if (n == 0) return #{emp}();
      p = #{alloc}(n);
      if (p == 0) abort();
      if (a.n != 0) memcpy(p, a.p, a.n);
      if (b.n != 0) memcpy(p + a.n, b.p, b.n);
      return (#{ty}){p, n};
    }

    /* Counts Unicode scalars by walking lead bytes. The buffer must be well-formed
       UTF-8. A string muro emits always is. A malformed host string may be miscounted. */
    __attribute__((unused)) static #{nat} #{len}(#{ty} s) {
      size_t i = 0;
      #{nat} k = 0;
      size_t w;
      uint8_t c;
      while (i < s.n) {
        c = s.p[i];
        w = 1;
        if ((c & 0xE0) == 0xC0) w = 2;
        else if ((c & 0xF0) == 0xE0) w = 3;
        else if ((c & 0xF8) == 0xF0) w = 4;
        if (w > s.n - i) w = s.n - i;
        i += w;
        if (k == UINT64_MAX) #{g("NAT_TRAP")}();
        k++;
      }
      return k;
    }

    __attribute__((unused)) static #{ty} *#{box}(#{ty} s) {
      #{ty} *p = #{alloc}(sizeof *p);
      if (p == 0) abort();
      *p = s;
      return p;
    }
    #{bytes}
    """
    |> String.trim()
  end

  defp str_bytes_helper do
    ty = g("str")
    sl = g("slice")
    conv = g("str_bytes")

    """
    __attribute__((unused)) static #{sl} #{conv}(#{ty} s) {
      return (#{sl}){s.p, s.n};
    }
    """
    |> String.trim()
  end

  defp bytes_image?(funs) do
    Enum.any?(funs, fn fun ->
      bytes_lay?(fun.ret) or Enum.any?(fun.params, fn p -> bytes_lay?(Muro.IR.param_lay(p)) end) or
        ir_has_bytes?(fun.body)
    end)
  end

  defp bytes_lay?(:slice), do: true
  defp bytes_lay?({:opt, a}), do: bytes_lay?(a)
  defp bytes_lay?({:pair, a, b}), do: bytes_lay?(a) or bytes_lay?(b)
  defp bytes_lay?({:stream, a}), do: bytes_lay?(a)
  defp bytes_lay?(_), do: false

  defp ir_has_bytes?(:slice), do: true
  defp ir_has_bytes?({:byt, _}), do: true
  defp ir_has_bytes?({:bcat, _, _}), do: true
  defp ir_has_bytes?({:blen, _}), do: true
  defp ir_has_bytes?({:beq, _, _}), do: true
  defp ir_has_bytes?({:bsub, _, _, _}), do: true
  defp ir_has_bytes?({:bget, _, _}), do: true
  defp ir_has_bytes?({:bunc, _}), do: true
  defp ir_has_bytes?({:btil, _, _}), do: true
  defp ir_has_bytes?({:baft, _, _}), do: true
  defp ir_has_bytes?({:bfold, _, _, _, _}), do: true
  defp ir_has_bytes?({:sbytes, _}), do: true
  defp ir_has_bytes?({:data, _, _}), do: false
  defp ir_has_bytes?(tm) when is_tuple(tm), do: Enum.any?(Tuple.to_list(tm), &ir_has_bytes?/1)
  defp ir_has_bytes?(tm) when is_list(tm), do: Enum.any?(tm, &ir_has_bytes?/1)
  defp ir_has_bytes?(_), do: false

  defp data_field_bytes?(book) do
    Enum.any?(data_defs(book), fn d ->
      env0 = Rep.data_param_env(d)

      Enum.any?(d.ctors, fn ctor ->
        mentions_bytes_ty?(ctor.type) or
          Enum.any?(Rep.live_layouts(book, ctor, env0), &bytes_lay?/1)
      end)
    end)
  end

  defp mentions_bytes_ty?(t) when t in [:bytes, :slice], do: true

  defp mentions_bytes_ty?(t) when is_tuple(t),
    do: Enum.any?(Tuple.to_list(t), &mentions_bytes_ty?/1)

  defp mentions_bytes_ty?(t) when is_list(t), do: Enum.any?(t, &mentions_bytes_ty?/1)
  defp mentions_bytes_ty?(_), do: false

  defp buf_kinds(funs, book) do
    (Enum.flat_map(funs, &fun_buf_kinds/1) ++ data_buf_kinds(book))
    |> Enum.filter(&(&1 in [:u8, :u32, :u64, :i64]))
    |> Enum.uniq()
  end

  defp fun_buf_kinds(fun) do
    buf_kind_of(fun.ret) ++
      Enum.flat_map(fun.params, &buf_kind_of(IR.param_lay(&1))) ++
      term_buf_kinds(fun.body)
  end

  defp data_buf_kinds(book) do
    book
    |> data_defs()
    |> Enum.flat_map(fn d ->
      env0 = Rep.data_param_env(d)

      Enum.flat_map(d.ctors, fn ctor ->
        Enum.flat_map(Rep.live_layouts(book, ctor, env0), &buf_kind_of/1)
      end)
    end)
  end

  defp buf_kind_of({:buf, k}), do: [k]
  defp buf_kind_of({:pair, a, b}), do: buf_kind_of(a) ++ buf_kind_of(b)
  defp buf_kind_of({:opt, p}), do: buf_kind_of(p)
  defp buf_kind_of({:stream, a}), do: buf_kind_of(a)
  defp buf_kind_of({:data, _, args}) when is_list(args), do: Enum.flat_map(args, &buf_kind_of/1)
  defp buf_kind_of(_), do: []

  defp term_buf_kinds({:with_buf, elem, len, init, _, _, body}) do
    [elem] ++ term_buf_kinds(len) ++ term_buf_kinds(init) ++ term_buf_kinds(body)
  end

  defp term_buf_kinds({:buf, k}) when k in [:u8, :u32, :u64, :i64], do: [k]

  defp term_buf_kinds(tm) when is_tuple(tm),
    do: Enum.flat_map(Tuple.to_list(tm), &term_buf_kinds/1)

  defp term_buf_kinds(tm) when is_list(tm), do: Enum.flat_map(tm, &term_buf_kinds/1)
  defp term_buf_kinds(_), do: []

  # `p` is not const: `bufSet` writes through it. An empty buffer points
  # at a one-element static and has length 0, so nothing indexes it.
  # The static is unused when the translation unit never builds an
  # empty buffer. Each kind the book uses is its own guard.
  defp buf_header(kinds) do
    stddef = """
    #ifndef MURO__BUF
    #define MURO__BUF
    #include <stddef.h>
    #endif
    """

    bodies =
      Enum.map_join(kinds, "\n", fn k ->
        name = g("buf_#{k}")
        empty = g("empty_buf_#{k}")
        guard = "MURO__BUF_" <> String.upcase(to_string(k))
        cel = cty(k)

        """
        #ifndef #{guard}
        #define #{guard}
        typedef struct { #{cel} *p; size_t n; } #{name};
        __attribute__((unused)) static #{cel} #{empty}[1];
        #endif
        """
        |> String.trim()
      end)

    String.trim(stddef) <> "\n" <> bodies
  end

  defp bytes_header do
    sl = g("slice")
    empty = g("empty_bytes")
    emp = g("slice_empty")
    wrap = g("slice_of")

    """
    #ifndef MURO__SLICE
    #define MURO__SLICE
    #include <stddef.h>
    typedef struct { const uint8_t *p; size_t n; } #{sl};
    __attribute__((unused)) static const uint8_t #{empty}[1] = {0};
    __attribute__((unused)) static inline #{sl} #{emp}(void) {
      return (#{sl}){#{empty}, 0};
    }
    __attribute__((unused)) static inline #{sl} #{wrap}(const uint8_t *p, size_t n) {
      if (n == 0 || p == 0) return #{emp}();
      return (#{sl}){p, n};
    }
    #endif
    """
    |> String.trim()
  end

  defp bytes_helpers do
    sl = g("slice")
    sub = g("slice_sub")
    eq = g("slice_eq")
    cat = g("bytes_cat")
    get = g("slice_get")
    til = g("slice_until")
    aft = g("slice_after")
    emp = g("slice_empty")
    alloc = g("ALLOC")
    opt = g("opt_u8")

    """
    __attribute__((unused)) static #{sl} #{sub}(#{sl} s, uint64_t off, uint64_t len) {
      if (off > s.n || len > s.n - off) return #{emp}();
      return (#{sl}){s.p + (size_t)off, (size_t)len};
    }

    __attribute__((unused)) static uint8_t #{eq}(#{sl} a, #{sl} b) {
      if (a.n != b.n) return 0;
      if (a.n == 0) return 1;
      return memcmp(a.p, b.p, a.n) == 0;
    }

    __attribute__((unused)) static #{sl} #{cat}(#{sl} a, #{sl} b) {
      size_t n;
      uint8_t *p;
      if (b.n > SIZE_MAX - a.n) abort();
      n = a.n + b.n;
      if (n == 0) return #{emp}();
      p = #{alloc}(n);
      if (p == 0) abort();
      if (a.n != 0) memcpy(p, a.p, a.n);
      if (b.n != 0) memcpy(p + a.n, b.p, b.n);
      return (#{sl}){p, n};
    }

    __attribute__((unused)) static #{opt} #{get}(#{sl} s, uint64_t i) {
      #{opt} o;
      if (i >= s.n) { o.tag = 0; o.val = 0; return o; }
      o.tag = 1;
      o.val = s.p[i];
      return o;
    }

    __attribute__((unused)) static #{sl} #{til}(#{sl} s, uint8_t b) {
      const uint8_t *q;
      if (s.n == 0) return s;
      q = memchr(s.p, b, s.n);
      if (q == 0) return s;
      return (#{sl}){s.p, (size_t)(q - s.p)};
    }

    __attribute__((unused)) static #{sl} #{aft}(#{sl} s, uint8_t b) {
      const uint8_t *q;
      size_t i;
      if (s.n == 0) return #{emp}();
      q = memchr(s.p, b, s.n);
      if (q == 0) return #{emp}();
      i = (size_t)(q - s.p);
      return (#{sl}){s.p + i + 1, s.n - i - 1};
    }
    """
    |> String.trim()
  end

  # Emitted only when a loop jumps to a short set of bytes. A book
  # with no such loop keeps the bytes it had. SSE2 compares sixteen
  # octets and stops on the first equal one. The scalar tail is that
  # same scan, and it is the whole function where SSE2 is absent.
  # Either way the pointer is the first hit or the end, never a later
  # octet. `memcpy` keeps the wide load off the slice's element type.
  defp find_helpers(text) when is_binary(text) do
    want2 = String.contains?(text, g("find2") <> "(")
    want3 = String.contains?(text, g("find3") <> "(")
    sse = want2 or want3 or String.contains?(text, "_mm_cmpeq_epi8")

    parts =
      []
      |> then(fn acc -> if want2, do: acc ++ [find2_helper()], else: acc end)
      |> then(fn acc -> if want3, do: acc ++ [find3_helper()], else: acc end)

    hdr =
      if sse do
        """
        #include <string.h>
        #if defined(__SSE2__)
        #include <emmintrin.h>
        #endif
        """
      else
        ""
      end

    hdr <> Enum.join(parts, "\n\n")
  end

  defp find2_helper do
    name = g("find2")

    """
    __attribute__((always_inline, unused)) static inline const uint8_t *#{name}(const uint8_t *p, size_t n, uint8_t a, uint8_t b) {
      const uint8_t *end = p + n;
    #if defined(__SSE2__)
      const __m128i va = _mm_set1_epi8((char)a);
      const __m128i vb = _mm_set1_epi8((char)b);
      while (n >= 16) {
        __m128i v;
        __m128i m;
        unsigned bits;
        memcpy(&v, p, 16);
        m = _mm_or_si128(_mm_cmpeq_epi8(v, va), _mm_cmpeq_epi8(v, vb));
        bits = (unsigned)_mm_movemask_epi8(m);
        if (bits) return p + (unsigned)__builtin_ctz(bits);
        p += 16;
        n -= 16;
      }
    #endif
      while (p < end) {
        if (*p == a || *p == b) return p;
        p++;
      }
      return end;
    }
    """
    |> String.trim()
  end

  defp find3_helper do
    name = g("find3")

    """
    __attribute__((always_inline, unused)) static inline const uint8_t *#{name}(const uint8_t *p, size_t n, uint8_t a, uint8_t b, uint8_t c) {
      const uint8_t *end = p + n;
    #if defined(__SSE2__)
      const __m128i va = _mm_set1_epi8((char)a);
      const __m128i vb = _mm_set1_epi8((char)b);
      const __m128i vc = _mm_set1_epi8((char)c);
      while (n >= 16) {
        __m128i v;
        __m128i m;
        unsigned bits;
        memcpy(&v, p, 16);
        m = _mm_or_si128(_mm_cmpeq_epi8(v, va), _mm_or_si128(_mm_cmpeq_epi8(v, vb), _mm_cmpeq_epi8(v, vc)));
        bits = (unsigned)_mm_movemask_epi8(m);
        if (bits) return p + (unsigned)__builtin_ctz(bits);
        p += 16;
        n -= 16;
      }
    #endif
      while (p < end) {
        if (*p == a || *p == b || *p == c) return p;
        p++;
      }
      return end;
    }
    """
    |> String.trim()
  end

  defp emit_cap_list(step, caps, env, st) do
    cap_tys =
      case Map.get(st.steps_by_name, step) do
        %{params: params} ->
          params
          |> Enum.take(length(caps))
          |> Enum.map(&ctype(IR.param_lay(&1), st.book, st.prefix))

        _ ->
          List.duplicate("void *", length(caps))
      end

    with {:ok, {pres, exprs, st}} <- emit_args(Enum.map(caps, &elem(&1, 1)), cap_tys, env, st) do
      {:ok, {squash(pres), exprs, st}}
    end
  end

  # Once the step returns its accumulator unchanged for every octet,
  # the rest of the fold is the identity, so the loop stops there.
  # `Muro.IR.Share.stop/2` finds that test. A step it cannot read
  # gets no test, and the loop walks every octet as before.
  defp fold_stop(step, acc, lay, env, st) do
    with %{} = fun <- Map.get(st.steps_by_name, step),
         {:ok, v, test} <- Muro.IR.Share.stop(fun, st.funs),
         {:ok, {pre, ex, tlay, st}} <- emit_ir(test, [{v, acc, lay} | env], st, "uint64_t "),
         {:ok, ex} <- fit_ok(ex, tlay, "uint64_t ", st) do
      {:ok, {indent(squash([pre, "if (#{ex}) break;"]), 2) <> "\n", st}}
    else
      {:error, _} = err -> err
      _ -> {:ok, {"", st}}
    end
  end

  defp ensure_fold_step(name, st) do
    done = Map.get(st, :fold_done, MapSet.new())

    if MapSet.member?(done, name) do
      {:ok, st}
    else
      case Map.get(st.steps_by_name, name) do
        nil ->
          {:error, "c:unsupported: fold step has no lowering"}

        fun ->
          case emit_fold_fun(fun, st) do
            {:ok, text, st} ->
              {:ok, %{st | steps: st.steps ++ [text], fold_done: MapSet.put(done, name)}}

            {:error, _} = err ->
              err
          end
      end
    end
  end

  defp emit_fold_fun(fun, st) do
    cname = fold_cname(fun.name)
    saved_base = st.base_scope
    saved_scope = st.scope
    saved_dest = Map.get(st, :dest)
    visible = Name.see(st.file_scope, cname)

    {bound, scope} =
      Enum.map_reduce(fun.params, visible, fn {pname, lay, _g}, scope ->
        {c, scope} = Name.bind(spell(pname), scope)
        {{pname, c, lay}, scope}
      end)

    params = for {_n, c, lay} <- bound, do: {ctype(lay, st.book, st.prefix), c}
    ret = ctype(fun.ret, st.book, st.prefix)
    env = Enum.reduce(bound, [], fn {n, c, lay}, env -> [{n, c, lay} | env] end)
    st = Map.put(%{st | scope: scope, base_scope: scope, dest: nil}, :f32_def, fun.name)

    with {:ok, {pre, expr, lay, st}} <- emit_ir(fun.body, env, st, ret),
         {:ok, expr} <- fit_ok(expr, lay, ret, st) do
      discards =
        bound
        |> Enum.reject(fn {n, _c, _lay} -> uses?(fun.body, n) end)
        |> Enum.map_join("\n", fn {_n, c, _lay} -> "  (void)#{c};" end)

      body =
        cond do
          discards != "" and pre != "" ->
            discards <> "\n" <> indent(pre, 2) <> "\n  return #{expr};"

          discards != "" ->
            discards <> "\n  return #{expr};"

          pre != "" ->
            indent(pre, 2) <> "\n  return #{expr};"

          true ->
            "  return #{expr};"
        end

      args =
        case params do
          [] -> "void"
          ps -> Enum.map_join(ps, ", ", fn {ty, name} -> "#{ty}#{name}" end)
        end

      text = "static #{ret}#{cname}(#{args}) {\n#{body}\n}"
      {:ok, text, %{st | base_scope: saved_base, scope: saved_scope, dest: saved_dest}}
    end
  end

  defp fold_cname(name), do: g("step", step_id(name))

  # The early exit (`Muro.IR.Share.stop/2`) of a loop, before each octet.
  defp loop_stop(:none, _acc, _lay, st), do: {:ok, {"", st}}

  defp loop_stop({v, test}, acc, lay, st) do
    with {:ok, {pre, ex, tlay, st}} <- emit_ir(test, [{v, acc, lay}], st, "uint64_t "),
         {:ok, ex} <- fit_ok(ex, tlay, "uint64_t ", st) do
      {:ok, {squash([pre, "if (#{ex}) break;"]), st}}
    end
  end

  defp stop_uses?(:none, _n), do: false
  defp stop_uses?({v, test}, n), do: v != n and uses?(test, n)

  # The statements that set the accumulator `acc` to the body's value.
  # A tail `let` is a local, as in `emit_ir/4`. A body that is the
  # accumulator itself sets nothing.
  defp loop_body({:var, an}, an, _acc, _env, _cty, st), do: {:ok, {"", "", st}}

  defp loop_body({:inout, name, args}, _an, _acc, env, _cty, st) do
    with {:ok, {pre, call, _acc_c, st}} <- io_call(name, args, env, st) do
      {:ok, {pre, call <> ";", st}}
    end
  end

  defp loop_body({:let, x, lay, _g, val, body}, an, acc, env, cty, st)
       when lay != :erased and body != :abort and x != an do
    ty = ctype(lay, st.book, st.prefix)
    d = Map.get(st, :dest)
    saved_slot_inst = Map.get(st, :slot_inst, %{})

    with {:ok, {pre, ex, vlay, st}} <- emit_ir(val, env, Map.put(st, :dest, nil), ty),
         {:ok, fitted} <- fit_ok(ex, vlay, ty, st) do
      {local, st} = news(Map.put(st, :dest, d))
      st = Map.put(st, :slot_inst, Map.delete(saved_slot_inst, x))

      with {:ok, {pre2, step, st}} <- loop_body(body, an, acc, [{x, local, lay} | env], cty, st) do
        void = if uses?(body, x), do: "", else: "(void)#{local};"

        {:ok,
         {squash([pre, "#{ty}#{local} = #{fitted};", void, pre2]), step,
          Map.put(st, :slot_inst, saved_slot_inst)}}
      end
    end
  end

  defp loop_body(body, _an, acc, env, cty, st) do
    d = Map.get(st, :dest)

    with {:ok, {pre, ex, lay, st}} <- emit_ir(body, env, Map.put(st, :dest, acc), cty),
         {:ok, fitted} <- if(ex == acc, do: {:ok, acc}, else: fit_ok(ex, lay, cty, st)) do
      {:ok, {pre, assign(acc, fitted), Map.put(st, :dest, d)}}
    end
  end

  # A fold of a `U64` whose step is the border automaton of one octet
  # string: the low three bits are the matched length, the bits above
  # them are how far the fold has read, and the matched length sticks
  # once it is the whole string. The loop is a scan for that string.
  # The unmatched suffix is the automaton, so the packed miss state is
  # the one the byte loop would have returned. The index is only ever
  # read to add one and pack it back; a condition that reads it, or a
  # step that does anything else with those bits, stays the byte loop.
  # The transition of the low three bits is read at several indices and
  # has to be the same at each. A step this cannot read stays the byte
  # loop. Recognition is the transition table, not the step's name.
  defp needle_loop({:loop, [], octet, rest, {an, :u64, _}, z, s, _stop, body}, env, st) do
    {on, _, _} = octet
    {rn, _, _} = rest

    with false <- uses?(body, rn),
         {:ok, bytes, delta, accept} <- needle_table(z, body, on, an, st) do
      cty = ctype(:u64, st.book, st.prefix)
      sl = g("slice")

      with {:ok, {pz, ez, zlay, st}} <- emit_ir(z, env, st, cty),
           {:ok, ez} <- fit_ok(ez, zlay, cty, st),
           {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()) do
        {accv, st} = news(st)
        {cur, st} = news(st)
        {lab, st} = news(st)

        stmt =
          squash([
            pz,
            ps,
            "#{cty}#{accv} = #{ez};",
            "#{sl} #{cur} = #{es};",
            needle_c(bytes, delta, accept, accv, cur, lab)
          ])

        {:ok, {stmt, accv, :u64, st}}
      end
    else
      _ -> :no
    end
  end

  defp needle_loop(_, _, _), do: :no

  # A fold of a `U64` that counts while one stop bit is clear and the
  # octet is in a class, and sets that bit on the first octet outside
  # the class. The table is 1 for a class octet. The loop stops at the
  # first 0. A full slice returns its length. A hit returns that index
  # with the stop bit set. The same predicate as
  # `Muro.Emit.FoldFast.class_lower/2`, including the Eval samples and
  # a pure length whose early exit is bit 63. An empty class and an
  # empty complement both fall out of the loop.
  defp class_loop({:loop, [], _octet, _rest, {_an, :u64, _}, z, s, _stop, _body} = tm, env, st) do
    funs = Map.values(st.funs)

    with {:ok, stop, complement} <- Muro.Emit.FoldFast.class_lower(funs, tm) do
      cty = ctype(:u64, st.book, st.prefix)
      sl = g("slice")

      with {:ok, {pz, ez, zlay, st}} <- emit_ir(z, env, st, cty),
           {:ok, ez} <- fit_ok(ez, zlay, cty, st),
           {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()) do
        {accv, st} = news(st)
        {cur, st} = news(st)
        {idx, st} = news(st)
        {tab, st} = news(st)

        stmt =
          squash([
            pz,
            ps,
            class_table_c(tab, complement),
            "#{cty}#{accv} = #{ez};",
            "#{sl} #{cur} = #{es};",
            "uint64_t #{idx} = 0;",
            "while (#{idx} < #{cur}.n && #{tab}[#{cur}.p[#{idx}]]) #{idx}++;",
            "if (#{idx} == #{cur}.n) #{accv} = #{idx};",
            "else #{accv} = #{idx} | #{stop}ULL;"
          ])

        {:ok, {stmt, accv, :u64, st}}
      end
    else
      _ -> :no
    end
  end

  defp class_loop(_, _, _), do: :no

  defp class_table_c(name, complement) do
    banned = MapSet.new(complement)

    bytes =
      Enum.map_join(0..255, ", ", fn b ->
        if MapSet.member?(banned, b), do: "0", else: "1"
      end)

    "static const uint8_t #{name}[256] = {#{bytes}};"
  end

  # A fold of a short literal whose step is one total function of the
  # octet: the same word operation on the accumulator at every octet,
  # or a result that does not read the accumulator. The table is that
  # function on all 256 octets. A step that branches on the
  # accumulator, reads the rest of the slice, or is not that shape
  # stays the byte loop. The interpreter has to agree at three
  # accumulators before the table is emitted.
  @lit_max 32
  @scan_max 8

  defp lit_table_loop({:loop, caps, octet, rest, {an, width, _}, z, s, :none, body}, env, st)
       when width in [:u8, :u32, :u64] do
    {on, _, _} = octet
    {rn, _, _} = rest
    funs = Map.values(st.funs)

    with bin when is_binary(bin) <- lit_input(s),
         true <- bin != "" and byte_size(bin) <= @lit_max,
         false <- term_mentions?(body, rn),
         false <- term_heavy?(body),
         true <- term_nodes(body) <= 400,
         {:ok, caps} <- eval_caps(caps, funs),
         {:ok, op, table} <- octet_table(body, on, an, width, caps, funs) do
      emit_lit_table(op, table, width, z, bin, env, st)
    else
      _ -> :no
    end
  end

  defp lit_table_loop(_, _, _), do: :no

  defp lit_input({:byt, bin}) when is_binary(bin), do: bin

  defp lit_input({:bsub, s, off, len}) do
    with bin when is_binary(bin) <- lit_input(s),
         {:ok, o} <- const_len(off),
         {:ok, n} <- const_len(len),
         true <- o <= byte_size(bin) and n <= byte_size(bin) - o do
      binary_part(bin, o, n)
    else
      _ -> :no
    end
  end

  defp lit_input(_), do: :no

  defp const_len({:wrd, k, {:lit, k, n}, []})
       when k in [:u8, :u32, :u64] and is_integer(n) and n >= 0,
       do: {:ok, n}

  defp const_len(_), do: :error

  defp eval_caps(caps, funs) do
    Enum.reduce_while(caps, {:ok, []}, fn {n, _lay, _g, tm}, {:ok, acc} ->
      case Muro.IR.Eval.eval(funs, tm, %{}, fuel: 8_000) do
        {:ok, v} -> {:cont, {:ok, [{n, v} | acc]}}
        _ -> {:halt, :no}
      end
    end)
    |> case do
      {:ok, acc} -> {:ok, Enum.reverse(acc)}
      other -> other
    end
  end

  defp octet_table(body, on, an, width, caps, funs) do
    cap_sym = Map.new(caps, fn {n, v} -> {n, {:c, v}} end)
    by_name = Map.new(funs, &{&1.name, &1})

    rows =
      Enum.reduce_while(0..255, [], fn b, acc ->
        env = cap_sym |> Map.put(on, {:c, {:word, :u8, b}}) |> Map.put(an, {:s, :acc})
        ctx = %{funs: funs, by_name: by_name, width: width, depth: 6, budget: 2_000}

        case sym_eval(body, env, ctx) do
          {:ok, row} -> {:cont, [norm_row(row, width) | acc]}
          :no -> {:halt, :no}
        end
      end)

    case rows do
      :no ->
        :no

      rev ->
        case unify_rows(Enum.reverse(rev), width) do
          :no ->
            :no

          {op, table} ->
            if lit_agree?(funs, body, on, an, width, op, table, Map.new(caps)),
              do: {:ok, op, table},
              else: :no
        end
    end
  end

  defp lit_agree?(funs, body, on, an, width, op, table, caps) do
    accs = [0, 1, Muro.Word.residue(width, -1)]

    Enum.all?(accs, fn acc ->
      Enum.all?(0..255, fn b ->
        env = caps |> Map.put(on, {:word, :u8, b}) |> Map.put(an, {:word, width, acc})

        case Muro.IR.Eval.eval(funs, body, env, fuel: 8_000) do
          {:ok, {:word, ^width, got}} -> got == predict(op, width, acc, Enum.at(table, b))
          _ -> false
        end
      end)
    end)
  end

  defp predict(:replace, _w, _acc, t), do: t

  defp predict(op, w, acc, t) do
    case Muro.Word.step(op, [{:word, {:lit, w, acc}, []}, {:word, {:lit, w, t}, []}]) do
      {:ok, {:word, {:lit, ^w, n}, []}} -> n
      _ -> :mismatch
    end
  end

  defp norm_row({:c, {:word, w, n}}, w) when is_integer(n), do: {:rep, Muro.Word.residue(w, n)}
  defp norm_row({:s, :acc}, _w), do: :acc

  defp norm_row({:s, {:lin, op, n}}, w) when op in [:add, :xor, :or, :and] and is_integer(n),
    do: {:lin, op, Muro.Word.residue(w, n)}

  defp norm_row(_, _), do: :no

  defp unify_rows(rows, width) do
    cond do
      Enum.any?(rows, &(&1 == :no)) ->
        :no

      Enum.all?(rows, &match?({:rep, _}, &1)) ->
        vals = Enum.map(rows, fn {:rep, n} -> n end)
        if one_value?(vals), do: :no, else: {:replace, vals}

      true ->
        case lin_rows(rows, width) do
          {:ok, op, vals} -> if one_value?(vals), do: :no, else: {op, vals}
          :no -> :no
        end
    end
  end

  defp one_value?([v | rest]), do: Enum.all?(rest, &(&1 == v))
  defp one_value?(_), do: true

  defp lin_rows(rows, width) do
    ops =
      Enum.map(rows, fn
        {:lin, op, _} -> op
        :acc -> nil
        _ -> :bad
      end)

    cond do
      Enum.any?(ops, &(&1 == :bad)) ->
        :no

      true ->
        case ops |> Enum.reject(&is_nil/1) |> Enum.uniq() do
          [op] ->
            vals = Enum.map(rows, &row_delta(&1, op, width))
            if Enum.any?(vals, &is_nil/1), do: :no, else: {:ok, op, vals}

          _ ->
            :no
        end
    end
  end

  defp row_delta(:acc, op, width), do: id_delta(op, width)
  defp row_delta({:lin, op, n}, op, _width), do: n
  defp row_delta(_, _, _), do: nil

  defp id_delta(:and, w), do: Muro.Word.residue(w, -1)
  defp id_delta(_, _), do: 0

  defp emit_lit_table(op, table, width, z, bin, env, st) do
    cty = ctype(width, st.book, st.prefix)

    with {:ok, {pz, ez, zlay, st}} <- emit_ir(z, env, st, cty),
         {:ok, ez} <- fit_ok(ez, zlay, cty, st) do
      {accv, st} = news(st)
      {tab, st} = news(st)

      stmt =
        squash([
          pz,
          lit_table_c(tab, table),
          "#{String.trim(cty)} #{accv} = #{ez};",
          lit_steps(op, width, accv, tab, bin)
        ])

      {:ok, {stmt, accv, width, st}}
    end
  end

  defp lit_table_c(name, table) do
    {ty, show} =
      if Enum.all?(table, &(&1 <= 255)) do
        {"uint8_t", &Integer.to_string/1}
      else
        {"uint64_t", &"UINT64_C(#{&1})"}
      end

    "static const #{ty} #{name}[256] = {#{Enum.map_join(table, ", ", show)}};"
  end

  defp lit_steps(op, width, accv, tab, bin) do
    bin
    |> :binary.bin_to_list()
    |> Enum.map_join("\n", fn b ->
      cell = "#{tab}[#{b}]"

      rhs =
        if op == :replace do
          "(#{cty(width)})#{cell}"
        else
          lit_rhs(op, width, accv, "(#{cty(width)})#{cell}")
        end

      "#{accv} = #{rhs};"
    end)
  end

  defp lit_rhs(:add, width, accv, cell), do: wrap_bin(:add, width, accv, cell)

  defp lit_rhs(op, width, accv, cell) when op in [:xor, :or, :and],
    do: bit_bin(op, width, accv, cell)

  defp sym_eval(_tm, _env, %{budget: b}) when b <= 0, do: :no

  defp sym_eval(tm, env, ctx) do
    ctx = %{ctx | budget: ctx.budget - 1}

    if depends_sym?(tm, env) do
      sym_open(tm, env, ctx)
    else
      case Muro.IR.Eval.eval(ctx.funs, tm, concrete_env(env), fuel: 4_000) do
        {:ok, v} -> {:ok, {:c, v}}
        _ -> :no
      end
    end
  end

  defp depends_sym?(tm, env) do
    Enum.any?(env, fn
      {n, {:s, _}} -> term_mentions?(tm, n)
      _ -> false
    end)
  end

  defp concrete_env(env) do
    Map.new(env, fn
      {n, {:c, v}} -> {n, v}
      {n, v} -> {n, v}
    end)
  end

  defp sym_open({:var, n}, env, _ctx) do
    case Map.get(env, n) do
      nil -> :no
      v -> {:ok, v}
    end
  end

  defp sym_open({:let, _x, :erased, _, _, b}, env, ctx), do: sym_eval(b, env, ctx)

  defp sym_open({:let, x, _, _, v, b}, env, ctx) do
    case sym_eval(v, env, ctx) do
      {:ok, val} -> sym_eval(b, Map.put(env, x, val), ctx)
      :no -> :no
    end
  end

  defp sym_open({:match, s, arms}, env, ctx) when is_list(arms), do: sym_match(s, arms, env, ctx)

  defp sym_open({:match, s, _k, arms}, env, ctx) when is_list(arms),
    do: sym_match(s, arms, env, ctx)

  defp sym_open({:wrd, _k, op, args}, env, ctx), do: sym_word(op, args, env, ctx)

  defp sym_open({:call, f, args}, env, ctx) when is_binary(f), do: sym_call(f, args, env, ctx)
  defp sym_open({:inout, f, args}, env, ctx), do: sym_open({:call, f, args}, env, ctx)
  defp sym_open(_, _, _), do: :no

  defp sym_match(scrut, arms, env, ctx) do
    case sym_eval(scrut, env, ctx) do
      {:ok, {:c, v}} ->
        case sym_shape(v) do
          {tag, fields} when is_list(fields) ->
            case Enum.find(arms, fn {:arm, c, _, _} -> c == tag end) do
              {:arm, _, names, body} when length(names) == length(fields) ->
                bound = Map.new(Enum.zip(names, Enum.map(fields, &{:c, &1})))
                sym_eval(body, Map.merge(env, bound), ctx)

              _ ->
                :no
            end

          _ ->
            :no
        end

      _ ->
        :no
    end
  end

  defp sym_shape({:nat, 0}), do: {"zero", []}
  defp sym_shape({:nat, n}) when is_integer(n) and n > 0, do: {"suc", [{:nat, n - 1}]}
  defp sym_shape({:con, _, c, fs}) when is_list(fs), do: {c, fs}
  defp sym_shape(true), do: {"wtrue", []}
  defp sym_shape(false), do: {"wfalse", []}
  defp sym_shape({:some, v}), do: {"wsome", [v]}
  defp sym_shape(:none), do: {"wnone", []}
  defp sym_shape(_), do: :no

  defp sym_word(op, args, env, ctx) do
    case sym_list(args, env, ctx) do
      {:ok, vals} -> combine_word(op, vals, ctx)
      :no -> :no
    end
  end

  defp sym_list(args, env, ctx) do
    Enum.reduce_while(args, {:ok, []}, fn a, {:ok, acc} ->
      case sym_eval(a, env, ctx) do
        {:ok, v} -> {:cont, {:ok, [v | acc]}}
        :no -> {:halt, :no}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      :no -> :no
    end
  end

  defp combine_word(op, vals, ctx) do
    if Enum.all?(vals, &match?({:c, _}, &1)) do
      case eval_word(op, vals) do
        {:ok, v} -> {:ok, {:c, v}}
        :no -> :no
      end
    else
      combine_sym(op, vals, ctx.width)
    end
  end

  defp combine_sym(:add, [{:s, f}, {:c, {:word, _, n}}], w), do: lin_add(f, n, w)
  defp combine_sym(:add, [{:c, {:word, _, n}}, {:s, f}], w), do: lin_add(f, n, w)

  defp combine_sym(:sub, [{:s, f}, {:c, {:word, _, n}}], w),
    do: lin_add(f, Muro.Word.residue(w, -n), w)

  defp combine_sym(op, [{:s, f}, {:c, {:word, _, n}}], w) when op in [:xor, :or, :and],
    do: lin_bit(op, f, n, w)

  defp combine_sym(op, [{:c, {:word, _, n}}, {:s, f}], w) when op in [:xor, :or, :and],
    do: lin_bit(op, f, n, w)

  defp combine_sym(_, _, _), do: :no

  defp lin_add(form, n, width) do
    n = Muro.Word.residue(width, n)

    case form do
      :acc -> {:ok, {:s, {:lin, :add, n}}}
      {:lin, :add, m} -> {:ok, {:s, {:lin, :add, Muro.Word.residue(width, m + n)}}}
      _ -> :no
    end
  end

  defp lin_bit(op, form, n, width) do
    n = Muro.Word.residue(width, n)

    case form do
      :acc ->
        {:ok, {:s, {:lin, op, n}}}

      {:lin, ^op, m} ->
        {:ok, {:s, {:lin, op, bit_fold(op, m, n, width)}}}

      _ ->
        :no
    end
  end

  defp bit_fold(:xor, m, n, w), do: Muro.Word.residue(w, Bitwise.bxor(m, n))
  defp bit_fold(:or, m, n, w), do: Muro.Word.residue(w, Bitwise.bor(m, n))
  defp bit_fold(:and, m, n, w), do: Muro.Word.residue(w, Bitwise.band(m, n))

  defp sym_call(name, args, env, ctx) do
    with %{} = fun <- Map.get(ctx.by_name, name),
         true <- ctx.depth > 0,
         {:ok, vals} <- sym_list(args, env, ctx),
         true <- length(fun.params) == length(vals) do
      env2 =
        fun.params
        |> Enum.zip(vals)
        |> Map.new(fn {p, v} -> {IR.param_name(p), v} end)

      if Enum.all?(vals, &match?({:c, _}, &1)) do
        case Muro.IR.Eval.eval(ctx.funs, fun.body, concrete_env(env2), fuel: 4_000) do
          {:ok, v} -> {:ok, {:c, v}}
          _ -> :no
        end
      else
        sym_eval(fun.body, env2, %{ctx | depth: ctx.depth - 1})
      end
    else
      _ -> :no
    end
  end

  defp eval_word(op, vals) do
    args =
      Enum.map(vals, fn
        {:c, {:word, k, n}} when is_integer(n) -> {:word, {:lit, k, n}, []}
        {:c, {:nat, n}} when is_integer(n) and n >= 0 -> {:nat, n}
        _ -> :bad
      end)

    if Enum.any?(args, &(&1 == :bad)) do
      :no
    else
      case Muro.Word.step(op, args) do
        {:ok, {:word, {:lit, k, n}, []}} -> {:ok, {:word, k, n}}
        {:ok, {:word, true, []}} -> {:ok, true}
        {:ok, {:word, false, []}} -> {:ok, false}
        {:ok, {:word, :none, []}} -> {:ok, :none}
        {:ok, {:word, :some, [{:word, {:lit, k, n}, []}]}} -> {:ok, {:some, {:word, k, n}}}
        _ -> :no
      end
    end
  end

  defp term_mentions?({:var, n}, n), do: true

  defp term_mentions?(t, n) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&term_mentions?(&1, n))

  defp term_mentions?(t, n) when is_list(t), do: Enum.any?(t, &term_mentions?(&1, n))
  defp term_mentions?(_, _), do: false

  defp term_heavy?({:loop, _, _, _, _, _, _, _, _}), do: true
  defp term_heavy?({:bfold, _, _, _, _}), do: true
  defp term_heavy?({:stream, _, _, _}), do: true
  defp term_heavy?(t) when is_tuple(t), do: t |> Tuple.to_list() |> Enum.any?(&term_heavy?/1)
  defp term_heavy?(t) when is_list(t), do: Enum.any?(t, &term_heavy?/1)
  defp term_heavy?(_), do: false

  defp term_nodes(t) when is_tuple(t), do: 1 + term_nodes(Tuple.to_list(t))
  defp term_nodes(t) when is_list(t), do: Enum.reduce(t, 0, fn x, a -> a + term_nodes(x) end)
  defp term_nodes(_), do: 0

  # `sliceUntil` and `sliceAfter` of a short literal, or of a sub-slice
  # whose length is a small constant, compare the octets in place.
  # Empty input, a missing octet, and an octet at either end match
  # `muro__slice_until` and `muro__slice_after`. A longer slice still
  # calls those, and they still call `memchr`.
  defp tiny_bound?({:byt, bin}) when is_binary(bin), do: byte_size(bin) <= @scan_max

  defp tiny_bound?({:bsub, _s, _off, len}) do
    case const_len(len) do
      {:ok, n} -> n <= @scan_max
      _ -> false
    end
  end

  defp tiny_bound?(_), do: false

  defp emit_open_scan(kind, s, b, env, st) do
    with {:ok, {ps, es, _, st}} <- emit_ir(s, env, st, slice_ty()),
         {:ok, {pb, eb, _, st}} <- emit_ir(b, env, st, "uint8_t ") do
      {sv, st} = news(st)
      {bv, st} = news(st)
      {iv, st} = news(st)
      {out, st} = news(st)

      stmt =
        squash([
          ps,
          pb,
          "#{g("slice")} #{sv} = #{es};",
          "uint8_t #{bv} = #{eb};",
          "size_t #{iv} = 0;",
          "#{g("slice")} #{out};",
          open_scan(kind, sv, bv, iv, out)
        ])

      {:ok, {stmt, out, :slice, st}}
    end
  end

  defp open_scan(:until, sv, bv, iv, out) do
    sl = g("slice")

    """
    while (#{iv} < #{sv}.n && #{sv}.p[#{iv}] != #{bv}) #{iv}++;
    if (#{iv} == #{sv}.n) #{out} = #{sv};
    else #{out} = (#{sl}){#{sv}.p, #{iv}};
    """
  end

  defp open_scan(:after, sv, bv, iv, out) do
    sl = g("slice")
    emp = g("slice_empty")

    """
    if (#{sv}.n == 0) {
      #{out} = #{emp}();
    } else {
      while (#{iv} < #{sv}.n && #{sv}.p[#{iv}] != #{bv}) #{iv}++;
      if (#{iv} == #{sv}.n) #{out} = #{emp}();
      else #{out} = (#{sl}){#{sv}.p + #{iv} + 1, #{sv}.n - #{iv} - 1};
    }
    """
  end

  defp needle_table(z, body, on, an, st) do
    funs = Map.values(st.funs)

    with {:ok, {:word, :u64, 0}} <- Muro.IR.Eval.eval(funs, z, %{}, fuel: 8_000),
         true <- index_plain?(st.funs, body, on, an),
         {:ok, delta, accept} <- probe_states(funs, body, on, an),
         {:ok, bytes} <- chain_needle(delta, accept),
         true <- border_matches?(bytes, delta, accept) do
      {:ok, bytes, delta, accept}
    else
      _ -> :no
    end
  end

  defp probe_states(funs, body, on, an) do
    walk_states([0], MapSet.new(), %{}, nil, funs, body, on, an)
  end

  defp walk_states([], _seen, _delta, nil, _funs, _body, _on, _an), do: :no

  defp walk_states([], _seen, delta, accept, _funs, _body, _on, _an),
    do: {:ok, delta, accept}

  defp walk_states([s | rest], seen, delta, accept, funs, body, on, an) do
    cond do
      s > 7 or MapSet.member?(seen, s) ->
        walk_states(rest, seen, delta, accept, funs, body, on, an)

      true ->
        seen = MapSet.put(seen, s)

        case classify_state(s, funs, body, on, an) do
          :no ->
            :no

          :absorb ->
            if accept == nil do
              walk_states(rest, seen, delta, s, funs, body, on, an)
            else
              :no
            end

          {:move, map} ->
            delta = Enum.reduce(map, delta, fn {b, n}, d -> Map.put(d, {s, b}, n) end)
            more = map |> Map.values() |> Enum.uniq()
            walk_states(rest ++ more, seen, delta, accept, funs, body, on, an)
        end
    end
  end

  # One index is not enough. A step gated on that index matches the
  # border table there and nowhere else, and the scan would disagree
  # with the byte loop. The low three bits, and whether the state
  # absorbs, have to be the same at every probed index. A move advances
  # the high bits by exactly one.
  @probe_indices [0, 1, 5, 40]

  defp classify_state(s, funs, body, on, an) do
    Enum.reduce_while(@probe_indices, :start, fn ix, prev ->
      case classify_at(s, funs, body, on, an, ix) do
        :no -> {:halt, :no}
        class when prev == :start -> {:cont, class}
        ^prev -> {:cont, prev}
        _ -> {:halt, :no}
      end
    end)
    |> case do
      :start -> :no
      class -> class
    end
  end

  defp classify_at(s, funs, body, on, an, ix) do
    acc = Bitwise.bor(Bitwise.band(s, 7), Bitwise.bsl(ix, 3))

    0..255
    |> Enum.reduce_while({:same, %{}}, fn b, {mode, map} ->
      case probe_step(funs, body, on, an, b, acc) do
        {:ok, ^acc} ->
          if mode == :move, do: {:halt, :no}, else: {:cont, {:same, map}}

        {:ok, r} ->
          next = Bitwise.band(r, 7)

          if Bitwise.bsr(r, 3) == ix + 1 and mode in [:same, :move] do
            {:cont, {:move, Map.put(map, b, next)}}
          else
            {:halt, :no}
          end

        :no ->
          {:halt, :no}
      end
    end)
    |> case do
      {:same, _} -> :absorb
      {:move, map} when map_size(map) == 256 -> {:move, map}
      _ -> :no
    end
  end

  defp probe_step(funs, body, on, an, byte, acc) do
    env = %{on => {:word, :u8, byte}, an => {:word, :u64, acc}}

    case Muro.IR.Eval.eval(funs, body, env, fuel: 8_000) do
      {:ok, {:word, :u64, n}} when is_integer(n) and n >= 0 -> {:ok, n}
      _ -> :no
    end
  end

  # The high bits of the accumulator are the index. A pass-through
  # reads them only to add one and pack them back (`endIx`, `+ 1`,
  # `packEnd`), and a condition never reads them. The value packed
  # beside them depends on the low three bits, the octet, and
  # constants. Returning the accumulator unchanged is the absorbing
  # state. Anything else, including a term this walk does not know,
  # is not a pass-through.
  defp index_plain?(funs, body, on, an) when is_map(funs) do
    st = %{fuel: 8_000, depth: 0, cache: %{}}

    case abs_ev(funs, body, %{on => :byte, an => :acc}, st) do
      {:ok, v, _} -> v in [:acc, :packed, :step]
      :no -> false
    end
  end

  defp abs_ev(_funs, _tm, _env, %{fuel: fuel}) when fuel <= 0, do: :no

  defp abs_ev(funs, tm, env, st), do: abs_term(funs, tm, env, %{st | fuel: st.fuel - 1})

  defp abs_term(_funs, {:var, x}, env, st) do
    case Map.fetch(env, x) do
      {:ok, v} -> {:ok, v, st}
      :error -> :no
    end
  end

  defp abs_term(_funs, :ze, _env, st), do: {:ok, {:k, 0}, st}

  defp abs_term(_funs, {:nat, n}, _env, st) when is_integer(n) and n >= 0,
    do: {:ok, {:k, n}, st}

  defp abs_term(funs, {:su, t}, env, st) do
    case abs_ev(funs, t, env, st) do
      {:ok, {:k, n}, st} -> {:ok, {:k, n + 1}, st}
      _ -> :no
    end
  end

  defp abs_term(funs, {:let, x, _lay, _g, val, body}, env, st) when is_binary(x) do
    case abs_ev(funs, val, env, st) do
      {:ok, v, st} -> abs_ev(funs, body, Map.put(env, x, v), st)
      :no -> :no
    end
  end

  defp abs_term(funs, {:let, x, lay, val, body}, env, st) when is_binary(x),
    do: abs_term(funs, {:let, x, lay, :reuse, val, body}, env, st)

  defp abs_term(funs, {:call, name, args}, env, st) do
    with {:ok, vs, st} <- abs_list(funs, args, env, st),
         %{} = fun <- Map.get(funs, name),
         true <- st.depth < 12,
         true <- length(fun.params) == length(vs) do
      key = {name, vs}

      case Map.get(st.cache, key) do
        :pending ->
          :no

        v when v != nil ->
          {:ok, v, st}

        nil ->
          bound =
            fun.params
            |> Enum.zip(vs)
            |> Map.new(fn {p, v} -> {param_nm(p), v} end)

          inner = %{st | depth: st.depth + 1, cache: Map.put(st.cache, key, :pending)}

          case abs_ev(funs, fun.body, bound, inner) do
            {:ok, v, st3} ->
              {:ok, v, %{st3 | depth: st.depth, cache: Map.put(st3.cache, key, v)}}

            :no ->
              :no
          end
      end
    else
      _ -> :no
    end
  end

  defp abs_term(funs, {:inout, name, args}, env, st),
    do: abs_term(funs, {:call, name, args}, env, st)

  defp abs_term(funs, {:match, scrut, arms}, env, st) when is_list(arms) do
    case abs_ev(funs, scrut, env, st) do
      {:ok, v, st} -> abs_match(funs, v, arms, env, st)
      :no -> :no
    end
  end

  defp abs_term(funs, {:match, scrut, _lay, arms}, env, st) when is_list(arms),
    do: abs_term(funs, {:match, scrut, arms}, env, st)

  defp abs_term(funs, {:wrd, _k, op, args}, env, st) do
    case abs_list(funs, args, env, st) do
      {:ok, vs, st} ->
        case abs_wrd(op, vs) do
          :no -> :no
          v -> {:ok, v, st}
        end

      :no ->
        :no
    end
  end

  defp abs_term(funs, {:con, data, ctor, ts}, env, st) do
    case abs_list(funs, ts, env, st) do
      {:ok, vs, st} -> {:ok, {:con, data, ctor, vs}, st}
      :no -> :no
    end
  end

  defp abs_term(_funs, _tm, _env, _st), do: :no

  defp abs_list(funs, ts, env, st) do
    Enum.reduce_while(ts, {:ok, [], st}, fn t, {:ok, acc, st} ->
      case abs_ev(funs, t, env, st) do
        {:ok, v, st} -> {:cont, {:ok, [v | acc], st}}
        :no -> {:halt, :no}
      end
    end)
    |> case do
      {:ok, vs, st} -> {:ok, Enum.reverse(vs), st}
      :no -> :no
    end
  end

  defp param_nm({n, _, _}), do: n
  defp param_nm({n, _}), do: n

  defp abs_match(_funs, :bool_ix, _arms, _env, _st), do: :no
  defp abs_match(_funs, :taint, _arms, _env, _st), do: :no

  defp abs_match(funs, :bool_ok, arms, env, st),
    do: abs_both(funs, arms, "wtrue", "wfalse", env, st)

  defp abs_match(funs, true, arms, env, st), do: abs_arm(funs, arms, "wtrue", [], env, st)
  defp abs_match(funs, false, arms, env, st), do: abs_arm(funs, arms, "wfalse", [], env, st)

  defp abs_match(funs, {:either_con, "Bool"}, arms, env, st),
    do: abs_both(funs, arms, "true", "false", env, st)

  defp abs_match(funs, {:con, _, ctor, fields}, arms, env, st),
    do: abs_arm(funs, arms, ctor, fields, env, st)

  defp abs_match(funs, {:some, v}, arms, env, st),
    do: abs_arm(funs, arms, "wsome", [v], env, st)

  defp abs_match(funs, :none, arms, env, st),
    do: abs_arm(funs, arms, "wnone", [], env, st)

  defp abs_match(_funs, _v, _arms, _env, _st), do: :no

  defp abs_both(funs, arms, a, b, env, st) do
    with {:arm, _, [], ba} <- Enum.find(arms, fn {:arm, c, _, _} -> c == a end),
         {:arm, _, [], bb} <- Enum.find(arms, fn {:arm, c, _, _} -> c == b end),
         {:ok, va, st} <- abs_ev(funs, ba, env, st),
         {:ok, vb, st} <- abs_ev(funs, bb, env, st),
         {:ok, joined} <- abs_join(va, vb) do
      {:ok, joined, st}
    else
      _ -> :no
    end
  end

  defp abs_arm(funs, arms, ctor, fields, env, st) do
    case Enum.find(arms, fn {:arm, c, _, _} -> c == ctor end) do
      {:arm, _, names, body} when length(names) == length(fields) ->
        env =
          names
          |> Enum.zip(fields)
          |> Enum.reduce(env, fn {n, f}, e -> Map.put(e, n, f) end)

        abs_ev(funs, body, env, st)

      _ ->
        :no
    end
  end

  defp abs_join(v, v), do: {:ok, v}
  defp abs_join(:acc, :packed), do: {:ok, :step}
  defp abs_join(:packed, :acc), do: {:ok, :step}
  defp abs_join(:step, :acc), do: {:ok, :step}
  defp abs_join(:acc, :step), do: {:ok, :step}
  defp abs_join(:step, :packed), do: {:ok, :step}
  defp abs_join(:packed, :step), do: {:ok, :step}
  defp abs_join(true, false), do: {:ok, :bool_ok}
  defp abs_join(false, true), do: {:ok, :bool_ok}
  defp abs_join(:bool_ok, v) when v in [true, false, :bool_ok], do: {:ok, :bool_ok}
  defp abs_join(v, :bool_ok) when v in [true, false], do: {:ok, :bool_ok}
  defp abs_join({:k, a}, {:k, b}) when a in 0..7 and b in 0..7, do: {:ok, :low3}
  defp abs_join({:k, a}, :low3) when a in 0..7, do: {:ok, :low3}
  defp abs_join(:low3, {:k, a}) when a in 0..7, do: {:ok, :low3}
  defp abs_join({:con, d, _, []}, {:con, d, _, []}), do: {:ok, {:either_con, d}}
  defp abs_join({:either_con, d}, {:con, d, _, []}), do: {:ok, {:either_con, d}}
  defp abs_join({:con, d, _, []}, {:either_con, d}), do: {:ok, {:either_con, d}}
  defp abs_join(_, _), do: :no

  defp abs_wrd({:lit, _k, n}, []) when is_integer(n) and n >= 0, do: {:k, n}
  defp abs_wrd(true, []), do: true
  defp abs_wrd(false, []), do: false
  defp abs_wrd(:none, []), do: :none
  defp abs_wrd(:some, [v]), do: {:some, v}
  defp abs_wrd({:of, _}, [{:k, n}]), do: {:k, n}
  defp abs_wrd(:and, [a, b]), do: abs_and(a, b)
  defp abs_wrd(:or, [a, b]), do: abs_or(a, b)
  defp abs_wrd(:add, [a, b]), do: abs_add(a, b)
  defp abs_wrd(:mul, [a, b]), do: abs_mul(a, b)
  defp abs_wrd(:div, [a, b]), do: abs_div(a, b)
  defp abs_wrd(:eq, [a, b]), do: abs_cmp(a, b, :eq)
  defp abs_wrd(:lt, [a, b]), do: abs_cmp(a, b, :lt)
  defp abs_wrd(:le, [a, b]), do: abs_cmp(a, b, :le)
  defp abs_wrd(:shr, [a, n]), do: abs_shr(a, n)
  defp abs_wrd(:shl, [a, n]), do: abs_shl(a, n)
  defp abs_wrd(:not, [{:k, n}]), do: {:k, Bitwise.band(Bitwise.bnot(n), 0xFFFFFFFFFFFFFFFF)}
  defp abs_wrd(_op, _vs), do: :no

  defp abs_and({:k, a}, {:k, b}), do: {:k, Bitwise.band(a, b)}
  defp abs_and(:acc, {:k, m}) when m in 0..7, do: :low3
  defp abs_and({:k, m}, :acc) when m in 0..7, do: :low3
  defp abs_and(:low3, {:k, _}), do: :low3
  defp abs_and({:k, _}, :low3), do: :low3
  defp abs_and(:low3, :low3), do: :low3
  defp abs_and(:low3, :byte), do: :low3
  defp abs_and(:byte, :low3), do: :low3
  defp abs_and(:byte, {:k, m}) when m in 0..7, do: :low3
  defp abs_and({:k, m}, :byte) when m in 0..7, do: :low3
  defp abs_and(:pure, {:k, m}) when m in 0..7, do: :low3
  defp abs_and({:k, m}, :pure) when m in 0..7, do: :low3
  defp abs_and(:packed, {:k, m}) when m in 0..7, do: :low3
  defp abs_and({:k, m}, :packed) when m in 0..7, do: :low3
  defp abs_and(:hipack, {:k, m}) when m in 0..7, do: {:k, 0}
  defp abs_and({:k, m}, :hipack) when m in 0..7, do: {:k, 0}
  defp abs_and(_, _), do: :no

  defp abs_or({:k, a}, {:k, b}), do: {:k, Bitwise.bor(a, b)}
  defp abs_or(:low3, :hipack), do: :packed
  defp abs_or(:hipack, :low3), do: :packed
  defp abs_or({:k, n}, :hipack) when n in 0..7, do: :packed
  defp abs_or(:hipack, {:k, n}) when n in 0..7, do: :packed
  defp abs_or(:low3, :low3), do: :low3
  defp abs_or({:k, n}, :low3) when n in 0..7, do: :low3
  defp abs_or(:low3, {:k, n}) when n in 0..7, do: :low3
  defp abs_or(_, _), do: :no

  defp abs_add({:k, a}, {:k, b}), do: {:k, Bitwise.band(a + b, 0xFFFFFFFFFFFFFFFF)}
  defp abs_add(:ix, {:k, 1}), do: :ix1
  defp abs_add({:k, 1}, :ix), do: :ix1
  defp abs_add(:low3, {:k, n}) when n in 0..7, do: :pure
  defp abs_add({:k, n}, :low3) when n in 0..7, do: :pure
  defp abs_add(:pure, {:k, _}), do: :pure
  defp abs_add({:k, _}, :pure), do: :pure
  defp abs_add(:byte, {:k, _}), do: :pure
  defp abs_add({:k, _}, :byte), do: :pure
  defp abs_add(_, _), do: :no

  defp abs_mul({:k, a}, {:k, b}), do: {:k, Bitwise.band(a * b, 0xFFFFFFFFFFFFFFFF)}
  defp abs_mul(:ix1, {:k, 8}), do: :hipack
  defp abs_mul({:k, 8}, :ix1), do: :hipack
  defp abs_mul(_, _), do: :no

  defp abs_div(_a, {:k, 0}), do: :none
  defp abs_div({:k, n}, {:k, d}) when d > 0, do: {:some, {:k, div(n, d)}}
  defp abs_div(:acc, {:k, 8}), do: {:some, :ix}
  defp abs_div(:packed, {:k, 8}), do: {:some, :ix1}
  defp abs_div(:hipack, {:k, 8}), do: {:some, :ix1}
  defp abs_div(:low3, {:k, d}) when d >= 8, do: {:some, {:k, 0}}
  defp abs_div(:byte, {:k, d}) when d > 0, do: {:some, :pure}
  defp abs_div(:pure, {:k, d}) when d > 0, do: {:some, :pure}
  defp abs_div(_, _), do: :no

  defp abs_cmp({:k, a}, {:k, b}, :eq), do: a == b
  defp abs_cmp({:k, a}, {:k, b}, :lt), do: a < b
  defp abs_cmp({:k, a}, {:k, b}, :le), do: a <= b

  defp abs_cmp(a, b, _op) do
    if idx_dep?(a) or idx_dep?(b), do: :bool_ix, else: :bool_ok
  end

  defp abs_shr(:acc, {:k, 3}), do: :ix
  defp abs_shr(:packed, {:k, 3}), do: :ix1
  defp abs_shr(:hipack, {:k, 3}), do: :ix1
  defp abs_shr({:k, n}, {:k, s}) when s in 0..63, do: {:k, Bitwise.bsr(n, s)}
  defp abs_shr(_, _), do: :no

  defp abs_shl(:ix1, {:k, 3}), do: :hipack

  defp abs_shl({:k, n}, {:k, s}) when s in 0..63,
    do: {:k, Bitwise.band(Bitwise.bsl(n, s), 0xFFFFFFFFFFFFFFFF)}

  defp abs_shl(_, _), do: :no

  defp idx_dep?(v) when v in [:acc, :ix, :ix1, :hipack, :packed, :step, :taint, :bool_ix],
    do: true

  defp idx_dep?({:some, v}), do: idx_dep?(v)
  defp idx_dep?(_), do: false

  defp chain_needle(delta, accept) when is_integer(accept) and accept >= 2 and accept <= 7 do
    0..(accept - 1)
    |> Enum.reduce_while([], fn s, acc ->
      bytes = for b <- 0..255, Map.get(delta, {s, b}) == s + 1, do: b

      case bytes do
        [b] -> {:cont, acc ++ [b]}
        _ -> {:halt, :no}
      end
    end)
    |> case do
      bytes when is_list(bytes) and length(bytes) == accept -> {:ok, bytes}
      _ -> :no
    end
  end

  defp chain_needle(_delta, _accept), do: :no

  # `pi` is the border table of the needle. Every reached state has to
  # be that automaton, including a byte that is not the next octet of
  # the needle.
  defp border_matches?(bytes, delta, accept) do
    pi = prefix_borders(bytes)

    covered =
      Enum.all?(0..(accept - 1), fn s -> Enum.all?(0..255, &Map.has_key?(delta, {s, &1})) end)

    covered and
      Enum.all?(delta, fn {{s, b}, n} ->
        s <= accept and border_step(bytes, pi, s, b) == n
      end)
  end

  defp prefix_borders(bytes) do
    m = length(bytes)

    {pi, _} =
      Enum.reduce(1..max(m - 1, 0)//1, {%{0 => 0}, 0}, fn q, {pi, k} ->
        k = drop_border(bytes, pi, k, q)
        k = if Enum.at(bytes, k) == Enum.at(bytes, q), do: k + 1, else: k
        {Map.put(pi, q, k), k}
      end)

    pi
  end

  defp drop_border(bytes, pi, k, q) when k > 0 do
    if Enum.at(bytes, k) == Enum.at(bytes, q),
      do: k,
      else: drop_border(bytes, pi, Map.fetch!(pi, k - 1), q)
  end

  defp drop_border(_bytes, _pi, 0, _q), do: 0

  # The step walks borders against the octet just read. `drop_border/4`
  # walks them against a later needle index, which is how `pi` is built.
  defp fall_border(bytes, pi, k, b) when k > 0 do
    if Enum.at(bytes, k) == b,
      do: k,
      else: fall_border(bytes, pi, Map.fetch!(pi, k - 1), b)
  end

  defp fall_border(_bytes, _pi, 0, _b), do: 0

  defp border_step(bytes, pi, s, b) do
    if s == length(bytes) do
      s
    else
      s = fall_border(bytes, pi, s, b)
      if s < length(bytes) and Enum.at(bytes, s) == b, do: s + 1, else: s
    end
  end

  defp needle_c(bytes, delta, accept, accv, cur, lab) do
    len = length(bytes)
    b0 = hd(bytes)
    stride = 16 - (len - 1)
    hit = lab <> "_hit"
    done = lab <> "_done"
    tail = len - 1

    """
    {
      const uint8_t *p = #{cur}.p;
      size_t n = #{cur}.n;
      const uint8_t *hit = 0;
      if (n >= #{len}) {
    #if defined(__SSE2__)
        const __m128i v0 = _mm_set1_epi8((char)#{b0});
        const uint8_t *q = p;
        const uint8_t *end = p + n;
        while ((size_t)(end - q) >= 16) {
          __m128i v;
          unsigned bits;
          memcpy(&v, q, 16);
          bits = (unsigned)_mm_movemask_epi8(_mm_cmpeq_epi8(v, v0));
          while (bits) {
            unsigned i = (unsigned)__builtin_ctz(bits);
            if ((size_t)(q - p) + i + #{len} <= n && #{sse_verify(bytes)}) {
              hit = q + i;
              goto #{hit};
            }
            bits &= bits - 1;
          }
          q += #{stride};
        }
        while (q + #{len} <= end) {
          if (#{scalar_verify(bytes)}) { hit = q; goto #{hit}; }
          q++;
        }
    #else
        const uint8_t *q = p;
        const uint8_t *end = p + n;
        while (q + #{len} <= end) {
          if (#{scalar_verify(bytes)}) { hit = q; goto #{hit}; }
          q++;
        }
    #endif
      }
      {
        size_t i;
        size_t start;
        unsigned st;
        uint8_t b;
        start = n > #{tail} ? n - #{tail} : 0;
        st = 0;
        for (i = start; i < n; i++) {
          b = p[i];
          #{miss_switch(delta, accept)}
          if (st == #{accept}) {
            #{accv} = ((uint64_t)#{accept}) | ((uint64_t)(i + 1) << 3);
            goto #{done};
          }
        }
        #{accv} = ((uint64_t)st) | ((uint64_t)n << 3);
        goto #{done};
      }
    #{hit}:
      #{accv} = ((uint64_t)#{accept}) | ((uint64_t)((size_t)(hit - p) + #{len}) << 3);
    #{done}:
      ;
    }
    """
  end

  defp sse_verify([_b]), do: "1"

  defp sse_verify(bytes) do
    bytes
    |> Enum.drop(1)
    |> Enum.with_index(1)
    |> Enum.map_join(" && ", fn {b, i} -> "q[i + #{i}] == #{b}" end)
  end

  defp scalar_verify(bytes) do
    bytes
    |> Enum.with_index()
    |> Enum.map_join(" && ", fn {b, i} -> "q[#{i}] == #{b}" end)
  end

  defp miss_switch(delta, accept) do
    arms =
      Enum.map(0..(accept - 1), fn s ->
        "case #{s}: { #{miss_arm(delta, s)} break; }"
      end)

    """
    switch (st) {
    #{Enum.join(arms, "\n")}
    case #{accept}: break;
    default: st = 0; break;
    }
    """
    |> String.trim()
  end

  defp miss_arm(delta, s) do
    groups = Enum.group_by(0..255, fn b -> Map.fetch!(delta, {s, b}) end)
    {default, _} = Enum.max_by(groups, fn {_n, bs} -> length(bs) end)

    specials =
      groups
      |> Enum.reject(fn {n, _} -> n == default end)
      |> Enum.sort_by(fn {n, _} -> n end)

    cond do
      specials == [] ->
        "st = #{default};"

      true ->
        chain =
          specials
          |> Enum.with_index()
          |> Enum.map_join(" ", fn {{n, bs}, i} ->
            kw = if i == 0, do: "if", else: "else if"
            test = Enum.map_join(bs, " || ", fn b -> "b == #{b}" end)
            "#{kw} (#{test}) st = #{n};"
          end)

        chain <> " else st = #{default};"
    end
  end

  # A byte the step returns the accumulator for is inert. When every
  # inert byte is outside a set of one, two, or three constants, the
  # loop may jump to the next byte in that set and run the body once
  # there. The index is the distance from the slice the fold was given,
  # so moving the cursor keeps it. A false hit is an earlier byte, and
  # the body is the identity on it, so the loop still moves forward.
  # Anything the walk cannot read (an unconstrained change, a test it
  # does not know, an empty set, a set larger than three) keeps today's
  # loop. The predicates are recognised by their bodies, not their names.
  defp inert_skip(body, oct, acc, cur, st) do
    case hot_bytes(body, oct, acc, st.funs) do
      :no ->
        {"", st}

      {:ok, ks} ->
        {hit, st} = news(st)
        {sk, st} = news(st)
        sl = g("slice")

        src =
          [
            "{",
            "const uint8_t *#{hit} = #{find_call(ks, cur)};",
            "size_t #{sk} = (size_t)(#{hit} - #{cur}.p);",
            "#{cur} = (#{sl}){#{hit}, #{cur}.n - #{sk}};",
            "}",
            "if (#{cur}.n == 0) break;"
          ]
          |> Enum.join("\n")

        {src, st}
    end
  end

  defp find_call([k], cur), do: "#{g("find2")}(#{cur}.p, #{cur}.n, #{k}, #{k})"

  defp find_call([a, b], cur), do: "#{g("find2")}(#{cur}.p, #{cur}.n, #{a}, #{b})"

  defp find_call([a, b, c], cur), do: "#{g("find3")}(#{cur}.p, #{cur}.n, #{a}, #{b}, #{c})"

  defp hot_bytes(body, oct, acc, funs) do
    case follow_step(body, oct, acc, funs, 0) do
      {:ok, set} ->
        ks = set |> MapSet.to_list() |> Enum.sort()

        if ks != [] and length(ks) <= 3 and Enum.all?(ks, &(&1 in 0..255)),
          do: {:ok, ks},
          else: :no

      :no ->
        :no
    end
  end

  # Follow a tail call that passes the octet and the accumulator once
  # each, into that callee, and then read the body. A `let` that binds
  # neither is substituted first. Four hops is enough for a fold that
  # names its step; past that the byte loop stays.
  defp follow_step(tm, oct, acc, funs, depth) do
    case peel_lets(tm, oct, acc) do
      :no ->
        :no

      {:ok, {:call, f, args}} ->
        descend_step(f, args, oct, acc, funs, depth)

      {:ok, {:inout, f, args}} ->
        descend_step(f, args, oct, acc, funs, depth)

      {:ok, other} ->
        walk_hot(other, oct, acc, empty_hot(), funs)
    end
  end

  defp descend_step(f, args, oct, acc, funs, depth) do
    with true <- depth < 4,
         %{} = fun <- Map.get(funs, f),
         {:ok, oct2, acc2} <- map_step_params(fun.params, args, oct, acc) do
      follow_step(fun.body, oct2, acc2, funs, depth + 1)
    else
      _ -> walk_hot({:call, f, args}, oct, acc, empty_hot(), funs)
    end
  end

  defp map_step_params(params, args, oct, acc) do
    pairs = Enum.zip(params, args)
    oct_ps = for {p, {:var, ^oct}} <- pairs, do: IR.param_name(p)
    acc_ps = for {p, {:var, ^acc}} <- pairs, do: IR.param_name(p)

    if length(oct_ps) == 1 and length(acc_ps) == 1 and hd(oct_ps) != hd(acc_ps) do
      {:ok, hd(oct_ps), hd(acc_ps)}
    else
      :no
    end
  end

  defp peel_lets({:let, x, _lay, _g, val, body}, oct, acc) do
    if x == oct or x == acc do
      :no
    else
      case peel_lets(body, oct, acc) do
        :no -> :no
        {:ok, inner} -> {:ok, subst_term(inner, x, val)}
      end
    end
  end

  defp peel_lets(tm, _oct, _acc), do: {:ok, tm}

  defp subst_term({:var, x}, x, val), do: val
  defp subst_term({:var, y}, _x, _val), do: {:var, y}

  defp subst_term({:let, z, lay, g, v, b}, x, val) do
    v = subst_term(v, x, val)
    if z == x, do: {:let, z, lay, g, v, b}, else: {:let, z, lay, g, v, subst_term(b, x, val)}
  end

  defp subst_term({:letp, a, b, e, body}, x, val) do
    e = subst_term(e, x, val)

    if x in [a, b],
      do: {:letp, a, b, e, body},
      else: {:letp, a, b, e, subst_term(body, x, val)}
  end

  defp subst_term({:match, scrut, arms}, x, val) when is_list(arms) do
    {:match, subst_term(scrut, x, val), subst_arms(arms, x, val)}
  end

  defp subst_term({:match, scrut, lay, arms}, x, val) when is_list(arms) do
    {:match, subst_term(scrut, x, val), lay, subst_arms(arms, x, val)}
  end

  defp subst_term(t, x, val) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.map(&subst_term(&1, x, val)) |> List.to_tuple()
  end

  defp subst_term(t, x, val) when is_list(t), do: Enum.map(t, &subst_term(&1, x, val))
  defp subst_term(t, _x, _val), do: t

  defp subst_arms(arms, x, val) do
    Enum.map(arms, fn
      {:arm, c, names, tm} = arm ->
        if is_list(names) and x in names, do: arm, else: {:arm, c, names, subst_term(tm, x, val)}

      other ->
        subst_term(other, x, val)
    end)
  end

  defp empty_hot, do: %{eq: nil, neq: MapSet.new(), inset: MapSet.new()}

  # `{:ok, set}` is the bytes a non-identity leaf may see. `:no` means
  # some leaf is reachable with no finite byte, so the fold is not a
  # search for a short set.
  defp walk_hot({:var, name}, _oct, acc, _c, _funs) when name == acc, do: {:ok, MapSet.new()}

  defp walk_hot({:let, x, _lay, _g, val, body}, oct, acc, c, funs) do
    if x == oct or x == acc do
      :no
    else
      walk_hot(subst_term(body, x, val), oct, acc, c, funs)
    end
  end

  defp walk_hot({:match, scrut, arms}, oct, acc, c, funs) when is_list(arms) do
    walk_match_arms(arms, classify(scrut, oct, funs), oct, acc, c, funs)
  end

  defp walk_hot({:match, scrut, _lay, arms}, oct, acc, c, funs) when is_list(arms) do
    walk_hot({:match, scrut, arms}, oct, acc, c, funs)
  end

  defp walk_hot(_tm, _oct, _acc, c, _funs), do: hot_leaf(c)

  defp walk_match_arms(arms, class, oct, acc, c, funs) do
    Enum.reduce_while(arms, {:ok, MapSet.new()}, fn arm, {:ok, accs} ->
      case arm_hot(arm, class, oct, acc, c, funs) do
        :no -> {:halt, :no}
        {:ok, s} -> {:cont, {:ok, MapSet.union(accs, s)}}
      end
    end)
  end

  defp arm_hot({:arm, ctor, binders, body}, class, oct, acc, c, funs) when is_list(binders) do
    if oct in binders or acc in binders do
      :no
    else
      case arm_constraint(class, ctor, c) do
        :dead -> {:ok, MapSet.new()}
        {:ok, c2} -> walk_hot(body, oct, acc, c2, funs)
      end
    end
  end

  defp arm_hot(_, _, _, _, _, _), do: :no

  defp arm_constraint({:bool_eq, k}, "true", c), do: put_eq(c, k)
  defp arm_constraint({:bool_eq, k}, "false", c), do: add_neq(c, k)
  defp arm_constraint({:bool_neq, k}, "true", c), do: add_neq(c, k)
  defp arm_constraint({:bool_neq, k}, "false", c), do: put_eq(c, k)
  defp arm_constraint({:and_byte, k}, "true", c), do: put_eq(c, k)
  defp arm_constraint({:and_byte, _k}, "false", c), do: {:ok, c}
  defp arm_constraint({:byte_in, ks}, "true", c), do: hot_in(c, ks)
  defp arm_constraint({:byte_in, ks}, "false", c), do: add_neq_all(c, ks)
  defp arm_constraint({:wbool_eq, k}, "wtrue", c), do: put_eq(c, k)
  defp arm_constraint({:wbool_eq, k}, "wfalse", c), do: add_neq(c, k)
  defp arm_constraint(_class, _ctor, c), do: {:ok, c}

  defp put_eq(%{eq: eq, neq: neq} = c, k) do
    cond do
      eq == k ->
        {:ok, c}

      eq == nil and not MapSet.member?(neq, k) ->
        {:ok, %{c | eq: k}}

      eq == :in and MapSet.member?(c.inset, k) and not MapSet.member?(neq, k) ->
        {:ok, %{c | eq: k}}

      true ->
        :dead
    end
  end

  defp add_neq(%{eq: k}, k) when is_integer(k), do: :dead

  defp add_neq(%{eq: :in, inset: inset, neq: neq} = c, k) do
    inset = MapSet.delete(inset, k)

    case MapSet.size(inset) do
      0 ->
        :dead

      1 ->
        {:ok, %{c | eq: hd(MapSet.to_list(inset)), inset: MapSet.new(), neq: MapSet.put(neq, k)}}

      _ ->
        {:ok, %{c | inset: inset, neq: MapSet.put(neq, k)}}
    end
  end

  defp add_neq(%{neq: neq} = c, k), do: {:ok, %{c | neq: MapSet.put(neq, k)}}

  defp add_neq_all(c, ks) do
    Enum.reduce_while(ks, {:ok, c}, fn k, {:ok, c} ->
      case add_neq(c, k) do
        :dead -> {:halt, :dead}
        {:ok, c2} -> {:cont, {:ok, c2}}
      end
    end)
  end

  defp hot_in(%{eq: eq, neq: neq, inset: inset} = c, ks) do
    ks = MapSet.difference(ks, neq)

    cond do
      is_integer(eq) and MapSet.member?(ks, eq) ->
        {:ok, c}

      is_integer(eq) ->
        :dead

      eq == :in ->
        both = MapSet.intersection(inset, ks)

        case MapSet.size(both) do
          0 -> :dead
          1 -> {:ok, %{c | eq: hd(MapSet.to_list(both))}}
          _ -> {:ok, %{c | inset: both}}
        end

      MapSet.size(ks) == 0 ->
        :dead

      MapSet.size(ks) == 1 ->
        {:ok, %{c | eq: hd(MapSet.to_list(ks))}}

      true ->
        {:ok, %{c | eq: :in, inset: ks}}
    end
  end

  defp hot_leaf(%{eq: k, neq: neq}) when is_integer(k) do
    if MapSet.member?(neq, k), do: {:ok, MapSet.new()}, else: {:ok, MapSet.new([k])}
  end

  defp hot_leaf(%{eq: :in, inset: inset, neq: neq}) do
    ks = MapSet.difference(inset, neq)
    if MapSet.size(ks) == 0, do: {:ok, MapSet.new()}, else: {:ok, ks}
  end

  defp hot_leaf(_c), do: :no

  # A scrutinee that does not mention the octet constrains the state.
  # Both arms keep the byte constraint they already had. A call the
  # known boolean forms do not match is opened once, when it passes the
  # octet through, so a named test of that octet is still a byte test.
  # Four opens is the limit; a cycle keeps the byte-by-byte loop.
  defp classify(tm, oct, funs), do: classify_at(tm, oct, funs, 0)

  defp classify_at({:let, x, _lay, _g, val, body}, oct, funs, depth) do
    if x == oct, do: :unknown, else: classify_at(subst_term(body, x, val), oct, funs, depth)
  end

  defp classify_at(tm, oct, funs, depth) do
    if uses?(tm, oct), do: classify_byte(tm, oct, funs, depth), else: :state
  end

  defp classify_byte({:call, f, args}, oct, funs, depth) do
    case Map.get(funs, f) do
      %{} = fun ->
        case classify_fun(fun, args, oct, funs, depth) do
          :unknown -> unfold_test(fun, args, oct, funs, depth)
          other -> other
        end

      _ ->
        :unknown
    end
  end

  defp classify_byte({:wrd, :u8, :eq, args}, oct, _funs, _depth) do
    case lit_pair(args, oct) do
      {:ok, k} -> {:wbool_eq, k}
      :no -> :unknown
    end
  end

  defp classify_byte({:match, {:wrd, :u8, :eq, args}, arms}, oct, _funs, _depth) do
    if u8eq_arms?(arms) do
      case lit_pair(args, oct) do
        {:ok, k} -> {:bool_eq, k}
        :no -> :unknown
      end
    else
      :unknown
    end
  end

  defp classify_byte(
         {:match, first,
          [
            {:arm, "true", [], {:con, "Bool", "false", []}},
            {:arm, "false", [], {:con, "Bool", "true", []}}
          ]},
         oct,
         funs,
         depth
       ) do
    classify_not(first, oct, funs, depth)
  end

  defp classify_byte(
         {:match, first,
          [
            {:arm, "true", [], second},
            {:arm, "false", [], {:con, "Bool", "false", []}}
          ]},
         oct,
         funs,
         depth
       ) do
    classify_and(first, second, oct, funs, depth)
  end

  defp classify_byte(
         {:match, first,
          [
            {:arm, "true", [], {:con, "Bool", "true", []}},
            {:arm, "false", [], second}
          ]},
         oct,
         funs,
         depth
       ) do
    classify_or(first, second, oct, funs, depth)
  end

  defp classify_byte(_, _, _, _), do: :unknown

  # Only a callee that takes the octet as exactly one argument, and
  # does not mention it in any other argument, is a test of that octet.
  defp unfold_test(_fun, _args, _oct, _funs, depth) when depth >= 4, do: :unknown

  defp unfold_test(fun, args, oct, funs, depth) do
    case octet_param(fun.params, args, oct) do
      {:ok, pname} -> classify_at(fun.body, pname, funs, depth + 1)
      :no -> :unknown
    end
  end

  defp octet_param(params, args, oct) do
    pairs = Enum.zip(params, args)
    named = for {p, {:var, ^oct}} <- pairs, do: IR.param_name(p)
    others = for {_p, arg} <- pairs, arg != {:var, oct}, do: arg

    if length(named) == 1 and not Enum.any?(others, &uses?(&1, oct)) do
      {:ok, hd(named)}
    else
      :no
    end
  end

  defp classify_fun(fun, args, oct, funs, depth) do
    cond do
      u8eq_fun?(fun) ->
        case lit_pair(args, oct) do
          {:ok, k} -> {:bool_eq, k}
          :no -> :unknown
        end

      and_fun?(fun) and length(args) == 2 ->
        classify_and(Enum.at(args, 0), Enum.at(args, 1), oct, funs, depth)

      or_fun?(fun) and length(args) == 2 ->
        classify_or(Enum.at(args, 0), Enum.at(args, 1), oct, funs, depth)

      not_fun?(fun) and length(args) == 1 ->
        classify_not(hd(args), oct, funs, depth)

      true ->
        :unknown
    end
  end

  defp classify_and(a, b, oct, funs, depth) do
    case {classify_at(a, oct, funs, depth), classify_at(b, oct, funs, depth)} do
      {:state, {:bool_eq, k}} -> {:and_byte, k}
      {{:bool_eq, k}, :state} -> {:and_byte, k}
      {:state, {:wbool_eq, k}} -> {:and_byte, k}
      {{:wbool_eq, k}, :state} -> {:and_byte, k}
      {:state, :state} -> :state
      _ -> :unknown
    end
  end

  defp classify_or(a, b, oct, funs, depth) do
    case {classify_at(a, oct, funs, depth), classify_at(b, oct, funs, depth)} do
      {:state, :state} ->
        :state

      {{:bool_eq, k}, {:bool_eq, m}} ->
        {:byte_in, MapSet.new([k, m])}

      {{:bool_eq, k}, {:byte_in, ks}} ->
        {:byte_in, MapSet.put(ks, k)}

      {{:byte_in, ks}, {:bool_eq, k}} ->
        {:byte_in, MapSet.put(ks, k)}

      {{:byte_in, ks}, {:byte_in, ms}} ->
        {:byte_in, MapSet.union(ks, ms)}

      _ ->
        :unknown
    end
  end

  defp classify_not(a, oct, funs, depth) do
    case classify_at(a, oct, funs, depth) do
      {:bool_eq, k} -> {:bool_neq, k}
      {:wbool_eq, k} -> {:bool_neq, k}
      :state -> :state
      _ -> :unknown
    end
  end

  defp u8eq_fun?(%{
         params: params,
         body: {:match, {:wrd, :u8, :eq, [{:var, a}, {:var, b}]}, arms}
       }) do
    names = Enum.map(params, &IR.param_name/1)
    length(names) == 2 and MapSet.new(names) == MapSet.new([a, b]) and u8eq_arms?(arms)
  end

  defp u8eq_fun?(_), do: false

  defp u8eq_arms?([
         {:arm, "wtrue", [], {:con, "Bool", "true", []}},
         {:arm, "wfalse", [], {:con, "Bool", "false", []}}
       ]),
       do: true

  defp u8eq_arms?(_), do: false

  defp and_fun?(%{
         params: [p, q],
         body:
           {:match, {:var, a},
            [
              {:arm, "true", [], {:var, b}},
              {:arm, "false", [], {:con, "Bool", "false", []}}
            ]}
       }) do
    IR.param_name(p) == a and IR.param_name(q) == b
  end

  defp and_fun?(_), do: false

  defp or_fun?(%{
         params: [p, q],
         body:
           {:match, {:var, a},
            [
              {:arm, "true", [], {:con, "Bool", "true", []}},
              {:arm, "false", [], {:var, b}}
            ]}
       }) do
    IR.param_name(p) == a and IR.param_name(q) == b
  end

  defp or_fun?(_), do: false

  defp not_fun?(%{
         params: [p],
         body:
           {:match, {:var, a},
            [
              {:arm, "true", [], {:con, "Bool", "false", []}},
              {:arm, "false", [], {:con, "Bool", "true", []}}
            ]}
       }) do
    IR.param_name(p) == a
  end

  defp not_fun?(_), do: false

  defp lit_pair([a, b], oct) do
    cond do
      a == {:var, oct} -> u8_lit(b)
      b == {:var, oct} -> u8_lit(a)
      true -> :no
    end
  end

  defp lit_pair(_, _), do: :no

  defp u8_lit({:wrd, :u8, {:lit, :u8, k}, []}) when is_integer(k) and k >= 0 and k <= 255,
    do: {:ok, k}

  defp u8_lit(_), do: :no

  # `f`'s in-place twin on the address of the accumulator, which is the
  # argument in the place of `f`'s `inout` parameter.
  defp io_call(name, args, env, st) do
    with %{inout: target, params: params} <- Map.get(st.funs, name),
         twin when is_binary(twin) <- Map.get(st.io, name),
         i when is_integer(i) <- Enum.find_index(params, &(IR.param_name(&1) == target)),
         {:var, x} <- Enum.at(args, i),
         {c, _lay} <- lookup(env, x),
         {:ok, {pres, exprs, st}} <- emit_args(args, live_ctypes(st, name), env, st) do
      exprs = List.replace_at(exprs, i, ref_of(c))
      {:ok, {squash(pres), "#{twin}(#{Enum.join(exprs, ", ")})", c, st}}
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: in-place call is not the twin"}
    end
  end

  defp fold_ret(st, name) do
    case Map.get(st.steps_by_name, name) do
      %{ret: lay} -> lay
      _ -> :opaque
    end
  end

  defp pair_helpers(runs) do
    if mentions?(runs, &pair_form?/1) or mentions?(runs, &stream_form?/1) do
      pair = g("pair")
      fst = g("field_fst")
      snd = g("field_snd")
      p = g("p")
      alloc = g("ALLOC")
      mk = g("mk_pair")

      """
      typedef struct #{pair} #{pair};
      struct #{pair} { #{g("slot")} #{fst}; #{g("slot")} #{snd}; };

      __attribute__((unused)) static #{pair} *#{mk}(#{g("slot")} #{fst}, #{g("slot")} #{snd}) {
        #{pair} *#{p} = #{alloc}(sizeof *#{p});
        if (#{p} == 0) abort();
        #{p}->#{fst} = #{fst};
        #{p}->#{snd} = #{snd};
        return #{p};
      }
      """
      |> String.trim()
    else
      ""
    end
  end

  defp pair_form?({:pair, _, _}), do: true

  # `bufLen`, `bufGet`, and `bufSwap` are opened with `let`, and C
  # fuses that `let`. The helper is only for a pair that is allocated.
  defp pair_form?({:letp, {:buflen, _}, _, _, _}), do: false
  defp pair_form?({:letp, {:bufget, _, _}, _, _, _}), do: false
  defp pair_form?({:letp, {:bufswap, _, _, _}, _, _, _}), do: false
  defp pair_form?({:letp, _, _, _, _}), do: true
  defp pair_form?({:bunc, _}), do: true
  defp pair_form?(_), do: false

  defp stream_form?({:stream, _}), do: true
  defp stream_form?({:unf, _, _}), do: true
  defp stream_form?({:ucons, _}), do: true
  defp stream_form?(_), do: false

  defp exports_stream?(sigs) do
    Enum.any?(sigs, fn sig ->
      sig.export and sig_uses_stream?(sig)
    end)
  end

  defp any_stream_sig?(sigs), do: Enum.any?(sigs, &sig_uses_stream?/1)

  defp sig_uses_stream?(sig) do
    stream_ty?(sig.ret) or Enum.any?(sig.params, fn {ty, _} -> stream_ty?(ty) end)
  end

  defp stream_ty?(ty), do: String.starts_with?(ty, g("stream") <> " ")

  # A data field or emitted Opt typed as a stream needs the typedef even
  # when no signature exports a stream. The .c completes the struct only
  # when a run uses one, and must not repeat the typedef.
  defp stream_declared?(sigs, book, emitted_opts) do
    exports_stream?(sigs) or data_field_stream?(book) or
      Enum.any?(emitted_opts, &opt_uses_stream?/1)
  end

  defp opt_uses_stream?({:opt, {:stream, _}}), do: true
  defp opt_uses_stream?({:opt, inner}), do: opt_uses_stream?(inner)
  defp opt_uses_stream?(_), do: false

  defp funs_use_stream?(funs) do
    Enum.any?(funs, fn fun ->
      stream_lay?(fun.ret) or
        Enum.any?(fun.params, &stream_lay?(IR.param_lay(&1))) or
        ir_has_stream?(fun.body)
    end)
  end

  defp stream_lay?({:stream, _}), do: true
  defp stream_lay?({:opt, a}), do: stream_lay?(a)
  defp stream_lay?({:pair, a, b}), do: stream_lay?(a) or stream_lay?(b)
  defp stream_lay?(_), do: false

  defp ir_has_stream?({:stream, _}), do: true
  defp ir_has_stream?({:stream, _, _, _}), do: true
  defp ir_has_stream?({:uncons, _}), do: true
  defp ir_has_stream?({:data, _, _}), do: false
  defp ir_has_stream?(tm) when is_tuple(tm), do: Enum.any?(Tuple.to_list(tm), &ir_has_stream?/1)
  defp ir_has_stream?(tm) when is_list(tm), do: Enum.any?(tm, &ir_has_stream?/1)
  defp ir_has_stream?(_), do: false

  defp data_field_stream?(book) do
    Enum.any?(data_defs(book), fn d ->
      env0 = Rep.data_param_env(d)

      Enum.any?(d.ctors, fn ctor ->
        Enum.any?(Rep.live_layouts(book, ctor, env0), &stream_lay?/1)
      end)
    end)
  end

  defp stream_typedef do
    stream = g("stream")
    "typedef struct #{stream} #{stream};"
  end

  defp stream_helpers(runs, sigs, funs, declared?) do
    stream = g("stream")

    cond do
      mentions?(runs, &stream_form?/1) ->
        seed = g("field_seed")
        env = g("field_env")
        step = g("field_step")
        pair = g("pair")
        new = g("stream_new")
        p = g("p")
        alloc = g("ALLOC")
        decl = if declared?, do: "", else: "typedef struct #{stream} #{stream};"

        """
        #{decl}
        struct #{stream} {
          #{g("slot")} #{seed};
          void *#{env};
          #{pair} *(*#{step})(void *, #{g("slot")});
        };

        __attribute__((unused)) static #{stream} *#{new}(#{g("slot")} #{seed}, void *#{env}, #{pair} *(*#{step})(void *, #{g("slot")})) {
          #{stream} *#{p} = #{alloc}(sizeof *#{p});
          if (#{p} == 0) abort();
          #{p}->#{seed} = #{seed};
          #{p}->#{env} = #{env};
          #{p}->#{step} = #{step};
          return #{p};
        }
        """
        |> String.trim()

      not declared? and (any_stream_sig?(sigs) or funs_use_stream?(funs)) ->
        "typedef struct #{stream} #{stream};"

      true ->
        ""
    end
  end

  defp mentions?(runs, pred) do
    Enum.any?(runs, fn d -> walk?(d.type, pred) or walk?(d.body, pred) end)
  end

  defp walk?(t, pred) do
    pred.(t) or walk_children?(t, pred)
  end

  defp walk_children?(t, pred) when is_tuple(t) do
    t |> Tuple.to_list() |> Enum.any?(&walk?(&1, pred))
  end

  defp walk_children?(t, pred) when is_list(t), do: Enum.any?(t, &walk?(&1, pred))
  defp walk_children?(_, _), do: false

  # Forward declarations come before option typedefs. `Opt` of boxed
  # data holds a pointer, and the pointer needs the typedef. The struct
  # body stays after the options, in dependency order.
  defp data_typedefs(book, prefix) do
    datas = data_defs(book)
    if datas == [], do: "", else: typedefs(datas, book, prefix)
  end

  defp data_bodies(book, prefix) do
    datas =
      book
      |> data_defs()
      |> Enum.reject(&Rep.enum_data?/1)

    if datas == [],
      do: "",
      else: Enum.map_join(order_value_deps(datas, book), "\n", &struct_src(&1, book, prefix))
  end

  # All-nullary types are a complete enum here, before Opt structs, so
  # an `Opt` of that type can store the tag in `val`. Other types stay
  # an incomplete struct typedef; their bodies come later.
  defp typedefs(datas, _book, prefix) do
    Enum.map_join(datas, "\n", fn d ->
      n = struct_name(d.name, prefix)

      if Rep.enum_data?(d) do
        tag_enum_as(d, prefix, n)
      else
        "typedef struct #{n} #{n};"
      end
    end)
  end

  defp word_enum(book, stem, prefix) do
    rows = ctor_words(book, stem, prefix)

    if rows == [] do
      ""
    else
      ty = ctor_word_type(stem, prefix)

      members =
        rows
        |> Enum.with_index()
        |> Enum.map_join(",\n  ", fn {row, i} -> "#{row.word} = #{i}" end)

      """
      typedef enum #{ty} {
        #{members}
      } #{ty};
      """
      |> String.trim()
    end
  end

  defp tag_enum(%{ctors: []}, _prefix), do: ""

  defp tag_enum(d, prefix) do
    tag_enum_as(d, prefix, ctor_tag_type(d.name, prefix))
  end

  defp tag_enum_as(%{ctors: []}, _prefix, _as), do: ""

  defp tag_enum_as(d, prefix, as_name) do
    ty = ctor_tag_type(d.name, prefix)

    members =
      d.ctors
      |> Enum.with_index()
      |> Enum.map_join(",\n  ", fn {ctor, i} ->
        "#{ctor_tag(d.name, ctor.name, prefix)} = #{i}"
      end)

    """
    typedef enum #{ty} {
      #{members}
    } #{as_name};
    """
    |> String.trim()
  end

  defp struct_src(d, book, prefix) do
    name = struct_name(d.name, prefix)
    tagf = g("field_tag")
    asf = g("as")
    unused = g("unused")
    all_specs = IR.spec_defs(book)

    members =
      d.ctors
      |> Enum.with_index()
      |> Enum.map(fn {ctor, tag} ->
        fs =
          ctor.type
          |> live_telescope(Rep.data_param_env(d))
          |> Enum.with_index()
          |> Enum.map(fn {{a, _x, env}, k} ->
            "    #{host_field_ty(a, book, prefix, env, all_specs)}#{g("f", k)};"
          end)

        {tag, ctor.name, fs}
      end)

    comment = Enum.map_join(members, ", ", fn {tag, cname, _} -> "#{cname} = #{tag}" end)

    union_members =
      Enum.flat_map(members, fn {_tag, cname, fs} ->
        if fs == [] do
          []
        else
          ["    struct {\n#{Enum.join(fs, "\n")}\n    } #{spell(cname)};"]
        end
      end)

    union_body = Enum.join(["    char #{unused};" | union_members], "\n")

    body =
      """
      struct #{name} {
        uint8_t #{tagf}; /* #{comment} */
        union {
      #{union_body}
        } #{asf};
      };
      """
      |> String.trim()

    [tag_enum(d, prefix), body]
    |> Enum.reject(&(&1 == ""))
    |> Enum.join("\n")
  end

  defp data_ctors(book, nm, sigs, prefix) do
    visible = file_scope(nm, MapSet.new(Enum.map(sigs, & &1.name)))

    book
    |> data_defs()
    |> Enum.flat_map(fn d ->
      d.ctors
      |> Enum.with_index()
      |> Enum.map(fn {ctor, tag} -> ctor_fun(d, ctor, tag, book, nm, visible, prefix) end)
    end)
    |> Enum.join("\n\n")
  end

  defp file_scope(nm, extra) do
    Name.open(MapSet.union(nm.taken, extra))
  end

  # A constructor with no runtime fields has one value. Share it, as `tt` does.
  # The object name is generated, so a source spelling cannot be it.
  defp ctor_fun(d, ctor, tag, book, nm, file_scope, prefix) do
    case Rep.kind(Rep.of_data(book, d)) do
      :enum -> enum_ctor(d, ctor, nm, prefix)
      :value -> unboxed_ctor(d, ctor, tag, book, nm, file_scope, prefix)
      :boxed -> boxed_ctor(d, ctor, tag, book, nm, file_scope, prefix)
    end
  end

  defp enum_ctor(d, ctor, nm, prefix) do
    ty = struct_name(d.name, prefix)
    fun = Map.fetch!(nm.ctors, {d.name, ctor.name})
    tag_name = ctor_tag(d.name, ctor.name, prefix)

    """
    __attribute__((unused)) static #{ty} #{fun}(void) { return #{tag_name}; }
    """
    |> String.trim()
  end

  # By value. A compound literal names every field of the active arm, so
  # the return is initialized under -Wall -Wextra.
  defp unboxed_ctor(d, ctor, tag, book, nm, file_scope, prefix) do
    {params, member, fun} = ctor_params(d, ctor, book, nm, file_scope, prefix)
    ty = struct_name(d.name, prefix)
    tagf = g("field_tag")
    asf = g("as")

    body =
      if params == [] do
        "return (#{ty}){ .#{tagf} = #{tag}, .#{asf} = { .#{g("unused")} = 0 } };"
      else
        inner = Enum.map_join(params, ", ", fn {_ty, cname, k} -> ".#{g("f", k)} = #{cname}" end)
        "return (#{ty}){ .#{tagf} = #{tag}, .#{asf} = { .#{member} = { #{inner} } } };"
      end

    args =
      case params do
        [] -> "void"
        ps -> Enum.map_join(ps, ", ", fn {pty, n, _} -> "#{pty}#{n}" end)
      end

    """
    __attribute__((unused)) static #{ty} #{fun}(#{args}) {
      #{body}
    }
    """
    |> String.trim()
  end

  defp boxed_ctor(d, ctor, tag, book, nm, file_scope, prefix) do
    {params, member, fun} = ctor_params(d, ctor, book, nm, file_scope, prefix)
    ptr = struct_ptr(d.name, prefix)
    p = g("p")
    alloc = g("ALLOC")
    tagf = g("field_tag")
    asf = g("as")

    if params == [] do
      obj = g("obj_" <> spell(d.name) <> "_" <> spell(ctor.name))
      unused = g("unused")

      """
      __attribute__((unused)) static #{struct_name(d.name, prefix)} #{obj} = { .#{tagf} = #{tag}, .#{asf} = { .#{unused} = 0 } };

      __attribute__((unused)) static #{ptr}#{fun}(void) { return &#{obj}; }
      """
      |> String.trim()
    else
      assigns =
        Enum.map_join(params, "\n", fn {_ty, cname, k} ->
          "  #{p}->#{asf}.#{member}.#{g("f", k)} = #{cname};"
        end)

      args = Enum.map_join(params, ", ", fn {ty, n, _} -> "#{ty}#{n}" end)

      """
      __attribute__((unused)) static #{ptr}#{fun}(#{args}) {
        #{ptr}#{p} = #{alloc}(sizeof *#{p});
        if (#{p} == 0) abort();
        #{p}->#{tagf} = #{tag};
      #{assigns}
        return #{p};
      }
      """
      |> String.trim()
    end
  end

  defp ctor_params(d, ctor, book, nm, file_scope, prefix) do
    all_specs = IR.spec_defs(book)

    fields =
      ctor.type
      |> live_telescope(Rep.data_param_env(d))
      |> Enum.with_index()
      |> Enum.map(fn {{a, x, env}, k} ->
        {host_field_ty(a, book, prefix, env, all_specs), x, k}
      end)

    {params, _} =
      Enum.map_reduce(fields, file_scope, fn {ty, x, k}, scope ->
        base = if x == "_", do: g("f", k), else: spell(x)
        {cname, scope} = Name.bind(base, scope)
        {{ty, cname, k}, scope}
      end)

    {params, spell(ctor.name), Map.fetch!(nm.ctors, {d.name, ctor.name})}
  end

  defp enum_scalar_ctype?(ty, st) do
    st.book
    |> data_defs()
    |> Enum.any?(fn d ->
      Rep.enum_data?(d) and struct_name(d.name, st.prefix) == ty
    end)
  end

  # An unboxed struct embedded by value needs a complete type. Bodies
  # of those structs come first. A cycle is left in source order; the
  # checker already refuses a recursive unboxed declaration.
  defp order_value_deps(datas, book), do: order_value_deps(datas, book, [])

  defp order_value_deps([], _book, acc), do: acc

  defp order_value_deps(pending, book, acc) do
    done = MapSet.new(Enum.map(acc, & &1.name))

    {ready, rest} =
      Enum.split_with(pending, fn d ->
        book |> Rep.value_deps(d) |> Enum.all?(&MapSet.member?(done, &1))
      end)

    if ready == [] do
      acc ++ pending
    else
      order_value_deps(rest, book, acc ++ ready)
    end
  end

  defp data_defs(book) do
    Enum.filter(book, &(Map.get(&1, :kind) == :data))
  end

  defp data_layouts(book) do
    Enum.map(data_defs(book), fn d ->
      ctors =
        d.ctors
        |> Enum.with_index()
        |> Enum.map(fn {ctor, tag} ->
          fields = Rep.live_layouts(book, ctor)
          %{name: ctor.name, tag: tag, fields: fields}
        end)

      %{name: d.name, layout: {:data, d.name}, constructors: ctors}
    end)
  end
end
