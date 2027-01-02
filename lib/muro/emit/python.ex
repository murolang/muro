defmodule Muro.Emit.Python do
  @moduledoc false

  # Python module of the book's runs. Values match the pytest literals
  # (`Muro.Emit.Pytest.print_value/2`): a Nat is an int, a nullary
  # constructor is its name as a str, a constructor with fields is a
  # tuple with the name first, a pair is a tuple, unit is None, a word
  # is an int (I64 signed), WBool is "wtrue" or "wfalse", Opt is
  # "wnone" or ("wsome", payload), a string is a str, and bytes are
  # bytes. A direct self-tail call is a while loop. Any other named
  # recursive call outside a lambda is trampolined, including mutual
  # recursion and a call under a constructor. A lambda is a nested
  # function, and a lambda that recurses on itself uses the host stack.
  # There is no verified compilation.

  alias Muro.Emit
  alias Muro.Emit.Name
  alias Muro.Emit.NatPrim
  alias Muro.Emit.Pytest
  alias Muro.IR

  @session_kinds ~w(session conform meet endpoint read choreography talk seat link relay)a
  @refusal_codes ~w(c:unsupported c:machine c:stream c:erased c:session c:host c:lambda)
  @words [:u8, :u32, :u64, :i64]

  @constants ~w(mask bits half)
  @aliases ~w(len isinstance type int bool bytes dict list tuple str hash RuntimeError object)
  @helpers ~w(
    go abort pred bounce res host add sub mul band bnot bor bxor eq lt le
    shl shr cadd csub cmul div rem ton cast wbool bcat blen beq bsub bget
    btil baft sbytes bunc hole stack
  )

  # Union of sys.stdlib_module_names from CPython 3.10.16, 3.11.11,
  # 3.12.8, 3.13.1, and 3.14.0 (Python/stdlib_module_names.h), plus
  # test, tests, pytest, and _pytest. A folded module stem in this
  # set is <name>_muro. Hard keywords are reserved separately.
  # Soft keywords are not in this set. Generated; do not hand-edit.
  @reserved_modules MapSet.new(~w(
    __future__
    _abc
    _aix_support
    _android_support
    _apple_support
    _ast
    _ast_unparse
    _asyncio
    _bisect
    _blake2
    _bootsubprocess
    _bz2
    _codecs
    _codecs_cn
    _codecs_hk
    _codecs_iso2022
    _codecs_jp
    _codecs_kr
    _codecs_tw
    _collections
    _collections_abc
    _colorize
    _compat_pickle
    _compression
    _contextvars
    _crypt
    _csv
    _ctypes
    _curses
    _curses_panel
    _datetime
    _dbm
    _decimal
    _elementtree
    _frozen_importlib
    _frozen_importlib_external
    _functools
    _gdbm
    _hashlib
    _heapq
    _hmac
    _imp
    _interpchannels
    _interpqueues
    _interpreters
    _io
    _ios_support
    _json
    _locale
    _lsprof
    _lzma
    _markupbase
    _md5
    _msi
    _multibytecodec
    _multiprocessing
    _opcode
    _opcode_metadata
    _operator
    _osx_support
    _overlapped
    _pickle
    _posixshmem
    _posixsubprocess
    _py_abc
    _py_warnings
    _pydatetime
    _pydecimal
    _pyio
    _pylong
    _pyrepl
    _pytest
    _queue
    _random
    _remote_debugging
    _scproxy
    _sha1
    _sha2
    _sha256
    _sha3
    _sha512
    _signal
    _sitebuiltins
    _socket
    _sqlite3
    _sre
    _ssl
    _stat
    _statistics
    _string
    _strptime
    _struct
    _suggestions
    _symtable
    _sysconfig
    _thread
    _threading_local
    _tkinter
    _tokenize
    _tracemalloc
    _types
    _typing
    _uuid
    _warnings
    _weakref
    _weakrefset
    _winapi
    _wmi
    _zoneinfo
    _zstd
    abc
    aifc
    annotationlib
    antigravity
    argparse
    array
    ast
    asynchat
    asyncio
    asyncore
    atexit
    audioop
    base64
    bdb
    binascii
    binhex
    bisect
    builtins
    bz2
    cProfile
    calendar
    cgi
    cgitb
    chunk
    cmath
    cmd
    code
    codecs
    codeop
    collections
    colorsys
    compileall
    compression
    concurrent
    configparser
    contextlib
    contextvars
    copy
    copyreg
    crypt
    csv
    ctypes
    curses
    dataclasses
    datetime
    dbm
    decimal
    difflib
    dis
    distutils
    doctest
    email
    encodings
    ensurepip
    enum
    errno
    faulthandler
    fcntl
    filecmp
    fileinput
    fnmatch
    fractions
    ftplib
    functools
    gc
    genericpath
    getopt
    getpass
    gettext
    glob
    graphlib
    grp
    gzip
    hashlib
    heapq
    hmac
    html
    http
    idlelib
    imaplib
    imghdr
    imp
    importlib
    inspect
    io
    ipaddress
    itertools
    json
    keyword
    lib2to3
    linecache
    locale
    logging
    lzma
    mailbox
    mailcap
    marshal
    math
    mimetypes
    mmap
    modulefinder
    msilib
    msvcrt
    multiprocessing
    netrc
    nis
    nntplib
    nt
    ntpath
    nturl2path
    numbers
    opcode
    operator
    optparse
    os
    ossaudiodev
    pathlib
    pdb
    pickle
    pickletools
    pipes
    pkgutil
    platform
    plistlib
    poplib
    posix
    posixpath
    pprint
    profile
    pstats
    pty
    pwd
    py_compile
    pyclbr
    pydoc
    pydoc_data
    pyexpat
    pytest
    queue
    quopri
    random
    re
    readline
    reprlib
    resource
    rlcompleter
    runpy
    sched
    secrets
    select
    selectors
    shelve
    shlex
    shutil
    signal
    site
    smtpd
    smtplib
    sndhdr
    socket
    socketserver
    spwd
    sqlite3
    sre_compile
    sre_constants
    sre_parse
    ssl
    stat
    statistics
    string
    stringprep
    struct
    subprocess
    sunau
    symtable
    sys
    sysconfig
    syslog
    tabnanny
    tarfile
    telnetlib
    tempfile
    termios
    test
    tests
    textwrap
    this
    threading
    time
    timeit
    tkinter
    token
    tokenize
    tomllib
    trace
    traceback
    tracemalloc
    tty
    turtle
    turtledemo
    types
    typing
    unicodedata
    unittest
    urllib
    uu
    uuid
    venv
    warnings
    wave
    weakref
    webbrowser
    winreg
    winsound
    wsgiref
    xdrlib
    xml
    xmlrpc
    zipapp
    zipfile
    zipimport
    zlib
    zoneinfo
  ))

  @doc """
  Python module name for a book stem.

  `stem` is the basename without `.muro`. It is folded by
  `Muro.Emit.Pytest.folded_ident/1`. A normal fold is kept
  (`rounding`, `word_kind`). A hard keyword, or a fold that
  `reserved_module?/1` accepts, is `<name>_muro` (`class_muro`,
  `string_muro`). Soft keywords stay. This is the file
  `--backend python` writes and the module pytest imports when
  `MURO_IMPL_<STEM>` is unset. That variable is the book stem,
  not this name.
  """
  def module_name(stem) when is_binary(stem) do
    case Pytest.folded_ident(stem) do
      {:keyword, ident} ->
        ident <> "_muro"

      {:ident, ident} ->
        if reserved_module?(ident), do: ident <> "_muro", else: ident
    end
  end

  @doc """
  True when `name` is in the reserved standard-library set, or is a
  hard keyword. Soft keywords are false.
  """
  def reserved_module?(name) when is_binary(name) do
    MapSet.member?(@reserved_modules, name) or Pytest.keyword?(name)
  end

  def reserved_module?(_other), do: false

  @doc """
  Render `book` as one Python module and a `.pyi` stub.

  `opts` is accepted and ignored. The module imports only the standard
  library. `{:ok, source, stub}` or `{:error, reason}`. The stub uses
  typing names. A dataclass there names fields. The module returns tuples.
  """
  def render(book, stem, opts \\ []) when is_list(book) and is_binary(stem) and is_list(opts) do
    case compile(book) do
      {:ok, compiled, codec, runtime, pruned_book} ->
        {:ok, source(stem, compiled, codec, runtime), pyi(stem, compiled, pruned_book)}

      {:error, _} = err ->
        err
    end
  end

  @doc """
  Names and clause heads of the module `render/3` writes.
  """
  def outline(book, stem) when is_list(book) and is_binary(stem) do
    case compile(book) do
      {:ok, compiled, codec, _runtime, _pruned_book} ->
        {:ok,
         %{
           names: Enum.map(compiled, & &1.name),
           clauses: Enum.map(compiled, & &1.head) ++ codec_clauses(codec),
           layouts:
             Enum.map(compiled, fn rec ->
               %{
                 name: rec.fun.name,
                 layout: rec.fun.ret,
                 params: Enum.map(rec.fun.params, &IR.param_lay/1)
               }
             end)
         }}

      {:error, _} = err ->
        err
    end
  end

  defp codec_clauses(""), do: []

  defp codec_clauses(codec) do
    ~r/^def ([A-Za-z_][A-Za-z0-9_]*)\(/m
    |> Regex.scan(codec)
    |> Enum.map(fn [_, name] -> "def #{name}" end)
  end

  defp compile(book) do
    with :ok <- Muro.Emit.BufRefuse.prepare(book, :python),
         :ok <- Emit.refuse_may_fail(book),
         :ok <- refuse_protocol(book),
         :ok <- refuse_host(book),
         {:ok, funs} <- elaborate_named(book),
         book = Muro.Emit.QuotientRaw.prune(book, funs: funs),
         {:ok, groups, _} <- Emit.partition_funs(funs, Emit.run_defs(book)) do
      prims = Map.new(funs, &{&1.name, prim_of(&1, book)})
      rec = funs |> recursive_names() |> drop_prims(prims)
      names = Emit.def_names(book, &Pytest.python_base/1)
      steps = Enum.flat_map(groups, fn {_fun, ss} -> ss end)
      used = MapSet.new(Map.values(names))
      {consts, used} = claim_pref("_muro_", @constants, used)
      {als, used} = claim_pref("_muro_", @aliases, used)
      {helpers, used} = claim_pref("_muro_", @helpers, used)
      {repr_names, used} = Muro.Emit.Python.Repr.claim_names(book, used)

      {step_names, used} =
        Enum.reduce(steps, {%{}, used}, fn step, {map, used} ->
          {rn, used} = Name.claim(Name.gen("step", map_size(map)), used)
          {Map.put(map, step.name, rn), used}
        end)

      {targets, used} = build_targets(funs, names, step_names, rec, used)

      st = %{
        h: helpers,
        a: als,
        c: consts,
        nullary: nullary_data(book),
        names: names,
        steps: step_names,
        scope: Name.open(used),
        vars: %{},
        targets: targets,
        repr: repr_names,
        rec: rec,
        prims: prims,
        k: 0,
        self: nil,
        params: [],
        live: []
      }

      ordered = steps ++ Enum.map(groups, fn {fun, _} -> fun end)

      with {:ok, compiled} <- emit_all(ordered, st),
           {:ok, codec} <- repr_codec(book, used, st) do
        runtime = if compiled == [] and codec == "", do: "", else: runtime_text(st)
        {:ok, compiled, codec, runtime, book}
      end
    end
  end

  defp repr_codec(book, used, st) do
    Muro.Emit.Python.Repr.render(
      book,
      used,
      %{
        "len" => st.a["len"],
        "isinstance" => st.a["isinstance"],
        "type" => st.a["type"],
        "int" => st.a["int"],
        "bool" => st.a["bool"],
        "bytes" => st.a["bytes"],
        "dict" => st.a["dict"],
        "list" => st.a["list"],
        "tuple" => st.a["tuple"],
        "str" => st.a["str"],
        "hash" => st.a["hash"],
        "RuntimeError" => st.a["RuntimeError"],
        "object" => st.a["object"]
      },
      st.repr
    )
  end

  defp claim_pref(prefix, tags, used) do
    Enum.reduce(tags, {%{}, used}, fn tag, {map, used} ->
      {name, used} = Name.claim(prefix <> tag, used)
      {Map.put(map, tag, name), used}
    end)
  end

  defp prim_of(%{generated: true}, _book), do: nil

  defp prim_of(%{name: name}, book) do
    case NatPrim.op_of(name, book) do
      {:ok, op} -> op
      :error -> nil
    end
  end

  defp drop_prims(rec, prims) do
    Enum.reduce(prims, rec, fn
      {name, op}, acc when not is_nil(op) -> MapSet.delete(acc, name)
      _, acc -> acc
    end)
  end

  defp build_targets(funs, names, step_names, rec, used) do
    Enum.reduce(funs, {%{}, used}, fn fun, {map, used} ->
      py = py_name(fun, names, step_names)
      recursive = MapSet.member?(rec, fun.name)

      {worker, used} =
        if recursive, do: Name.claim(py <> "__w", used), else: {nil, used}

      info = %{py: py, worker: worker, recursive: recursive, arity: length(fun.params)}
      {Map.put(map, fun.name, info), used}
    end)
  end

  defp py_name(fun, names, step_names) do
    if generated?(fun),
      do: Map.fetch!(step_names, fun.name),
      else: Map.fetch!(names, fun.name)
  end

  defp generated?(fun), do: Map.get(fun, :generated, false) == true

  defp emit_all(funs, st) do
    Enum.reduce_while(funs, {:ok, []}, fn fun, {:ok, acc} ->
      case emit_fun(fun, st) do
        {:ok, rec} -> {:cont, {:ok, acc ++ [rec]}}
        {:error, reason} -> {:halt, {:error, refusal(reason, Map.get(fun, :name))}}
      end
    end)
  end

  defp emit_fun(fun, st) do
    info = Map.fetch!(st.targets, fun.name)
    base = %{st | vars: %{}, k: 0, self: nil, params: [], live: []}
    op = Map.get(st.prims, fun.name)

    cond do
      not is_nil(op) -> emit_prim(fun, base, info, op)
      info.recursive -> emit_worker(fun, base, info)
      true -> emit_plain(fun, base, info)
    end
  end

  defp emit_plain(fun, st, info) do
    {st, params} = open_fun(fun, st)

    with {:ok, lines, expr, _st} <- emit_tm(fun.body, st) do
      head = sig(info.py, params, fun.ret, st)
      {:ok, compiled(fun, info.py, head, py_block(head, lines ++ ["return #{expr}"]))}
    end
  end

  defp emit_prim(fun, st, info, op) do
    {st, params} = open_fun(fun, st)
    head = sig(info.py, params, fun.ret, st)

    case prim_lines(op, params, st) do
      {:ok, lines} -> {:ok, compiled(fun, info.py, head, py_block(head, lines))}
      {:error, _} = err -> err
    end
  end

  defp emit_worker(fun, st, info) do
    {st, params} = open_fun(fun, st)
    stack = st.h["stack"]
    live = Enum.map(params, fn {_src, rn, _lay} -> rn end) ++ [stack]
    st = %{st | self: fun.name, params: params, live: live}

    with {:ok, lines, _st} <- cps(fun.body, st, true) do
      worker_head = "def #{info.worker}(#{call_list(arg_names(params), stack)}):"
      worker = py_block(worker_head, ["while True:"] ++ indent(lines, 4))
      head = sig(info.py, params, fun.ret, st)

      public =
        py_block(head, [
          "return #{st.h["bounce"]}(lambda #{stack}: #{info.worker}(#{call_list(arg_names(params), stack)}))"
        ])

      {:ok, compiled(fun, info.py, head, worker <> "\n\n" <> public)}
    end
  end

  defp compiled(fun, name, head, text) do
    %{fun: fun, name: name, head: head, text: text}
  end

  defp prim_lines(:pred, [{_, n, _}], _st), do: {:ok, ["return 0 if #{n} == 0 else #{n} - 1"]}
  defp prim_lines(:plus, [{_, a, _}, {_, b, _}], _st), do: {:ok, ["return #{a} + #{b}"]}

  defp prim_lines(:max, [{_, a, _}, {_, b, _}], _st) do
    {:ok, ["return #{a} if #{a} >= #{b} else #{b}"]}
  end

  defp prim_lines(:min, [{_, a, _}, {_, b, _}], _st) do
    {:ok, ["return #{a} if #{a} <= #{b} else #{b}"]}
  end

  defp prim_lines(:minus, [{_, a, _}, {_, b, _}], _st) do
    {:ok, ["return 0 if #{a} < #{b} else #{a} - #{b}"]}
  end

  defp prim_lines(:times, [{_, a, _}, {_, b, _}], _st), do: {:ok, ["return #{a} * #{b}"]}

  defp prim_lines(:quot, [{_, a, _}, {_, b, _}], _st) do
    {:ok, ["return 0 if #{b} == 0 else #{a} // #{b}"]}
  end

  defp prim_lines(:rem, [{_, a, _}, {_, b, _}], _st) do
    {:ok, ["return 0 if #{b} == 0 else #{a} % #{b}"]}
  end

  defp prim_lines(:compare, [{_, a, _}, {_, b, _}], _st) do
    {:ok,
     [
       "if #{a} < #{b}:",
       "    return \"lt\"",
       "if #{a} == #{b}:",
       "    return \"eq\"",
       "return \"gt\""
     ]}
  end

  defp prim_lines(_op, _params, _st), do: {:error, "c:unsupported: nat primitive"}

  defp sig(name, params, ret, st) do
    args = Enum.map_join(params, ", ", fn {_src, rn, lay} -> "#{rn}: #{ann(lay, st)}" end)
    "def #{name}(#{args}) -> #{ann(ret, st)}:"
  end

  # `None` is a keyword. The other annotations are claimed aliases, so a
  # run named `int` or `tuple` does not capture a later evaluation of
  # the signature.
  defp ann(:nat, st), do: st.a["int"]
  defp ann(:i64, st), do: st.a["int"]
  defp ann(k, st) when k in @words, do: st.a["int"]
  defp ann(:wbool, st), do: st.a["str"]
  defp ann(:atom, st), do: st.a["str"]
  defp ann(:string, st), do: st.a["str"]
  defp ann(:slice, st), do: st.a["bytes"]
  defp ann(:unit, _st), do: "None"
  defp ann({:pair, a, b}, st), do: "#{st.a["tuple"]}[#{ann(a, st)}, #{ann(b, st)}]"

  defp ann({:data, name}, st) do
    if MapSet.member?(st.nullary, name), do: st.a["str"], else: st.a["object"]
  end

  defp ann(_lay, st), do: st.a["object"]

  defp nullary_data(book) do
    Enum.reduce(book, MapSet.new(), fn
      %{kind: :data, name: name, ctors: ctors}, acc ->
        if Enum.all?(ctors, &(Map.get(&1, :type) == {:var, name})),
          do: MapSet.put(acc, name),
          else: acc

      _, acc ->
        acc
    end)
  end

  defp py_block(head, lines) do
    body =
      case lines do
        [] ->
          "    pass"

        _ ->
          Enum.map_join(lines, "\n", fn
            "" -> ""
            line -> "    " <> line
          end)
      end

    head <> "\n" <> body
  end

  defp indent(lines, n) do
    pad = String.duplicate(" ", n)

    Enum.map(lines, fn
      "" -> ""
      line -> pad <> line
    end)
  end

  defp arg_names(params), do: Enum.map(params, fn {_src, rn, _lay} -> rn end)

  defp call_list([], stack), do: stack
  defp call_list(names, stack), do: Enum.join(names, ", ") <> ", " <> stack

  defp open_fun(fun, st) do
    {params, st} =
      Enum.reduce(fun.params, {[], st}, fn param, {acc, st} ->
        src = param_src(param)
        {rn, st} = bind_var(src, st)
        {acc ++ [{src, rn, IR.param_lay(param)}], st}
      end)

    {st, params}
  end

  defp param_src({name, _lay, _grade}) when is_binary(name), do: name
  defp param_src({name, _lay}) when is_binary(name), do: name
  defp param_src({name, _, _}) when is_atom(name), do: Atom.to_string(name)
  defp param_src({name, _}) when is_atom(name), do: Atom.to_string(name)

  # -- statements -----------------------------------------------------------

  defp cps(tm, st, tail?) do
    if contains_rec?(tm, st.rec) do
      cps_rec(tm, st, tail?)
    else
      with {:ok, lines, expr, st} <- emit_tm(tm, st) do
        {:ok, lines ++ ["return #{expr}"], st}
      end
    end
  end

  defp cps_rec({:let, name, :erased, _g, _val, body}, st, tail?) do
    {rn, st} = bind_var(name, st)

    with {:ok, lines, st} <- cps(body, st, tail?) do
      {:ok, ["#{rn} = None" | lines], st}
    end
  end

  defp cps_rec({:let, name, _lay, _g, val, body}, st, tail?) do
    if contains_rec?(val, st.rec) do
      cps_suspend(val, fn hole -> {:let, name, :nat, :affine, hole, body} end, st)
    else
      with {:ok, vlines, ve, st} <- emit_tm(val, st) do
        {rn, st} = bind_var(name, st)

        with {:ok, lines, st} <- cps(body, st, tail?) do
          {:ok, vlines ++ ["#{rn} = #{ve}" | lines], st}
        end
      end
    end
  end

  defp cps_rec({:letp, a, b, e, body}, st, tail?) do
    if contains_rec?(e, st.rec) do
      cps_suspend(e, fn hole -> {:letp, a, b, hole, body} end, st)
    else
      with {:ok, elines, ee, st} <- emit_tm(e, st) do
        {ra, st} = bind_var(a, st)
        {rb, st} = bind_var(b, st)
        {pn, st} = fresh_name(st)
        st = note(st, pn)

        with {:ok, lines, st} <- cps(body, st, tail?) do
          {:ok, elines ++ ["#{pn} = #{ee}", "#{ra} = #{pn}[0]", "#{rb} = #{pn}[1]" | lines], st}
        end
      end
    end
  end

  defp cps_rec({:match, scrut, kind, arms}, st, tail?) do
    if contains_rec?(scrut, st.rec) do
      cps_suspend(scrut, fn hole -> {:match, hole, kind, arms} end, st)
    else
      cps_match(scrut, kind, arms, st, tail?)
    end
  end

  defp cps_rec({:call, name, args}, st, tail?) do
    if Enum.any?(args, &contains_rec?(&1, st.rec)) do
      cps_suspend({:call, name, args}, fn hole -> hole end, st)
    else
      cps_call(name, args, st, tail?)
    end
  end

  defp cps_rec(tm, st, _tail?), do: cps_suspend(tm, fn hole -> hole end, st)

  defp cps_match(scrut, :nat, arms, st, tail?) do
    with {:ok, slines, se, st} <- emit_tm(scrut, st),
         {:arm, "zero", _, zbody} <- arm(arms, "zero"),
         {:arm, "suc", [y], sbody} <- arm(arms, "suc") do
      {scr, st} = fresh_name(st)
      st = note(st, scr)
      {rn, st_suc} = bind_var(y, st)

      with {:ok, zlines, _} <- cps(zbody, st, tail?),
           {:ok, slines_suc, _} <- cps(sbody, st_suc, tail?) do
        lines =
          slines ++
            [
              "#{scr} = #{se}",
              "if #{scr} == 0:"
            ] ++
            indent(zlines, 4) ++
            ["else:"] ++
            indent(["#{rn} = #{st.h["pred"]}(#{scr})" | slines_suc], 4)

        {:ok, lines, st}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on Nat is not zero and suc"}
    end
  end

  defp cps_match(scrut, :wbool, arms, st, tail?) do
    with {:ok, slines, se, st} <- emit_tm(scrut, st),
         {:arm, "wtrue", _, tbody} <- arm(arms, "wtrue"),
         {:arm, "wfalse", _, fbody} <- arm(arms, "wfalse"),
         {:ok, tlines, _} <- cps(tbody, st, tail?),
         {:ok, flines, _} <- cps(fbody, st, tail?) do
      {scr, st} = fresh_name(st)
      st = note(st, scr)

      lines =
        slines ++
          ["#{scr} = #{se}", "if #{scr} == \"wtrue\":"] ++
          indent(tlines, 4) ++
          ["else:"] ++
          indent(flines, 4)

      {:ok, lines, st}
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on WBool is not wtrue and wfalse"}
    end
  end

  defp cps_match(scrut, {:opt, _pay}, arms, st, tail?) do
    with {:ok, slines, se, st} <- emit_tm(scrut, st),
         {:arm, "wsome", [y], sbody} <- arm(arms, "wsome"),
         {:arm, "wnone", _, nbody} <- arm(arms, "wnone") do
      {scr, st} = fresh_name(st)
      st = note(st, scr)
      {rn, st_some} = bind_var(y, st)

      with {:ok, slines_some, _} <- cps(sbody, st_some, tail?),
           {:ok, nlines, _} <- cps(nbody, st, tail?) do
        lines =
          slines ++
            [
              "#{scr} = #{se}",
              "if #{st.a["isinstance"]}(#{scr}, #{st.a["tuple"]}) and #{st.a["len"]}(#{scr}) == 2 and #{scr}[0] == \"wsome\":"
            ] ++
            indent(["#{rn} = #{scr}[1]" | slines_some], 4) ++
            ["else:"] ++
            indent(nlines, 4)

        {:ok, lines, st}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on Opt is not wsome and wnone"}
    end
  end

  defp cps_match(scrut, kind, arms, st, tail?) when kind == :atom or is_tuple(kind) do
    if data_or_atom?(kind) do
      with {:ok, slines, se, st} <- emit_tm(scrut, st) do
        {scr, st} = fresh_name(st)
        st = note(st, scr)

        with {:ok, cases, _} <- cps_cases(arms, st, kind, tail?, scr, true) do
          lines =
            slines ++
              ["#{scr} = #{se}"] ++
              cases ++
              ["else:", "    return #{st.h["abort"]}()"]

          {:ok, lines, st}
        end
      end
    else
      {:error, "c:unsupported: match has no Python lowering"}
    end
  end

  defp cps_match(_scrut, _kind, _arms, _st, _tail?),
    do: {:error, "c:unsupported: match has no Python lowering"}

  defp data_or_atom?(:atom), do: true
  defp data_or_atom?({:data, _}), do: true
  defp data_or_atom?({:data, _, _}), do: true
  defp data_or_atom?(_kind), do: false

  defp cps_cases([], _st, _kind, _tail?, _scr, _first), do: {:ok, [], nil}

  defp cps_cases([arm | rest], st, kind, tail?, scr, first) do
    with {:ok, lines} <- cps_one_case(arm, st, kind, tail?, scr, first),
         {:ok, more, _} <- cps_cases(rest, st, kind, tail?, scr, false) do
      {:ok, lines ++ more, nil}
    end
  end

  defp cps_one_case({:arm, cname, binders, body}, st, kind, tail?, scr, first) do
    {binds, st2} =
      if kind == :atom do
        {[], st}
      else
        {names, st2} = bind_fields(binders, st)

        lines =
          names
          |> Enum.with_index()
          |> Enum.map(fn {rn, i} -> "#{rn} = #{scr}[#{i + 1}]" end)

        {lines, st2}
      end

    with {:ok, body_lines, _} <- cps(body, st2, tail?) do
      kw = if first, do: "if", else: "elif"
      head = "#{kw} #{arm_test(kind, cname, binders, scr, st)}:"
      {:ok, [head] ++ indent(binds ++ body_lines, 4)}
    end
  end

  defp cps_one_case(_arm, _st, _kind, _tail?, _scr, _first),
    do: {:error, "c:unsupported: match arm is not a constructor"}

  defp arm_test(:atom, cname, _binders, scr, _st), do: "#{scr} == #{py_str(cname)}"

  defp arm_test(_kind, cname, [], scr, _st), do: "#{scr} == #{py_str(cname)}"

  defp arm_test(_kind, cname, _binders, scr, st) do
    "#{st.a["isinstance"]}(#{scr}, #{st.a["tuple"]}) and #{scr} and #{scr}[0] == #{py_str(cname)}"
  end

  defp cps_call(name, args, st, tail?) do
    with {:ok, info} <- target(st, name, length(args)),
         {:ok, lines, es, st} <- emit_many(args, st) do
      cond do
        tail? and name == st.self ->
          {tmps, binds, st} = bind_temps(es, st)
          {:ok, lines ++ binds ++ assign_params(st.params, tmps) ++ ["continue"], st}

        info.recursive ->
          {tmps, binds, st} = bind_temps(es, st)
          {:ok, lines ++ binds ++ [go_line(info.worker, tmps, st)], st}

        true ->
          {:ok, lines ++ ["return #{info.py}(#{Enum.join(es, ", ")})"], st}
      end
    end
  end

  defp cps_suspend(focus, wrap, st) do
    case lift(focus, st.rec) do
      {:ok, {:call, name, args}, rebuild} ->
        with {:ok, info} <- target(st, name, length(args)),
             true <- info.recursive,
             {:ok, lines, es, st} <- emit_many(args, st) do
          {tmps, binds, st} = bind_temps(es, st)
          {hole, st} = fresh_name(st)
          caps = snap(st.live)
          whole = wrap.(rebuild.({:py, hole}))
          st_body = note(st, hole)

          with {:ok, rest, st_out} <- cps(whole, st_body, false) do
            {kname, st_out} = fresh_name(st_out)
            params = def_params([hole], caps)

            cont =
              ["def #{kname}(#{params}):"] ++
                indent(rest, 4) ++
                [
                  "#{st.h["stack"]}.append(#{kname})",
                  go_line(info.worker, tmps, st)
                ]

            {:ok, lines ++ binds ++ cont, %{st_out | live: st.live}}
          end
        else
          false -> {:error, "c:unsupported: suspension is not a recursive call"}
          {:error, _} = err -> err
        end

      _ ->
        {:error, "c:unsupported: suspension has no Python lowering"}
    end
  end

  defp go_line(worker, args, st) do
    stack = st.h["stack"]
    names = args ++ [stack]
    caps = snap(names)
    "return #{st.h["go"]}(lambda #{def_params([], caps)}: #{worker}(#{Enum.join(names, ", ")}))"
  end

  defp snap(names), do: Enum.uniq(names)

  defp def_params(required, defaults) do
    req = Enum.join(required, ", ")

    defs =
      defaults
      |> Enum.reject(&(&1 in required))
      |> Enum.map_join(", ", fn name -> "#{name}=#{name}" end)

    cond do
      req == "" -> defs
      defs == "" -> req
      true -> req <> ", " <> defs
    end
  end

  defp bind_temps(es, st) do
    {pairs, st} =
      Enum.map_reduce(es, st, fn expr, st ->
        {rn, st} = fresh_name(st)
        st = note(st, rn)
        {{rn, "#{rn} = #{expr}"}, st}
      end)

    {Enum.map(pairs, &elem(&1, 0)), Enum.map(pairs, &elem(&1, 1)), st}
  end

  defp assign_params(params, tmps) do
    params
    |> Enum.zip(tmps)
    |> Enum.map(fn {{_src, rn, _lay}, tmp} -> "#{rn} = #{tmp}" end)
  end

  defp target(st, name, arity) do
    case Map.fetch(st.targets, name) do
      {:ok, %{arity: ^arity} = info} -> {:ok, info}
      {:ok, _info} -> {:error, "c:unsupported: call has the wrong number of arguments"}
      :error -> {:error, "c:unsupported: call of an unknown run"}
    end
  end

  # -- expressions ----------------------------------------------------------

  defp emit_tm({:var, name}, st) do
    case Map.fetch(st.vars, name) do
      {:ok, rn} -> {:ok, [], rn, st}
      :error -> {:error, "c:unsupported: unbound variable"}
    end
  end

  defp emit_tm({:py, rn}, st) when is_binary(rn), do: {:ok, [], rn, st}
  defp emit_tm(:ze, st), do: {:ok, [], "0", st}
  defp emit_tm(:tt, st), do: {:ok, [], "None", st}
  defp emit_tm(:abort, st), do: {:ok, [], "#{st.h["abort"]}()", st}

  defp emit_tm({:nat, n}, st) when is_integer(n) and n >= 0 do
    {:ok, [], Integer.to_string(n), st}
  end

  defp emit_tm({:su, t}, st) do
    with {:ok, lines, e, st} <- emit_tm(t, st), do: {:ok, lines, "(#{e}) + 1", st}
  end

  defp emit_tm({:pair, a, b}, st) do
    with {:ok, la, ea, st} <- emit_tm(a, st),
         {:ok, lb, eb, st} <- emit_tm(b, st) do
      {:ok, la ++ lb, "(#{ea}, #{eb})", st}
    end
  end

  defp emit_tm({:call, name, args}, st) do
    with {:ok, info} <- target(st, name, length(args)),
         {:ok, lines, es, st} <- emit_many(args, st) do
      {:ok, lines, "#{info.py}(#{Enum.join(es, ", ")})", st}
    end
  end

  defp emit_tm({:con, "Atom", name, []}, st), do: {:ok, [], py_str(name), st}

  defp emit_tm({:str, bin}, st) when is_binary(bin), do: {:ok, [], py_str(bin), st}

  defp emit_tm({:scat, a, b}, st) do
    with {:ok, la, ea, st} <- emit_tm(a, st),
         {:ok, lb, eb, st} <- emit_tm(b, st) do
      {:ok, la ++ lb, "(#{ea}) + (#{eb})", st}
    end
  end

  defp emit_tm({:slen, a}, st) do
    with {:ok, lines, e, st} <- emit_tm(a, st) do
      {:ok, lines, "#{st.a["len"]}(#{e})", st}
    end
  end

  defp emit_tm({:seq, a, b}, st) do
    with {:ok, la, ea, st} <- emit_tm(a, st),
         {:ok, lb, eb, st} <- emit_tm(b, st) do
      {:ok, la ++ lb, "#{st.h["wbool"]}((#{ea}) == (#{eb}))", st}
    end
  end

  defp emit_tm({:con, _data, cname, args}, st) do
    with {:ok, lines, es, st} <- emit_many(args, st) do
      {:ok, lines, data_expr(cname, es), st}
    end
  end

  defp emit_tm({:lam, name, _lay, _g, body}, st) do
    case contract_lam(name, body) do
      {:funref, fname} ->
        with {:ok, info} <- target(st, fname, 1), do: {:ok, [], info.py, st}

      {:var, _} = var ->
        emit_tm(var, st)

      {:lam, ename, _, _, ebody} ->
        emit_arrow(ename, ebody, st)

      :keep ->
        emit_arrow(name, body, st)
    end
  end

  defp emit_tm({:appv, f, a}, st) do
    with {:ok, fl, fe, st} <- emit_tm(f, st),
         {:ok, al, ae, st} <- emit_tm(a, st) do
      {:ok, fl ++ al, "#{callee(fe)}(#{ae})", st}
    end
  end

  defp emit_tm({:let, name, :erased, _g, _val, body}, st) do
    {rn, st} = bind_var(name, st)

    with {:ok, lines, expr, st} <- emit_tm(body, st) do
      {:ok, ["#{rn} = None" | lines], expr, st}
    end
  end

  defp emit_tm({:let, name, _lay, _g, val, body}, st) do
    with {:ok, vlines, ve, st} <- emit_tm(val, st) do
      {rn, st} = bind_var(name, st)

      with {:ok, lines, expr, st} <- emit_tm(body, st) do
        {:ok, vlines ++ ["#{rn} = #{ve}" | lines], expr, st}
      end
    end
  end

  defp emit_tm({:letp, a, b, e, body}, st) do
    with {:ok, elines, ee, st} <- emit_tm(e, st) do
      {ra, st} = bind_var(a, st)
      {rb, st} = bind_var(b, st)
      {pn, st} = fresh_name(st)
      st = note(st, pn)

      with {:ok, lines, expr, st} <- emit_tm(body, st) do
        {:ok, elines ++ ["#{pn} = #{ee}", "#{ra} = #{pn}[0]", "#{rb} = #{pn}[1]" | lines], expr,
         st}
      end
    end
  end

  defp emit_tm({:match, scrut, :nat, arms}, st) do
    with {:ok, slines, se, st} <- emit_tm(scrut, st),
         {:arm, "zero", _, zbody} <- arm(arms, "zero"),
         {:arm, "suc", [y], sbody} <- arm(arms, "suc"),
         {:ok, zlines, ze, st} <- emit_tm(zbody, st) do
      {scr, st} = fresh_name(st)
      st = note(st, scr)
      {rn, st_suc} = bind_var(y, st)

      with {:ok, slines_suc, se_body, st_suc} <- emit_tm(sbody, st_suc) do
        {res, st} = fresh_name(%{st | scope: st_suc.scope, k: st_suc.k, vars: st.vars})

        lines =
          slines ++
            ["#{scr} = #{se}", "if #{scr} == 0:"] ++
            indent(zlines ++ ["#{res} = #{ze}"], 4) ++
            ["else:"] ++
            indent(
              ["#{rn} = #{st.h["pred"]}(#{scr})" | slines_suc] ++ ["#{res} = #{se_body}"],
              4
            )

        {:ok, lines, res, note(st, res)}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on Nat is not zero and suc"}
    end
  end

  defp emit_tm({:match, scrut, :wbool, arms}, st) do
    with {:ok, slines, se, st} <- emit_tm(scrut, st),
         {:arm, "wtrue", _, tbody} <- arm(arms, "wtrue"),
         {:arm, "wfalse", _, fbody} <- arm(arms, "wfalse"),
         {:ok, tlines, te, st} <- emit_tm(tbody, st),
         {:ok, flines, fe, st} <- emit_tm(fbody, st) do
      {scr, st} = fresh_name(st)
      {res, st} = fresh_name(st)
      st = note(st, scr)

      lines =
        slines ++
          ["#{scr} = #{se}", "if #{scr} == \"wtrue\":"] ++
          indent(tlines ++ ["#{res} = #{te}"], 4) ++
          ["else:"] ++
          indent(flines ++ ["#{res} = #{fe}"], 4)

      {:ok, lines, res, note(st, res)}
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on WBool is not wtrue and wfalse"}
    end
  end

  defp emit_tm({:match, scrut, {:opt, _}, arms}, st) do
    with {:ok, slines, se, st} <- emit_tm(scrut, st),
         {:arm, "wsome", [y], sbody} <- arm(arms, "wsome"),
         {:arm, "wnone", _, nbody} <- arm(arms, "wnone"),
         {:ok, nlines, ne, st} <- emit_tm(nbody, st) do
      {scr, st} = fresh_name(st)
      st = note(st, scr)
      {rn, st_some} = bind_var(y, st)

      with {:ok, slines_some, some_e, st_some} <- emit_tm(sbody, st_some) do
        {res, st} = fresh_name(%{st | scope: st_some.scope, k: st_some.k})

        lines =
          slines ++
            [
              "#{scr} = #{se}",
              "if #{st.a["isinstance"]}(#{scr}, #{st.a["tuple"]}) and #{st.a["len"]}(#{scr}) == 2 and #{scr}[0] == \"wsome\":"
            ] ++
            indent(["#{rn} = #{scr}[1]" | slines_some] ++ ["#{res} = #{some_e}"], 4) ++
            ["else:"] ++
            indent(nlines ++ ["#{res} = #{ne}"], 4)

        {:ok, lines, res, note(st, res)}
      end
    else
      {:error, _} = err -> err
      _ -> {:error, "c:unsupported: match on Opt is not wsome and wnone"}
    end
  end

  defp emit_tm({:match, scrut, kind, arms}, st) when kind == :atom or is_tuple(kind) do
    if data_or_atom?(kind) do
      with {:ok, slines, se, st} <- emit_tm(scrut, st) do
        {scr, st} = fresh_name(st)
        st = note(st, scr)
        {res, st} = fresh_name(st)

        with {:ok, cases, st} <- arm_cases(arms, st, kind, scr, res, true) do
          lines =
            slines ++
              ["#{scr} = #{se}"] ++
              cases ++
              ["else:", "    #{st.h["abort"]}()"]

          {:ok, lines, res, note(st, res)}
        end
      end
    else
      {:error, "c:unsupported: match has no Python lowering"}
    end
  end

  defp emit_tm({:wrd, k, op, args}, st), do: emit_wrd(k, op, args, st)

  defp emit_tm({:byt, bin}, st) when is_binary(bin) do
    {:ok, [], py_bytes(bin), st}
  end

  defp emit_tm({:bcat, a, b}, st), do: emit_bin2(a, b, st, "bcat")
  defp emit_tm({:blen, a}, st), do: emit_bin1(a, st, "blen")
  defp emit_tm({:beq, a, b}, st), do: emit_bin2(a, b, st, "beq")

  defp emit_tm({:bsub, s, off, len}, st) do
    with {:ok, lines, es, st} <- emit_many([s, off, len], st) do
      {:ok, lines, "#{st.h["bsub"]}(#{Enum.join(es, ", ")})", st}
    end
  end

  defp emit_tm({:bget, s, i}, st), do: emit_bin2(s, i, st, "bget")
  defp emit_tm({:btil, s, b}, st), do: emit_bin2(s, b, st, "btil")
  defp emit_tm({:baft, s, b}, st), do: emit_bin2(s, b, st, "baft")
  defp emit_tm({:sbytes, a}, st), do: emit_bin1(a, st, "sbytes")
  defp emit_tm({:bunc, s}, st), do: emit_bin1(s, st, "bunc")

  defp emit_tm({:bfold, step, caps, z, s}, st) do
    with {:ok, clines, ces, st} <- emit_caps(caps, st),
         {:ok, zlines, ze, st} <- emit_tm(z, st),
         {:ok, slines, se, st} <- emit_tm(s, st),
         {:ok, sname} <- fetch_step(st, step) do
      {acc, st} = fresh_name(st)
      {cur, st} = fresh_name(st)
      {byte, st} = fresh_name(st)
      {rest, st} = fresh_name(st)
      st = st |> note(acc) |> note(cur) |> note(byte) |> note(rest)
      args = Enum.join(ces ++ [byte, rest, acc], ", ")

      lines =
        clines ++
          zlines ++
          slines ++
          [
            "#{acc} = #{ze}",
            "#{cur} = #{se}",
            "while #{st.a["len"]}(#{cur}) > 0:",
            "    #{byte} = #{cur}[0]",
            "    #{rest} = #{cur}[1:]",
            "    #{acc} = #{sname}(#{args})",
            "    #{cur} = #{rest}"
          ]

      {:ok, lines, acc, st}
    end
  end

  defp emit_tm({:f32, op, _}, _st) do
    {:error, "c:machine: #{Muro.Emit.F32Refuse.op_name(op)}"}
  end

  defp emit_tm({:stream, _, _, _}, _st), do: {:error, "c:stream: stream"}
  defp emit_tm({:uncons, _}, _st), do: {:error, "c:stream: uncons"}
  defp emit_tm(tm, _st), do: {:error, no_py(tm)}

  defp emit_bin1(a, st, tag) do
    with {:ok, lines, e, st} <- emit_tm(a, st) do
      {:ok, lines, "#{st.h[tag]}(#{e})", st}
    end
  end

  defp emit_bin2(a, b, st, tag) do
    with {:ok, la, ea, st} <- emit_tm(a, st),
         {:ok, lb, eb, st} <- emit_tm(b, st) do
      {:ok, la ++ lb, "#{st.h[tag]}(#{ea}, #{eb})", st}
    end
  end

  defp emit_wrd(k, op, args, st) do
    ks = kind_lit(k)

    with {:ok, lines, es, st} <- emit_many(args, st) do
      at = fn i -> Enum.at(es, i) end
      h = st.h

      text =
        case op do
          {:lit, _, n} ->
            host_lit(k, n)

          {:of, _} ->
            "#{h["host"]}(#{ks}, #{at.(0)})"

          :ton ->
            "#{h["ton"]}(#{ks}, #{at.(0)})"

          :add ->
            "#{h["add"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :sub ->
            "#{h["sub"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :mul ->
            "#{h["mul"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :and ->
            "#{h["band"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :or ->
            "#{h["bor"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :xor ->
            "#{h["bxor"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :not ->
            "#{h["bnot"]}(#{ks}, #{at.(0)})"

          :cadd ->
            "#{h["cadd"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :csub ->
            "#{h["csub"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :cmul ->
            "#{h["cmul"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :div ->
            "#{h["div"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :rem ->
            "#{h["rem"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :eq ->
            "#{h["eq"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :lt ->
            "#{h["lt"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :le ->
            "#{h["le"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :shl ->
            "#{h["shl"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          :shr ->
            "#{h["shr"]}(#{ks}, #{at.(0)}, #{at.(1)})"

          {:cast, _} ->
            "#{h["cast"]}(#{ks}, #{at.(0)})"

          true ->
            "\"wtrue\""

          false ->
            "\"wfalse\""

          :some ->
            "(#{py_str("wsome")}, #{at.(0)})"

          :none ->
            "\"wnone\""

          _ ->
            :bad
        end

      if text == :bad do
        {:error, "c:unsupported: word operation has no Python lowering"}
      else
        {:ok, lines, text, st}
      end
    end
  end

  defp kind_lit(k) when is_atom(k), do: py_str(Atom.to_string(k))
  defp kind_lit(_k), do: "\"\""

  defp host_lit(:i64, n) when is_integer(n) and n >= 9_223_372_036_854_775_808 do
    Integer.to_string(n - 18_446_744_073_709_551_616)
  end

  defp host_lit(_k, n) when is_integer(n) and n < 0, do: "(" <> Integer.to_string(n) <> ")"
  defp host_lit(_k, n) when is_integer(n), do: Integer.to_string(n)

  defp arm_cases([], st, _kind, _scr, _res, _first), do: {:ok, [], st}

  defp arm_cases([arm | rest], st, kind, scr, res, first) do
    with {:ok, lines, st} <- one_case(arm, st, kind, scr, res, first),
         {:ok, more, st} <- arm_cases(rest, st, kind, scr, res, false) do
      {:ok, lines ++ more, st}
    end
  end

  defp one_case({:arm, cname, binders, body}, st, kind, scr, res, first) do
    {binds, st2} =
      if kind == :atom do
        {[], st}
      else
        {names, st2} = bind_fields(binders, st)

        lines =
          names
          |> Enum.with_index()
          |> Enum.map(fn {rn, i} -> "#{rn} = #{scr}[#{i + 1}]" end)

        {lines, st2}
      end

    with {:ok, blines, be, st2} <- emit_tm(body, st2) do
      kw = if first, do: "if", else: "elif"
      head = "#{kw} #{arm_test(kind, cname, binders, scr, st)}:"
      lines = [head] ++ indent(binds ++ blines ++ ["#{res} = #{be}"], 4)
      {:ok, lines, %{st | scope: st2.scope, k: st2.k}}
    end
  end

  defp one_case(_arm, _st, _kind, _scr, _res, _first),
    do: {:error, "c:unsupported: match arm is not a constructor"}

  defp emit_arrow(name, body, st) do
    caps = snap(st.live)
    {rn, st2} = bind_var(name, st)

    with {:ok, lines, expr, st2} <- emit_tm(body, st2) do
      {fnm, st} = fresh_name(%{st | scope: st2.scope, k: st2.k, live: st.live})
      params = def_params([rn], caps)
      def_lines = ["def #{fnm}(#{params}):"] ++ indent(lines ++ ["return #{expr}"], 4)
      {:ok, def_lines, fnm, st}
    end
  end

  defp emit_many(ts, st) do
    Enum.reduce_while(ts, {:ok, [], [], st}, fn t, {:ok, lines, exprs, st} ->
      case emit_tm(t, st) do
        {:ok, more, expr, st} -> {:cont, {:ok, lines ++ more, exprs ++ [expr], st}}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  defp emit_caps(caps, st) do
    emit_many(Enum.map(caps, fn {_name, tm} -> tm end), st)
  end

  defp fetch_step(st, step) do
    case Map.get(st.targets, step) do
      %{py: name} ->
        {:ok, name}

      nil ->
        case Map.fetch(st.steps, step) do
          {:ok, name} -> {:ok, name}
          :error -> {:error, "c:unsupported: fold step has no lowering"}
        end
    end
  end

  defp data_expr(cname, []), do: py_str(cname)
  defp data_expr(cname, es), do: "(#{py_str(cname)}, #{Enum.join(es, ", ")})"

  defp callee(fe) do
    if Regex.match?(~r/^[A-Za-z_][A-Za-z0-9_]*$/, fe), do: fe, else: "(#{fe})"
  end

  defp bind_fields(binders, st) do
    Enum.map_reduce(binders, st, fn src, st ->
      {rn, st} = bind_var(src, st)
      {rn, st}
    end)
  end

  defp arm(arms, name) do
    case Enum.find(arms, fn
           {:arm, ^name, _, _} -> true
           _ -> false
         end) do
      {:arm, _, _, _} = found -> found
      _ -> {:error, "c:unsupported: match arm is missing"}
    end
  end

  defp no_py(tm) when is_tuple(tm), do: "c:unsupported: #{elem(tm, 0)} has no Python lowering"
  defp no_py(tm) when is_atom(tm), do: "c:unsupported: #{tm} has no Python lowering"
  defp no_py(_tm), do: "c:unsupported: term has no Python lowering"

  defp fresh_name(st) do
    {rn, scope} = Name.bind(st.h["hole"] <> Integer.to_string(st.k), st.scope)
    {rn, %{st | k: st.k + 1, scope: scope}}
  end

  defp note(st, rn), do: %{st | live: st.live ++ [rn]}

  defp bind_var(src, st) do
    {rn, scope} = bind_source(spell(src), st.scope)
    {rn, %{st | scope: scope, vars: Map.put(st.vars, src, rn), live: st.live ++ [rn]}}
  end

  defp bind_source("_", %Name.Scope{names: names} = scope) do
    chosen = if MapSet.member?(names, "_"), do: next_blank(2, names), else: "_"
    {chosen, %{scope | names: MapSet.put(names, chosen)}}
  end

  defp bind_source(base, scope), do: Name.bind(base, scope)

  defp next_blank(i, names) do
    candidate = "_" <> Integer.to_string(i)
    if MapSet.member?(names, candidate), do: next_blank(i + 1, names), else: candidate
  end

  defp spell(name), do: Pytest.python_base(name)

  # -- recursion graph ------------------------------------------------------

  defp recursive_names(funs) do
    graph = Map.new(funs, fn fun -> {fun.name, calls_of(fun.body)} end)

    Enum.reduce(Map.keys(graph), MapSet.new(), fn name, acc ->
      if reaches?(name, name, graph, MapSet.new()), do: MapSet.put(acc, name), else: acc
    end)
  end

  defp reaches?(origin, name, graph, seen) do
    Enum.any?(Map.get(graph, name, []), fn callee ->
      cond do
        callee == origin -> true
        MapSet.member?(seen, callee) -> false
        true -> reaches?(origin, callee, graph, MapSet.put(seen, callee))
      end
    end)
  end

  defp calls_of(tm), do: tm |> calls_acc([]) |> Enum.uniq()

  defp calls_acc({:call, name, args}, acc), do: Enum.reduce(args, [name | acc], &calls_acc/2)
  defp calls_acc({:lam, _name, _, _, body}, acc), do: calls_acc(body, acc)
  defp calls_acc({:su, t}, acc), do: calls_acc(t, acc)
  defp calls_acc({:pair, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:con, _, _, args}, acc), do: Enum.reduce(args, acc, &calls_acc/2)
  defp calls_acc({:appv, f, a}, acc), do: calls_acc(a, calls_acc(f, acc))
  defp calls_acc({:let, _, _, _, val, body}, acc), do: calls_acc(body, calls_acc(val, acc))
  defp calls_acc({:letp, _, _, e, body}, acc), do: calls_acc(body, calls_acc(e, acc))

  defp calls_acc({:match, scrut, _, arms}, acc) do
    Enum.reduce(arms, calls_acc(scrut, acc), fn
      {:arm, _, _, body}, acc -> calls_acc(body, acc)
      _, acc -> acc
    end)
  end

  defp calls_acc({:wrd, _, _, args}, acc), do: Enum.reduce(args, acc, &calls_acc/2)
  defp calls_acc({:scat, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:slen, a}, acc), do: calls_acc(a, acc)
  defp calls_acc({:seq, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:bcat, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:blen, a}, acc), do: calls_acc(a, acc)
  defp calls_acc({:beq, a, b}, acc), do: calls_acc(b, calls_acc(a, acc))
  defp calls_acc({:bsub, s, off, len}, acc), do: calls_acc(len, calls_acc(off, calls_acc(s, acc)))
  defp calls_acc({:bget, s, i}, acc), do: calls_acc(i, calls_acc(s, acc))
  defp calls_acc({:btil, s, b}, acc), do: calls_acc(b, calls_acc(s, acc))
  defp calls_acc({:baft, s, b}, acc), do: calls_acc(b, calls_acc(s, acc))
  defp calls_acc({:sbytes, a}, acc), do: calls_acc(a, acc)
  defp calls_acc({:bunc, s}, acc), do: calls_acc(s, acc)

  defp calls_acc({:bfold, _step, caps, z, s}, acc) do
    acc = Enum.reduce(caps, acc, fn {_name, tm}, acc -> calls_acc(tm, acc) end)
    calls_acc(s, calls_acc(z, acc))
  end

  defp calls_acc(_tm, acc), do: acc

  defp contains_rec?({:call, name, args}, rec) do
    MapSet.member?(rec, name) or Enum.any?(args, &contains_rec?(&1, rec))
  end

  defp contains_rec?({:lam, _, _, _, _}, _rec), do: false
  defp contains_rec?({:py, _}, _rec), do: false
  defp contains_rec?({:su, t}, rec), do: contains_rec?(t, rec)
  defp contains_rec?({:pair, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)
  defp contains_rec?({:con, _, _, args}, rec), do: Enum.any?(args, &contains_rec?(&1, rec))
  defp contains_rec?({:appv, f, a}, rec), do: contains_rec?(f, rec) or contains_rec?(a, rec)

  defp contains_rec?({:let, _, _, _, val, body}, rec),
    do: contains_rec?(val, rec) or contains_rec?(body, rec)

  defp contains_rec?({:letp, _, _, e, body}, rec),
    do: contains_rec?(e, rec) or contains_rec?(body, rec)

  defp contains_rec?({:match, scrut, _, arms}, rec) do
    contains_rec?(scrut, rec) or
      Enum.any?(arms, fn
        {:arm, _, _, body} -> contains_rec?(body, rec)
        _ -> false
      end)
  end

  defp contains_rec?({:wrd, _, _, args}, rec), do: Enum.any?(args, &contains_rec?(&1, rec))
  defp contains_rec?({:scat, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)
  defp contains_rec?({:slen, a}, rec), do: contains_rec?(a, rec)
  defp contains_rec?({:seq, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)
  defp contains_rec?({:bcat, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)
  defp contains_rec?({:blen, a}, rec), do: contains_rec?(a, rec)
  defp contains_rec?({:beq, a, b}, rec), do: contains_rec?(a, rec) or contains_rec?(b, rec)

  defp contains_rec?({:bsub, s, off, len}, rec) do
    contains_rec?(s, rec) or contains_rec?(off, rec) or contains_rec?(len, rec)
  end

  defp contains_rec?({:bget, s, i}, rec), do: contains_rec?(s, rec) or contains_rec?(i, rec)
  defp contains_rec?({:btil, s, b}, rec), do: contains_rec?(s, rec) or contains_rec?(b, rec)
  defp contains_rec?({:baft, s, b}, rec), do: contains_rec?(s, rec) or contains_rec?(b, rec)
  defp contains_rec?({:sbytes, a}, rec), do: contains_rec?(a, rec)
  defp contains_rec?({:bunc, s}, rec), do: contains_rec?(s, rec)

  defp contains_rec?({:bfold, _step, caps, z, s}, rec) do
    contains_rec?(z, rec) or contains_rec?(s, rec) or
      Enum.any?(caps, fn {_name, tm} -> contains_rec?(tm, rec) end)
  end

  defp contains_rec?(_tm, _rec), do: false

  # -- suspension -----------------------------------------------------------

  defp lift({:call, name, args} = tm, rec) do
    case lift_list(args, rec) do
      {:ok, index, call, rebuild} ->
        {:ok, call, fn hole -> {:call, name, List.replace_at(args, index, rebuild.(hole))} end}

      :none ->
        if MapSet.member?(rec, name), do: {:ok, tm, fn hole -> hole end}, else: :none
    end
  end

  defp lift({:lam, _, _, _, _}, _rec), do: :none
  defp lift({:py, _}, _rec), do: :none
  defp lift({:su, t}, rec), do: lift_one(t, rec, fn hole -> {:su, hole} end)

  defp lift({:pair, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:pair, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:pair, a, hole} end)
    end
  end

  defp lift({:con, data, cname, args}, rec) do
    lift_kids(args, rec, fn args -> {:con, data, cname, args} end)
  end

  defp lift({:appv, f, a}, rec) do
    case lift(f, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:appv, rebuild.(hole), a} end}
      :none -> lift_one(a, rec, fn hole -> {:appv, f, hole} end)
    end
  end

  defp lift({:let, name, lay, g, val, body}, rec) do
    case lift(val, rec) do
      {:ok, call, rebuild} ->
        {:ok, call, fn hole -> {:let, name, lay, g, rebuild.(hole), body} end}

      :none ->
        lift_one(body, rec, fn hole -> {:let, name, lay, g, val, hole} end)
    end
  end

  defp lift({:letp, a, b, e, body}, rec) do
    case lift(e, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:letp, a, b, rebuild.(hole), body} end}
      :none -> lift_one(body, rec, fn hole -> {:letp, a, b, e, hole} end)
    end
  end

  defp lift({:match, scrut, kind, arms}, rec) do
    case lift(scrut, rec) do
      {:ok, call, rebuild} ->
        {:ok, call, fn hole -> {:match, rebuild.(hole), kind, arms} end}

      :none ->
        lift_arms(arms, rec, fn arms -> {:match, scrut, kind, arms} end)
    end
  end

  defp lift({:wrd, k, op, args}, rec),
    do: lift_kids(args, rec, fn args -> {:wrd, k, op, args} end)

  defp lift({:scat, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:scat, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:scat, a, hole} end)
    end
  end

  defp lift({:slen, a}, rec), do: lift_one(a, rec, fn hole -> {:slen, hole} end)

  defp lift({:seq, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:seq, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:seq, a, hole} end)
    end
  end

  defp lift({:bcat, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:bcat, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:bcat, a, hole} end)
    end
  end

  defp lift({:blen, a}, rec), do: lift_one(a, rec, fn hole -> {:blen, hole} end)

  defp lift({:beq, a, b}, rec) do
    case lift(a, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:beq, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:beq, a, hole} end)
    end
  end

  defp lift({:bsub, s, off, len}, rec) do
    lift_kids([s, off, len], rec, fn [s, off, len] -> {:bsub, s, off, len} end)
  end

  defp lift({:bget, s, i}, rec) do
    case lift(s, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:bget, rebuild.(hole), i} end}
      :none -> lift_one(i, rec, fn hole -> {:bget, s, hole} end)
    end
  end

  defp lift({:btil, s, b}, rec) do
    case lift(s, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:btil, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:btil, s, hole} end)
    end
  end

  defp lift({:baft, s, b}, rec) do
    case lift(s, rec) do
      {:ok, call, rebuild} -> {:ok, call, fn hole -> {:baft, rebuild.(hole), b} end}
      :none -> lift_one(b, rec, fn hole -> {:baft, s, hole} end)
    end
  end

  defp lift({:sbytes, a}, rec), do: lift_one(a, rec, fn hole -> {:sbytes, hole} end)
  defp lift({:bunc, s}, rec), do: lift_one(s, rec, fn hole -> {:bunc, hole} end)

  defp lift({:bfold, step, caps, z, s}, rec) do
    case lift_caps(caps, rec, fn caps -> {:bfold, step, caps, z, s} end) do
      {:ok, _, _} = hit ->
        hit

      :none ->
        case lift(z, rec) do
          {:ok, call, rebuild} ->
            {:ok, call, fn hole -> {:bfold, step, caps, rebuild.(hole), s} end}

          :none ->
            lift_one(s, rec, fn hole -> {:bfold, step, caps, z, hole} end)
        end
    end
  end

  defp lift(_tm, _rec), do: :none

  defp lift_one(tm, rec, rebuild) do
    case lift(tm, rec) do
      {:ok, call, inner} -> {:ok, call, fn hole -> rebuild.(inner.(hole)) end}
      :none -> :none
    end
  end

  defp lift_kids(items, rec, rebuild) do
    case lift_list(items, rec) do
      {:ok, index, call, inner} ->
        {:ok, call, fn hole -> rebuild.(List.replace_at(items, index, inner.(hole))) end}

      :none ->
        :none
    end
  end

  defp lift_list(items, rec), do: lift_list(items, rec, 0)
  defp lift_list([], _rec, _index), do: :none

  defp lift_list([item | rest], rec, index) do
    case lift(item, rec) do
      {:ok, call, rebuild} -> {:ok, index, call, rebuild}
      :none -> lift_list(rest, rec, index + 1)
    end
  end

  defp lift_caps(caps, rec, rebuild) do
    case lift_list(Enum.map(caps, fn {_name, tm} -> tm end), rec) do
      {:ok, index, call, inner} ->
        {:ok, call,
         fn hole ->
           rebuild.(List.update_at(caps, index, fn {name, _tm} -> {name, inner.(hole)} end))
         end}

      :none ->
        :none
    end
  end

  defp lift_arms([], _rec, _rebuild), do: :none

  defp lift_arms([{:arm, cname, binders, body} | rest], rec, rebuild) do
    case lift(body, rec) do
      {:ok, call, inner} ->
        {:ok, call, fn hole -> rebuild.([{:arm, cname, binders, inner.(hole)} | rest]) end}

      :none ->
        case lift_arms(rest, rec, fn arms -> arms end) do
          {:ok, call, inner} ->
            {:ok, call, fn hole -> rebuild.([{:arm, cname, binders, body} | inner.(hole)]) end}

          :none ->
            :none
        end
    end
  end

  defp lift_arms([_ | rest], rec, rebuild), do: lift_arms(rest, rec, rebuild)

  # -- names and refusals ---------------------------------------------------

  defp refuse_protocol(book) do
    Enum.find_value(book, :ok, fn entry ->
      kind = Map.get(entry, :kind)
      name = Map.get(entry, :name)

      cond do
        kind in @session_kinds ->
          {:error, refusal("c:session", name, Atom.to_string(kind))}

        kind == :family ->
          {:error, refusal("c:unsupported", name, "family")}

        kind == :temporal ->
          {:error, refusal("c:unsupported", name, "temporal")}

        true ->
          nil
      end
    end)
  end

  defp refuse_host(book) do
    case Muro.Emit.JS.Host.crosses(book) do
      {:ok, []} -> :ok
      {:ok, [_ | _]} -> {:error, "c:host (cross)"}
      {:error, msg} -> {:error, msg}
    end
  end

  defp elaborate_named(book) do
    case IR.elaborate(book, closures: true, refuse_f32: true) do
      {:ok, funs} ->
        {:ok, funs}

      {:error, {:named, reason, name}} ->
        {:error, refusal(reason, name, construct_of(book, name, reason))}

      {:error, reason} ->
        {:error, refusal(reason, nil, nil)}
    end
  end

  defp construct_of(book, name, reason)
       when reason in ["c:machine", "c:stream"] and is_binary(name) do
    case Enum.find(book, &(Map.get(&1, :name) == name and Map.has_key?(&1, :body))) do
      nil ->
        nil

      d ->
        form = if reason == "c:machine", do: &machine_form/1, else: &stream_form/1
        find_form(Map.get(d, :type), form) || find_form(Map.get(d, :body), form)
    end
  end

  defp construct_of(_book, _name, _reason), do: nil

  defp find_form(term, form) do
    case form.(term) do
      nil -> walk_form(term, form)
      hit -> hit
    end
  end

  defp walk_form(term, form) when is_tuple(term) do
    term |> Tuple.to_list() |> Enum.find_value(&find_form(&1, form))
  end

  defp walk_form(term, form) when is_list(term), do: Enum.find_value(term, &find_form(&1, form))
  defp walk_form(_term, _form), do: nil

  defp machine_form({:f32, op, _}), do: Muro.Emit.F32Refuse.op_name(op)
  defp machine_form(:f32ty), do: "F32"
  defp machine_form({:tensor, _, _}), do: "Tensor"
  defp machine_form({:packi, _, _}), do: "packI"
  defp machine_form({:addi, _, _}), do: "addi"
  defp machine_form({:muli, _, _}), do: "muli"
  defp machine_form({:addt, _, _}), do: "addt"
  defp machine_form({:toi64, _}), do: "toI64"
  defp machine_form(_), do: nil

  defp stream_form({:nu, _, _}), do: "ν"
  defp stream_form({:nu, _}), do: "ν"
  defp stream_form({:always, _, _, _}), do: "Always"
  defp stream_form({:always, _, _}), do: "Always"
  defp stream_form({:bisim, _, _}), do: "~"
  defp stream_form(_), do: nil

  defp refusal(reason, name, construct \\ nil)

  defp refusal(reason, name, construct) when is_binary(reason) do
    {code, detail} = split_refusal(reason)

    if code in @refusal_codes do
      built =
        cond do
          is_binary(construct) and construct != "" -> construct
          is_binary(detail) and detail != "" -> detail
          true -> nil
        end

      named = is_binary(name) and name != ""

      cond do
        named and built -> "#{code} in #{name} (#{built})"
        named -> "#{code} in #{name}"
        built -> "#{code} (#{built})"
        true -> code
      end
    else
      reason
    end
  end

  defp refusal(reason, _name, _construct), do: reason

  defp split_refusal(reason) do
    case String.split(reason, ": ", parts: 2) do
      [code, detail] -> {code, detail}
      [code] -> {code, nil}
    end
  end

  # -- text -----------------------------------------------------------------

  # Comments may precede the future import. The import stays the first
  # statement, including after `muro gen` prepends its header.
  defp pyi(stem, compiled, book) do
    runs = Enum.map(compiled, &(&1.head <> " ..."))
    repr = Muro.Emit.Python.Repr.stub(book)
    {binds, unknown_any} = stub_binds(runs)
    body = Enum.join(Enum.reject([binds, repr, Enum.join(runs, "\n\n")], &(&1 == "")), "\n\n")
    imports = stub_imports(body, unknown_any)

    """
    # generated by muro. Do not edit.
    # #{stem}
    # Running values stay tuples. A dataclass names the fields of a represented constructor in that order. Evidence is None.
    from __future__ import annotations
    #{imports}
    #{body}
    """
  end

  defp stub_binds(heads) do
    idents =
      heads
      |> Enum.join("\n")
      |> then(&Regex.scan(~r/_muro_[A-Za-z0-9_]+/, &1))
      |> Enum.map(&hd/1)
      |> Enum.uniq()

    Enum.map_reduce(idents, false, fn ident, any? ->
      case stub_alias(ident) do
        {:ok, target} -> {"#{ident} = #{target}", any?}
        :any -> {"#{ident} = Any", true}
      end
    end)
    |> then(fn {lines, any?} -> {Enum.join(lines, "\n"), any?} end)
  end

  # `_muro_int` and `_muro_int_2` are the claimed alias of `int`.
  defp stub_alias("_muro_" <> rest) do
    known = ~w(object tuple bytes list dict bool str int)

    case Enum.find(known, &stub_alias?(rest, &1)) do
      nil -> :any
      tag -> {:ok, tag}
    end
  end

  defp stub_alias(_), do: :any

  defp stub_alias?(rest, tag) do
    case String.replace_prefix(rest, tag, "") do
      "" -> true
      "_" <> digits -> digits =~ ~r/^[0-9]+$/
      _ -> false
    end
  end

  defp stub_imports(body, unknown_any) do
    typing =
      [
        {"Any", unknown_any or stub_uses?(body, "Any")},
        {"Literal", stub_uses?(body, "Literal")},
        {"TypedDict", stub_uses?(body, "TypedDict")}
      ]
      |> Enum.filter(&elem(&1, 1))
      |> Enum.map(&elem(&1, 0))

    lines =
      []
      |> then(fn lines ->
        if typing == [],
          do: lines,
          else: lines ++ ["from typing import " <> Enum.join(typing, ", ")]
      end)
      |> then(fn lines ->
        if String.contains?(body, "@dataclass"),
          do: lines ++ ["from dataclasses import dataclass"],
          else: lines
      end)

    if lines == [], do: "", else: Enum.join(lines, "\n") <> "\n"
  end

  defp stub_uses?(body, name) do
    Regex.match?(~r/(?<![A-Za-z0-9_])#{name}(?![A-Za-z0-9_])/, body)
  end

  defp source(stem, compiled, codec, runtime) do
    body =
      [runtime, Enum.map_join(compiled, "\n\n", & &1.text), codec]
      |> Enum.reject(&(&1 == ""))
      |> Enum.join("\n\n")

    """
    # generated by muro. Do not edit.
    # #{stem}
    # Nat is an int. A nullary constructor is its name as a str.
    # A constructor with fields is a tuple, name first. A pair is a tuple.
    # Unit is None. A word is an int, and I64 is signed.
    # WBool is "wtrue" or "wfalse". Opt is "wnone" or ("wsome", payload).
    # A string is a str. Bytes are bytes.
    # There is no verified compilation. After the proved fragment, tests and trust take over.
    from __future__ import annotations

    #{body}
    """
  end

  # Aliases are bound before any run, and every binder is claimed against
  # those names, so a run or a parameter named `len` or `int` does not
  # hide the builtin a helper calls. Word values are the pytest host
  # form: unsigned residue, I64 signed. `shr` of I64 is an arithmetic shift.
  defp runtime_text(st) do
    h = st.h
    a = st.a
    c = st.c

    """
    #{c["mask"]} = {"u8": 256, "u32": 4294967296, "u64": 18446744073709551616, "i64": 18446744073709551616}
    #{c["bits"]} = {"u8": 8, "u32": 32, "u64": 64, "i64": 64}
    #{c["half"]} = 9223372036854775808
    #{alias_binds(a)}
    #{float_bind(st.repr)}

    class #{h["go"]}:
        __slots__ = ("fn",)
        def __init__(self, fn):
            self.fn = fn

    def #{h["abort"]}():
        raise #{a["RuntimeError"]}("Empty")

    def #{h["pred"]}(n):
        if #{a["type"]}(n) is #{a["int"]} and n > 0:
            return n - 1
        return 0

    def #{h["bounce"]}(start):
        stack = []
        value = start(stack)
        while True:
            if #{a["isinstance"]}(value, #{h["go"]}):
                value = value.fn()
                continue
            if not stack:
                return value
            value = stack.pop()(value)

    def #{h["res"]}(k, n):
        return n % #{c["mask"]}[k]

    def #{h["host"]}(k, n):
        r = n % #{c["mask"]}[k]
        if k == "i64" and r >= #{c["half"]}:
            return r - #{c["mask"]}["i64"]
        return r

    def #{h["add"]}(k, x, y):
        return #{h["host"]}(k, #{h["res"]}(k, x) + #{h["res"]}(k, y))

    def #{h["sub"]}(k, x, y):
        return #{h["host"]}(k, #{h["res"]}(k, x) - #{h["res"]}(k, y))

    def #{h["mul"]}(k, x, y):
        return #{h["host"]}(k, #{h["res"]}(k, x) * #{h["res"]}(k, y))

    def #{h["band"]}(k, x, y):
        return #{h["host"]}(k, #{h["res"]}(k, x) & #{h["res"]}(k, y))

    def #{h["bnot"]}(k, x):
        return #{h["host"]}(k, #{c["mask"]}[k] - 1 - #{h["res"]}(k, x))

    def #{h["bor"]}(k, x, y):
        return #{h["host"]}(k, #{h["res"]}(k, x) | #{h["res"]}(k, y))

    def #{h["bxor"]}(k, x, y):
        return #{h["host"]}(k, #{h["res"]}(k, x) ^ #{h["res"]}(k, y))

    def #{h["wbool"]}(flag):
        if flag is True:
            return "wtrue"
        return "wfalse"

    def #{h["eq"]}(k, x, y):
        return #{h["wbool"]}(#{h["res"]}(k, x) == #{h["res"]}(k, y))

    def #{h["lt"]}(k, x, y):
        if k == "i64":
            return #{h["wbool"]}(#{h["host"]}(k, x) < #{h["host"]}(k, y))
        return #{h["wbool"]}(#{h["res"]}(k, x) < #{h["res"]}(k, y))

    def #{h["le"]}(k, x, y):
        if #{h["eq"]}(k, x, y) == "wtrue" or #{h["lt"]}(k, x, y) == "wtrue":
            return "wtrue"
        return "wfalse"

    def #{h["shl"]}(k, x, n):
        if #{a["type"]}(n) is not #{a["int"]} or n < 0 or n >= #{c["bits"]}[k]:
            return 0
        return #{h["host"]}(k, #{h["res"]}(k, x) << n)

    def #{h["shr"]}(k, x, n):
        if #{a["type"]}(n) is not #{a["int"]} or n < 0:
            return 0
        if k == "i64":
            x = #{h["host"]}(k, x)
            if n >= 64:
                return -1 if x < 0 else 0
            return x >> n
        if n >= #{c["bits"]}[k]:
            return 0
        return #{h["res"]}(k, x) >> n

    def #{h["ton"]}(k, x):
        return #{h["res"]}(k, x)

    def #{h["cast"]}(k, n):
        return #{h["host"]}(k, n)

    def #{h["cadd"]}(k, x, y):
        if k == "i64":
            z = #{h["host"]}(k, x) + #{h["host"]}(k, y)
            if -#{c["half"]} <= z <= #{c["half"]} - 1:
                return ("wsome", z)
            return "wnone"
        s = #{h["res"]}(k, x) + #{h["res"]}(k, y)
        if s < #{c["mask"]}[k]:
            return ("wsome", s)
        return "wnone"

    def #{h["csub"]}(k, x, y):
        if k == "i64":
            z = #{h["host"]}(k, x) - #{h["host"]}(k, y)
            if -#{c["half"]} <= z <= #{c["half"]} - 1:
                return ("wsome", z)
            return "wnone"
        x = #{h["res"]}(k, x)
        y = #{h["res"]}(k, y)
        if y <= x:
            return ("wsome", x - y)
        return "wnone"

    def #{h["cmul"]}(k, x, y):
        if k == "i64":
            z = #{h["host"]}(k, x) * #{h["host"]}(k, y)
            if -#{c["half"]} <= z <= #{c["half"]} - 1:
                return ("wsome", z)
            return "wnone"
        s = #{h["res"]}(k, x) * #{h["res"]}(k, y)
        if s < #{c["mask"]}[k]:
            return ("wsome", s)
        return "wnone"

    def #{h["div"]}(k, x, y):
        if k == "i64":
            x = #{h["host"]}(k, x)
            y = #{h["host"]}(k, y)
            if y == 0 or (x == -#{c["half"]} and y == -1):
                return "wnone"
            sign = -1 if (x < 0) != (y < 0) else 1
            mag = x if x >= 0 else -x
            den = y if y >= 0 else -y
            return ("wsome", sign * (mag // den))
        y = #{h["res"]}(k, y)
        if y == 0:
            return "wnone"
        return ("wsome", #{h["res"]}(k, x) // y)

    def #{h["rem"]}(k, x, y):
        got = #{h["div"]}(k, x, y)
        if got == "wnone":
            return "wnone"
        if k == "i64":
            x = #{h["host"]}(k, x)
            y = #{h["host"]}(k, y)
        else:
            x = #{h["res"]}(k, x)
            y = #{h["res"]}(k, y)
        return ("wsome", x - got[1] * y)

    def #{h["bcat"]}(a, b):
        if #{a["len"]}(a) == 0:
            return b
        if #{a["len"]}(b) == 0:
            return a
        return a + b

    def #{h["blen"]}(a):
        return #{a["len"]}(a)

    def #{h["beq"]}(a, b):
        return #{h["wbool"]}(a == b)

    def #{h["bsub"]}(s, off, n):
        if #{a["type"]}(off) is not #{a["int"]} or #{a["type"]}(n) is not #{a["int"]} or off < 0 or n < 0:
            return #{a["bytes"]}()
        ln = #{a["len"]}(s)
        if off > ln or n > ln - off:
            return #{a["bytes"]}()
        return s[off:off + n]

    def #{h["bget"]}(s, i):
        if #{a["type"]}(i) is not #{a["int"]} or i < 0 or i >= #{a["len"]}(s):
            return "wnone"
        return ("wsome", s[i])

    def #{h["btil"]}(s, b):
        if #{a["type"]}(b) is not #{a["int"]} or b < 0 or b > 255:
            return s
        i = s.find(#{a["bytes"]}([b]))
        if i < 0:
            return s
        return s[:i]

    def #{h["baft"]}(s, b):
        if #{a["type"]}(b) is not #{a["int"]} or b < 0 or b > 255:
            return #{a["bytes"]}()
        i = s.find(#{a["bytes"]}([b]))
        if i < 0:
            return #{a["bytes"]}()
        return s[i + 1:]

    def #{h["sbytes"]}(a):
        return a.encode("utf-8")

    def #{h["bunc"]}(s):
        if #{a["len"]}(s) == 0:
            return "nothing"
        return ("just", (s[0], s[1:]))
    """
    |> String.trim()
  end

  defp py_str(s) when is_binary(s) do
    body =
      s
      |> :unicode.characters_to_list()
      |> Enum.map_join(&py_scalar/1)

    "\"" <> body <> "\""
  end

  defp py_scalar(?\\), do: "\\\\"
  defp py_scalar(?"), do: "\\\""
  defp py_scalar(?\n), do: "\\n"
  defp py_scalar(?\r), do: "\\r"
  defp py_scalar(?\t), do: "\\t"

  defp py_scalar(n) when n < 0x20 or n == 0x7F do
    "\\u" <> (n |> Integer.to_string(16) |> String.pad_leading(4, "0"))
  end

  defp py_scalar(n), do: <<n::utf8>>

  defp alias_binds(a) do
    Enum.map_join(@aliases, "\n", fn tag -> "#{a[tag]} = #{tag}" end)
  end

  # A number codec calls `float` through this name. The binding is before
  # every `def`, so a run named `float` does not capture it. Books that
  # do not use a number plan omit the line.
  defp float_bind(repr) when is_map(repr) do
    case Map.get(repr, "_muro_float") do
      nil -> ""
      name -> "#{name} = float"
    end
  end

  # Printable ASCII stays, with the same escapes pytest uses. Every other
  # octet is `\xNN`. The literal does not call `bytes`, so a binder of
  # that name cannot capture it.
  defp py_bytes(bin) when is_binary(bin) do
    body = for <<byte <- bin>>, into: "", do: py_byte(byte)
    "b\"" <> body <> "\""
  end

  defp py_byte(?"), do: "\\\""
  defp py_byte(?\\), do: "\\\\"
  defp py_byte(?\n), do: "\\n"
  defp py_byte(?\r), do: "\\r"
  defp py_byte(?\t), do: "\\t"
  defp py_byte(byte) when byte >= 32 and byte <= 126, do: <<byte>>
  defp py_byte(byte), do: "\\x" <> hex_byte(byte)

  defp hex_byte(n) do
    n |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(2, "0")
  end

  defp contract_lam(name, body) do
    case eta_callee(name, body) do
      {:ok, {:var, _} = var} ->
        var

      {:ok, {:funref, _} = ref} ->
        ref

      {:ok, {:lam, ename, _, _, ebody} = lam} ->
        case contract_lam(ename, ebody) do
          :keep -> lam
          other -> other
        end

      :no ->
        :keep
    end
  end

  defp eta_callee(name, {:appv, fun, {:var, name}}) do
    if occurs?(name, fun) or not eta_value?(fun), do: :no, else: {:ok, fun}
  end

  defp eta_callee(name, {:call, fname, [{:var, name}]}), do: {:ok, {:funref, fname}}
  defp eta_callee(_name, _body), do: :no

  defp eta_value?({:var, _}), do: true
  defp eta_value?({:lam, name, _, _, _}) when is_binary(name), do: true
  defp eta_value?(_other), do: false

  defp occurs?(name, {:var, name}), do: true
  defp occurs?(_name, {:var, _}), do: false
  defp occurs?(name, {:lam, _, _, _, body}), do: occurs?(name, body)
  defp occurs?(name, {:call, _, args}), do: Enum.any?(args, &occurs?(name, &1))
  defp occurs?(name, {:appv, f, a}), do: occurs?(name, f) or occurs?(name, a)
  defp occurs?(name, {:su, t}), do: occurs?(name, t)
  defp occurs?(name, {:pair, a, b}), do: occurs?(name, a) or occurs?(name, b)
  defp occurs?(name, {:con, _, _, args}), do: Enum.any?(args, &occurs?(name, &1))
  defp occurs?(name, {:let, _, _, _, val, body}), do: occurs?(name, val) or occurs?(name, body)
  defp occurs?(name, {:letp, _, _, e, body}), do: occurs?(name, e) or occurs?(name, body)

  defp occurs?(name, {:match, scrut, _, arms}) do
    occurs?(name, scrut) or
      Enum.any?(arms, fn
        {:arm, _, _, body} -> occurs?(name, body)
        _ -> false
      end)
  end

  defp occurs?(_name, _other), do: false
end
