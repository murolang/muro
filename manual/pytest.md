---
title: Pytest
slug: pytest
order: 28
summary: A book's closed equations become one pytest module, and a book with sessions, choreographies, or keyed families also emits an order checker and one order test per protocol. checker on a pytest entry writes that checker as its own module, which imports only the standard library, and the test file imports it. --checker-only prints that module. The tests call a Python module the host names. A skip is a marked test and is recorded.
---

# Pytest

In brief: `mix muro.emit path.muro --backend pytest` prints one pytest module for the closed equations in that file. The equations are the ones [Closed equations as tests](exunit.md) collects, in the same order, including `--imports`. `mix muro.gen` writes the same module when an entry sets `kind: :pytest`. Each equation is one test. A skip is a `pytest.mark.skip` test, and it is also returned in the skip list. The count of equation tests plus the count of skips is the count of candidates. A book with a session, a choreography, or a keyed family also carries an order checker and one order test per protocol in that same module. `checker` on the pytest entry writes that checker to its own file, which imports only the standard library, and the test file imports it. `mix muro.emit path.muro --backend pytest --checker-only` prints that module and writes no file. Those order tests are counted in `tests`. A missing recorder skips at run time and is not one of the skips in that count. The suite calls a Python module the host names. With `MURO_IMPL_<STEM>` unset, that module is the file `--backend python` writes: the stem folded to an identifier, or `<name>_muro` when that identifier is a standard-library module or a hard keyword. `string.muro` imports `string_muro`. `class.muro` imports `class_muro`. The variable overrides that name and is still the book stem, so `string.muro` is `MURO_IMPL_STRING`. The host puts that file on the path. The suite does not write the module. A file of `param`s is a suite.

## The test

One test per equation. The function name is `test_` plus the evidence definition's name, folded to a Python identifier. The pytest id is `"<file> <def-name>"`. The assertion message is `"<file>:<line> <def-name>"`.

```python
@pytest.mark.parametrize("_muro_id", ["rounding.muro round-ok"], ids=["rounding.muro round-ok"])
def test_round_ok(_muro_id, muro_impl):
    assert muro_impl.round(1) == 1, "rounding.muro:4 round-ok"
```

The path is the same label the ExUnit suite uses: relative to the project root under `mix muro.gen`, relative to the current directory under `mix muro.emit`, never absolute. A hyphenated Muro name stays inside the id and the message. The function name is only the Python identifier. A failure shows the id and the assertion message, so the equation name is in the output.

A skipped equation is still a test. It does not take `muro_impl`, so a missing implementation does not hide it.

```python
@pytest.mark.skip(reason="keep-eq (rounding.muro:42): result normal form is a stream")
@pytest.mark.parametrize("_muro_id", ["rounding.muro keep-eq"], ids=["rounding.muro keep-eq"])
def test_keep_eq(_muro_id):
    pass
```

The reason is `"<def-name> (<file>:<line>): <reason>"`. The structural reasons are the ones on the ExUnit page: an erased argument, an arity that does not match, a `run internal`, a prelude run the book does not define, a name that is not a run, a param reached inside a value, and a value that does not normalize. A value this printer cannot write is a skip too. A function, a stream, a machine term, an open term, and a shape with no literal use the same sentences as ExUnit (`normal form is a function`, `a stream`, `a machine term`, `is not closed`, `has no literal`). A word that is not a literal, a string that is not a literal or is not valid UTF-8, and bytes that are not a literal name that fact (`normal form is a word that is not a literal`, and the same shape for a string or for bytes).

`mix muro.emit --backend pytest` prints the module on standard output. Each skip goes to standard error, then `N tests, M skipped`, including when nothing was skipped. `--node` with this backend is refused (`--node writes the placement calls`).

A book with no closed equations and no protocol prints the fixture and no tests. A book with a protocol and no closed equations prints the checker and one order test per protocol.

## Names

A source name becomes a Python identifier in four steps.

1. Replace each `-` with `_`.
2. If the result matches `[A-Za-z_][A-Za-z0-9_]*` and is not a keyword, use it.
3. If it is a keyword, append `_`. `class` is `class_`, `None` is `None_`, `lambda` is `lambda_`, `def` is `def_`.
4. Otherwise replace each character outside `[A-Za-z0-9_]` with `_`. Runs of `_` stay. An empty result, or one that starts with a digit, gains the prefix `muro_`. If that result is a keyword, append `_`.

`match` and `case` stay. They are soft keywords. The hard keywords are `False`, `None`, `True`, `and`, `as`, `assert`, `async`, `await`, `break`, `class`, `continue`, `def`, `del`, `elif`, `else`, `except`, `finally`, `for`, `from`, `global`, `if`, `import`, `in`, `is`, `lambda`, `nonlocal`, `not`, `or`, `pass`, `raise`, `return`, `try`, `while`, `with`, and `yield`.

The test function claims `test_` plus that fold, in book order, over every candidate, tests and skips together. A second claim of the same base is the base plus `_` and a decimal starting at 2. `round-ok` and `round_ok` are `test_round_ok` and `test_round_ok_2`. The claim is on the whole name, so a second `class` is `test_class__2`.

A call uses the same fold on the run's name, claimed across the book's definitions the way the ExUnit suite claims Elixir names, including a `param` and a `run internal`. The call is `muro_impl.<name>(args)`. The arity is the non-erased binders. Two runs that fold to one identifier are `round` and `round_2`.

The default module is that fold, then `<name>_muro` when the folded name is a standard-library module or a hard keyword. `rounding.muro` calls `rounding.round`. `word-kind.muro` calls `word_kind`. `string.muro` calls `string_muro`. `class.muro` calls `class_muro`. `2nd.muro` calls `muro_2nd`. A run named `class` is still the function `class_`. The module file is `class_muro.py`.

## The implementation

The module is chosen in three places. The default is the module name above. `--impl` on `mix muro.emit`, and `impl:` on a `kind: :pytest` entry, bake another name into the file. At run time the environment variable overrides that name, and the file's bytes do not change.

The variable is `MURO_IMPL_` plus the stem. Hyphens become `_`, every other character outside `[A-Za-z0-9_]` becomes `_`, and the result is uppercased. `rounding.muro` is `MURO_IMPL_ROUNDING`. `half_ok.muro` is `MURO_IMPL_HALF_OK`. `word-kind.muro` is `MURO_IMPL_WORD_KIND`. `2nd.muro` is `MURO_IMPL_2ND`. `string.muro` is `MURO_IMPL_STRING`. The stem is the file's basename, not the `muro_` prefix of a digit fold, not the `_muro` suffix of a renamed module, and not the module `--impl` baked in.

The fold is not injective. `foo-bar.muro` and `foo_bar.muro` are both `MURO_IMPL_FOO_BAR`. `Foo.muro` and `foo.muro` are both `MURO_IMPL_FOO`. `a/foo-bar.muro` and `b/foo_bar.muro` fold together, because only the basename is used. `mix muro.gen` refuses a manifest whose pytest entries fold to one variable. The message names that variable and each entry.

The fixture reads `os.environ.get` of that variable, and otherwise the baked default, then `importlib.import_module`. It is module-scoped. A module that cannot be imported fails before the tests, and the message names the module: `implementation module rounding could not be imported`. A called function that is missing, or whose signature does not accept the arity, fails the same way and names `round/1`. Several missing functions are joined in that message. `inspect.signature` decides the arity. A function that raises `ValueError` or `TypeError` from `signature` is accepted. A varargs parameter accepts an arity at least the required positional count. Otherwise the arity must sit between the required positional count and the positional count. Only the functions the runnable tests call are checked. A skipped test is not in that list.

`--impl` and `impl:` are a dotted Python module. Each segment is an identifier and not a keyword. `pkg.rounding` is accepted. `class`, `my.class`, `.rounding`, and `1bad` are refused: `impl must be a Python module name`. `--impl` with any other backend is `--impl is only valid with --backend pytest, --backend rust-test, --backend csharp-test, or --backend fsharp-test`.

The module defines `MURO_BOOK`, the book sha256, the same hash an ExUnit suite stores in `@muro_book`.

## Values

Arguments and the result are normalized with the checker's fuel (`Muro.Check.normalize/3`, default 2000), the same normalization the ExUnit suite uses. `Muro.Emit.Pytest.print_value/2` is the one printer. A `repr` plugs in there.

| Muro value | Python |
| --- | --- |
| `Nat`, including `0` and `suc` | a non-negative `int` |
| `U8`, `U32`, `U64` | an `int`, the residue `0` … `2ʷ − 1` |
| `I64` | an `int`, the signed value |
| constructor with no fields | the muro name as a `str`: `"red"`, `"nil"`, `"wtrue"`, `"wfalse"`, `"wnone"` |
| constructor with fields | a tuple, the name first: `("box", 2)`, `("cons", 1, "nil")`, `("wsome", 5)` |
| pair | a 2-tuple: `(1, 2)` |
| `tt` | `None` |
| atom | the name as a `str` |
| string literal | a `str`, when the text is valid UTF-8 |
| bytes literal | a `bytes` value: `b"ab"` |

A word in the checker is a residue, `0` … `2ʷ − 1`. `U8`, `U32`, and `U64` print that residue. `I64` prints the signed value: a residue below `2⁶³` stays, and any other residue is that residue minus `2⁶⁴`. `subi (toI64 0) (toI64 1)` is the residue `2⁶⁴ − 1` and prints `-1`. The minimum `I64` prints `-9223372036854775808`. Elixir emit prints the residue, not this signed integer. Elixir prints `WBool` as `true` or `false` and `Opt` as `{:some, n}` or `:none`. This module prints the muro names `"wtrue"`, `"wfalse"`, `"wnone"`, and `("wsome", n)`.

A nullary constructor is the string. It is not a 1-tuple. A constructor is a data constructor declared in the book.

A string built by `strCat`, and a string built by reading bytes, prints when every piece is a literal and the text is valid UTF-8. Bytes built by concatenation print when every piece is a literal. Anything else in that family is a skip.

A function, a stream, an open name, `F32`, `Tensor`, and a word operation that does not reduce to a literal are skips. A word equation that ExUnit skips as a machine term is a test here when the normal form is a literal.

The encoding is not injective across types. A `String` and a nullary constructor are both a Python `str`. A `Nat` and a `U8` are both a Python `int`. A pair whose first component is a string and a unary constructor can also coincide: `("box", 2)` is that pair and it is `box` of `2`. A cross-type `==` can therefore pass when the two sides have different Muro types. Same-type literals are sound. A form this printer cannot write is a skip, and a skip is not compared.

## Param libraries

`Muro.emit_pytest/2`, `mix muro.emit --backend pytest`, and a `kind: :pytest` entry check a library of unsupplied `param`s as assumptions (`params: :open`). `mix muro.check`, and every backend other than `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test`, still refuse the file. A `run` param at the head of a side is a call, `muro_impl.p()`. An `evidence` param is not a call and not a candidate.

`--imports` collects the same files the ExUnit flag collects. It is an error with any backend other than `exunit`, `pytest`, `rust-test`, `csharp-test`, and `fsharp-test`: `--imports is only valid with --backend exunit, --backend pytest, --backend rust-test, --backend csharp-test, or --backend fsharp-test`.

## Manifest

A pytest entry may omit the module. The target ends with `.py`. `impl:` is a Python module name, not an alias. `imports:` is the boolean the ExUnit entry takes. A book with a session, a choreography, or a keyed family also carries the order checker and one order test per protocol in that file. The header comment and the target rules are unchanged.

```elixir
[
  muro: "0.28.22",
  modules: [
    {"priv/muro/rounding.muro", "test/rounding_test.py",
     [kind: :pytest, impl: "host.rounding"]}
  ]
]
```

In `muro.toml` the same entry is `backend = "pytest"`, `impl = "host.rounding"`, and `target` ending in `.py`. `module` is omitted.

`checker` is optional and only valid on a pytest entry. It is a path ending in `.py`, relative to the project root. `muro gen` writes the order checker there and writes the test file at `target`. The test file imports `cf_trace`, `f_trace`, `g_trace`, and `trace` from that module. `muro gen --check` compares both files. A missing checker file is `<path>: missing target for <book>`. A hand edit of either file is the hand-edited message, or `differs from what <book> emits` when the header no longer parses.

```toml
[[modules]]
book = "build.muro"
target = "gen/test_build.py"
backend = "pytest"
checker = "gen/build_checker.py"
```

```elixir
{"build.muro", "gen/test_build.py", [kind: :pytest, checker: "gen/build_checker.py"]}
```

The checker path is not the test target, and it is not another entry's target. A duplicate is `duplicate target <path> (modules entries <a> and <b>)`. A path equal to the test target is `modules entry <n>: checker equals target <path>`. A value that is not a string, or that does not end in `.py`, is `checker must be a path ending in .py`. `checker:` on another kind is `checker: is only valid for kind: :pytest`.

Each directory and the file stem is a Python identifier and not a keyword. `gen/build_checker.py` is the module `gen.build_checker`. `build_checker.py` at the project root is `build_checker`. `pkg/order/__init__.py` is `pkg.order`. `__init__.py` at the project root is refused. A hyphen, a leading digit, or a keyword such as `class` is refused: `checker <path> is not a Python module (<segment> is not an identifier)` or `(<segment> is a Python keyword)`. A directory does not need `__init__.py`. Python imports the dotted name from the project root.

The test file appends the project root to `sys.path` and imports that module. The root is `Path(__file__).resolve().parents[N]`, where `N` is the number of directories in the test target. `gen/test_build.py` uses `parents[1]`. `test_build.py` at the project root uses `parents[0]`. The test file is assumed to stay that many directories below the project root. The root is appended when it is not already on `sys.path`.

Omitted, `checker` changes nothing. The test file is the one module this page describes, and a book that emits one file still emits one file.

When `checker` is set, a book with no session, choreography, or keyed family is refused, and so is a graph the checker cannot prepare. `muro gen` writes nothing. The message is `checker <path> was not emitted:`, then either `<book> has no session, choreography, or keyed family` or the refusal below (`pytest: case on a run`, and the others). Without `checker`, those books are unchanged.

The header is the same two lines as any other generated file, with `#` comments. The checker file carries the same header. The body is not formatted. The skip decorators sit in the body, so `mix muro.gen --check` reports a stale target when the skipped set changes, and a hand edit of a skip is the hand-edited message. After `written` or `unchanged`, one `skipped <target>: <name> (<file>:<line>): <reason>` line is printed per skip. `--check` does not print those lines.

## Order tests

A book with a session, a choreography, or a keyed family carries the order checker in this same module. The checker is the sessions, the choreography monitors, and the keyed-family dispatchers that `--backend fsm` prints, plus one interpreter. It imports only the standard library. It calls nothing in Muro at run time. The text targets Python 3.9 or newer: when the checker is present, `from __future__ import annotations` is the first statement after the leading comments, and the module uses no `match` statement. A book with no session, no choreography, and no family is the equation module alone, and that import is absent.

The checker is importable from the emitted file when that file is the one pytest module. That module imports pytest, because the equation tests do.

```python
from test_build import g_trace

def test_the_job_follows_the_book(job_run):
    assert g_trace("build", job_run.events, complete=True) == "ok"
```

A host that does not install pytest imports the checker file instead. `checker` writes that file, and `--checker-only` prints the same text. The file starts with `from __future__ import annotations` after its leading comments. It does not import pytest. From the directory of a checker file other than `__init__.py`, the module name is the file stem:

```python
from build_checker import g_trace

good = [
    ("builder", "pages", "render"),
    ("builder", "index", "restore"),
    ("builder", "fresh"),
    ("builder", "index", "merge"),
]
assert g_trace("build", good, complete=True) == "ok"
```

The functions and the returned values are the ones in the inline module. `trace`, `g_trace`, `cf_trace`, and `f_trace` are the four the test file imports. The rest of the checker, `init`, `step`, `g_step`, `f_new`, and the others, is in that same file.

`--checker-only` on a book with no session, choreography, or keyed family exits 1 and prints `pytest: no order checker: <path> has no session, choreography, or keyed family`. A graph the checker cannot prepare exits 1 and prints that refusal. The equation module is not printed. `--checker-only` with another backend is `--checker-only is only valid with --backend pytest`. `--impl` and `--imports` do not change the checker module.

A step out of order does not raise. It is a returned value. The step string is the one `--backend fsm` prints for that same step: the book's file, the line, the name, the ordinal, and the action.

`init(name, *args)` starts a session named `name`. Each argument is a nat. A name that is not a session raises `KeyError`. An argument that is not a nat raises `ValueError` (`session NAME: argument N is not a nat`).

`step(name, state, direction, value)` takes `"send"` or `"recv"`. Success is `("ok", state)`. Any other direction raises `ValueError`.

`expected(name, state)` is the next action: `("send", type)`, `("recv", type)`, `("send_pick", ["b0", "b1"])`, `("recv_pick", ["b0", "b1"])`, `"done"`, `"stop"`, or `"stuck"`.

`done(name, state)` is true when the session has reached its end.

`down(name, state, reason=...)` raises `AttributeError` on a book that marks no party. On a book that marks a party, a call with no reason is shown as `"down"`. A reason is that value.

`trace(name, events, complete=False, args=None)` replays `events`. Success is the string `"ok"`. `complete=True` requires the end. A value that is not a list raises `ValueError`. A session with parameters needs `args`.

A step out of order returns `("error", reason)` from `step`, and `("error", (index, reason))` from `trace`. `index` counts from 0. A bad step is `("unexpected", step, expected, event)`. An unfinished trace with `complete=True` is `("incomplete", step, expected)` inside that pair.

`g_init(name)` starts a choreography monitor. `g_step(name, state, event)` takes one event. `g_expected(name, state)` names the next interaction. `g_done(name, state)` is true at the end. `g_trace(name, events, complete=False)` replays the list. Success is `"ok"`. A bad step is `("error", (index, reason))`. A value that is not a list is `("error", ("trace", events))`.

A message is `(sender, receiver, label)` or `(sender, receiver, label, value)`. The three-element form carries unit. A choice is `(chooser, label)`. Those tuples are the Elixir events with strings in place of atoms: `{:builder, :pages, :render}` is `("builder", "pages", "render")`, and `{:builder, :fresh}` is `("builder", "fresh")`.

`g_expected` is `("message", sender, receiver, label, type)` or `("choose", role, [labels])`. The written order of the choreography is the order of the monitor.

`cf_init(name)` starts the dispatcher of a family of a choreography. The shared preamble is stepped with `cf_shared` before any key. `cf_step(name, state, key, event)` steps one key. `cf_expected_shared`, `cf_expected`, `cf_done`, and `cf_keys` are the queries. `cf_trace(name, events, complete=False)` replays `("shared", event)` and `("key", key, event)`.

A per-key step while the preamble is unfinished is `("error", ("key", key, ("preamble", step, expected, event)))`. A later per-key error is `("error", ("key", key, reason))`. An unfinished trace with `complete=True` names the shared preamble first, then each started key in sorted order: `("incomplete", "shared", step, expected)` or `("incomplete", ("key", key), step, expected)`.

`f_new(name)` is an empty keyed-family dispatcher. `f_arrive(name, state, key, kind, index)` returns `(phase, id, state)` with phase `"open"` or `"held"`, or `("error", reason)`. `f_resolved` and `f_withdraw` return `("ok", released, state)`. `released` is a list of `(id, key, kind)`, sorted by index, then id.

`f_snapshot(name, state)` returns the list of rows, or `("error", ("state", state))`. A row is a dict with `id`, `key`, `kind`, `index`, and `phase`, and `waiting_on` when the row is held. `f_waiting_on` returns `("ok", {"kinds": kinds, "ids": ids})` or an error. `f_skip`, `f_drop_key`, and `f_skip_below` return `("ok", state)` or an error. `f_drop_key` of a live key is `("error", ("live", key))`.

`f_trace(name, events)` has no `complete` flag. Events are `("arrive", key, kind, index)`, `("resolved", id)`, `("rerun", id)`, `("withdraw", id)`, `("skip", key, index)`, `("drop", key)`, `("skip_below", index)`, and `(party, id, action)`. A session action is `("send", value)`, `("recv", value)`, `"down"`, or `("down", reason)`. Success is `"ok"`. A step error during the walk is `("error", (index, reason))`. An instance whose session finished and was never resolved is `("error", ("unresolved", id, key, kind))`, and that error is not wrapped in an index.

A kind is the constructor's name as the string the Elixir atom uses (`init` is `"init"`). The Elixir dispatcher refuses a binary kind. This checker accepts the string spelling of a constructor it knows.

The state and the returns are the ones the fsm dispatcher emits. They are not the state `Muro.Family.Step` keeps. `may redeliver` is accepted and does not change the dispatcher.

`f_revert(name, state, ident)` returns `("error", ("unmarked", "revert"))`. A family marked `may revert` is refused before the checker is emitted, so no emitted checker reverts a row.

`finish(session, session_state, family_state, ident, step=..., outcome="resolve")` lands that end on the one family that uses it. `outcome` is `"resolve"` or `"rerun"`. Two families yield `("error", ("family", names, "finish(family_state, id, session_state, step)"))`. `f_finish` is the same call on the family.

### Wire values

A host value follows the encoding in [Values](#values) where that encoding has a value. Atoms in the Elixir wire are strings here.

| Muro | Elixir fsm | Python |
| --- | --- | --- |
| Nat | a non-negative integer | `int`. `True` and `False` are not nats |
| Bit | `:b0`, `:b1` | `"b0"`, `"b1"` |
| Unit, as a value | `:tt` | `None` |
| Unit, as an expected type | `:unit` | `"unit"` |
| Pair | a 2-tuple | a 2-tuple |
| Record | a map with string keys | a dict with string keys |
| Vector | a list of the declared length | a list of that length |
| Nullary constructor | the source name as an atom | the source name as a str. `ok` is `"ok"` |
| Constructor with fields | a tagged tuple | `(name, *fields)` |
| Choice | `{:pick, :b0}` | `("pick", "b0")` |
| Constructors `true` and `false` | the atoms `:true` and `:false` | `"true"` and `"false"`, not JSON booleans |

A three-element message is a unit payload. The host writes `None` for that unit. The string `"tt"` is not that value. An expected unit type is the string `"unit"`.

### One test per protocol

The tests are one per session that has no parameters, one per choreography, one per family of a choreography, and one per keyed family, in book order. A session with parameters is in the checker and has no test. Call `trace(name, events, args=[...])` for that session.

The function name is `test_order_` plus the protocol name, folded the same way as an equation name, and claimed through the same names as the equation tests, so the two never collide. The pytest id is `"<file> <name>"`.

The host module, the one `--impl` names, exports a function `<name>_events` that takes no arguments and returns the list of events the host recorded. The test checks that list:

- a session calls `trace(name, events, complete=True)`
- a choreography calls `g_trace(name, events, complete=True)`
- a family of a choreography calls `cf_trace(name, events, complete=True)`
- a keyed family calls `f_trace(name, events)`, which has no `complete` flag

The assertion is `result == "ok"`. The message is the refusal value together with the id, so a failure shows the book's file, the line, and the step.

`build.muro` records a choreography named `build`. This trace is `"ok"`:

```python
def build_events():
    return [
        ("builder", "pages", "render"),
        ("builder", "index", "restore"),
        ("builder", "fresh"),
        ("builder", "index", "merge"),
    ]
```

This trace is not. `fresh` is chosen before `restore`:

```python
def build_events():
    return [
        ("builder", "pages", "render"),
        ("builder", "fresh"),
        ("builder", "index", "merge"),
        ("builder", "index", "restore"),
    ]
```

The failure carries `build.muro:1 choreography build: second builder -> index : restore`.

The order tests take a fixture `muro_module`. It imports the same module as `muro_impl`: `MURO_IMPL_<STEM>` when that variable is set, otherwise the baked default. It does not check equation arities. A module that cannot be imported fails the fixture, with the same message as `muro_impl`.

A recorder that is missing, or is not a function, skips that test: `pytest.skip("<module> does not export <name>_events")`. That skip happens when the test runs. It is not a failure, and it is not one of the equation skips printed at emit time. An equation whose function is missing still fails, as it does today. The recorder is new, so a book that gains a session does not fail a host that has not recorded it yet.

`tests` in the render result, and `N` in `N tests, M skipped`, count these order tests with the equation tests. `M` counts equation skips only.

A graph the checker cannot prepare leaves the equation module, with no checker and no order tests, and records `order: {:skipped, message}`. `mix muro.emit` and the `muro emit` command print one line on standard error, `pytest: order checks not emitted: <message>`, and still print the equation module. The emit is not an error. `mix muro.gen` writes that equation module and does not print the line. A book with no protocol records `order: :none` and prints no such line.

After the book checks and the fsm graph is prepared, the checker refuses, and the equation tests are what is emitted:

- `pytest: case on a run`, when a `case` scrutinee is a run.
- `pytest: repr payload`, when the book declares a `repr`. A book whose only content is a `repr`, with no session, records `order: :none`.
- `pytest: may revert in <family>`.
- `pytest: for every key in <family>`, for a once step, including a once step with no hold.
- `pytest: family contract in <family>`, for `idempotent init`, `in order`, or `dense`.

The first match wins, in that order, and families are visited in book order. `may redeliver` is not a refusal.

Next: [Committed modules](gen.md).
