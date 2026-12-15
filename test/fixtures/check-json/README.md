# check --json fixtures

Small books for an editor or a verifier adapter. Run them from the repository root. `path` in the document is the path you pass. The schema is `muro.check/v1`, on the page `manual/check-json.md`. `version` is the muro that ran.

`muro check` without `--json` prints the same text as before the flag. `--json` writes one JSON value and a trailing newline on standard output, and leaves standard error empty. Exit codes are unchanged. `--json` does not combine with `--expect-refused` or `--against`. `--fuel` applies.

Columns are bytes, 1-based, the same column the plain command prints. A declaration range ends at the first byte the parser did not consume. A message range is the checker's point, and its end is null, except a `?` byte.

## proved.muro

```
def ok : run Nat := 0
```

Exit 0. The file status is `proved`. `ok` is kind `run`, status `proved`, from line 1 column 1 through line 1 column 22. Messages are empty.

## failed.muro

```
def bad : run Nat := tt
```

Exit 1. The file status is `failed`. `bad` is `failed`, from line 1 column 1 through line 1 column 24. The message text is `bad body: cannot convert Unit ≁ Nat`. The message starts at line 1 column 1 and has no end.

## hole.muro

```
def goal : evidence {0 ≡ 0 : Nat} := ?
```

Exit 1. The file status is `unknown`. `goal` is `unknown`, reason `unsolved hole`, from line 1 column 1 through line 1 column 41. The message range is the `?` byte, line 1 column 40 through column 41. The plain command prefixes the same failure at `1:1`.

## fuel.muro

`id` recurses on `Nat`, and `three` is `id 3`.

The default fuel accepts the book. Exit 0. Both definitions are `proved`.

`muro check --json --fuel 1` exits 1. The file status is `unknown`. `id` and `three` are `unknown`, and each reason contains `out of fuel`. `id` runs from line 1 column 1 through line 5 column 28. `three` is line 7 column 1 through column 28. Prelude failures are diagnostics with path `prelude` and ranges in the prelude source. `pred` is line 5 column 1 through line 9 column 19 of that source. The plain command prints those same failures with this file's path and the prelude's line numbers.

## mismatch.muro

`open` and `closed` are sessions. `left` follows `open` and `right` follows `closed`. `wire` meets them. `untold` is a choreography whose `commit` and `abort` branches disagree.

Exit 1. The file status is `failed`.

`open`, `closed`, `left`, and `right` are `proved`. `closed` starts at line 3 column 1 and ends at line 5 column 1: the parser consumed the blank line while looking for arguments.

`wire` is kind `meet`, status `failed`. The message contains `diverged` and starts at line 9 column 1, with no end. `parties` are `left` then `right`, sides `left` and `right`. Each range is that `conform` declaration: `left` is line 5 column 1 through column 34, and `right` is line 7 column 1 through column 39.

`untold` is kind `choreography`, status `failed`. The message contains both `branches` clauses and starts at line 11 column 1, with no end. `parties` are `alice` and `bob`, and `side` is null. The ranges are the role names on line 12: `alice` is columns 22 through 27, and `bob` is columns 29 through 32.

## parse.muro

```
def bad : run Nat :=
```

Exit 1. The file status is `failed`. `definitions` is empty. One diagnostic, path null, text `unexpected end of file, expected term`, start line 1 column 21, end null.

## slow.muro

`nest` builds a tree by copying, `size` walks both children, and `slow` asks the checker to accept `size (nest 12 z)` beside `plus` of that same term and `0`.

At the default fuel the file status is `unknown` and the command exits 1. `T`, `nest`, and `size` are `proved`. `slow` is `unknown`, and the reason contains `out of fuel`. The fuel bound stops the walk, and the command then exits. This is the book an adapter starts when it tests stopping a check: stop the process before that exit.

`muro check --json --fuel 1` also exits 1. Every declaration is `unknown` with an `out of fuel` reason, and prelude diagnostics use path `prelude`.

## doc_term.muro

`unit` is a run and `floor` is a spec. `doc unit "a local definition"` documents `unit`.

Exit 0. The file status is `proved`. `docs` is empty. `unit` carries `doc` `a local definition`. `floor` has no `doc`. The plain command does not print the sentence.

## doc_catalogue.muro

The file imports `doc_term.muro` and documents `floor`, which that file defines.

Exit 0. `definitions` is empty: the imported names are not declarations of this file. `docs` has one entry, `name` `floor`, `book` `test/fixtures/check-json/doc_term.muro`, `text` `the imported floor`.

## doc_unknown.muro

```
doc missing "no such definition"
```

Exit 1. The file status is `failed`. `definitions` is empty. `docs` is empty. One diagnostic, path null, text `doc missing: not a definition in scope`, at line 1 column 1.

## doc_twice.muro

`unit` is documented twice.

Exit 1. `unit` is `failed` and its `doc` is the first sentence, `first`. Two messages, both `doc unit: this name already has a doc`, at line 2 column 1 and line 3 column 1. `docs` is empty.

## doc_again.muro

The file imports `doc_term.muro`, which already documents `unit`, and documents `unit` again.

Exit 1. `definitions` is empty. `docs` has one entry, `name` `unit`, `book` `test/fixtures/check-json/doc_term.muro`, `text` `another sentence`. Two diagnostics, both `doc unit: this name already has a doc`. The first has path null and is line 3 column 1 of this file. The second has path `test/fixtures/check-json/doc_term.muro` and is line 5 column 1 of that file.

## doc_break.muro

The doc string contains a newline.

Exit 1. The file status is `failed`. `definitions` is empty. One diagnostic, path null, text `a doc is one line`, at line 2 column 16.

## doc_eq.muro

`verdict` and `cap` are runs. `g-small` proves `verdict 3 ≡ refused` by `refl` and is documented. `g-lim` proves `cap 3 ≡ limited 3`. `g-plus` proves `plus 1 1 ≡ 2`. `g-pred` proves `pred (suc 0) ≡ 0`. `g-bool` imports `std:bool.muro` and proves `not false ≡ true`. `not-literal` proves `plus 1 1 ≡ plus 0 2`. `clash` is `Π (p : Empty) → Empty`.

Exit 0. The file status is `proved`. `docs` is empty.

`g-small` has `doc` `An order of 3 is refused` and `equation` `{"fn": "verdict", "args": [3], "is": {"con": "refused", "args": []}}`.

`g-lim` has `equation` `{"fn": "cap", "args": [3], "is": {"con": "limited", "args": [3]}}`.

`g-plus` has `equation` `{"fn": "plus", "args": [1, 1], "is": 2}`.

`g-pred` has `equation` `{"fn": "pred", "args": [{"con": "suc", "args": [0]}], "is": 0}`.

`g-bool` has `equation` `{"fn": "not", "args": [false], "is": true}`.

`not-literal` is `proved` and has no `equation`. `clash` is `proved` and has `refutes` `true`. `Verdict`, `verdict`, and `cap` have none of `doc`, `equation`, or `refutes`.

## doc_axiom.muro

`gap` is an axiom of `Π (n : Nat) → Empty`. `via-axiom` is that same type, defined as `gap`. `unit` is a run.

Exit 0. The file status is `unknown`. The plain command prints `via-axiom: depends on doc_axiom.gap`. `gap` is `unknown` with reason `axiom`. `via-axiom` is `unknown` and its reason is that line. Neither has `refutes`. `unit` is `proved`.

## A missing path

`muro check --json no-such.muro` exits 1. `definitions` is empty. One diagnostic, path null, range null, text `missing file` and the path as given.
