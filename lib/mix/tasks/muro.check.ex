defmodule Mix.Tasks.Muro.Check do
  use Mix.Task

  @shortdoc "Type-check one or more .muro files, or the built-in half_ok book"

  @moduledoc """
  Type-check one or more `.muro` files, or the built-in `half_ok` book
  when no path is given.

      mix muro.check
      mix muro.check path.muro
      mix muro.check a.muro b.muro
      mix muro.check --fuel 10000 path.muro
      mix muro.check --fuel 10000 a.muro b.muro
      mix muro.check --json path.muro
      mix muro.check --json --fuel 10000 path.muro
      mix muro.check --max-states 2000000 path.muro
      mix muro.check --family-search full path.muro
      mix muro.check --expect-refused NAME path.muro
      mix muro.check --expect-refused NAME --against main.muro path.muro
      mix muro.check --certificate book.muro target.core target.core.cert.muro

  One path, and no path, print the same lines as before, with no header.
  Several paths are checked at the same time, no more books at once than
  the machine has schedulers, and the results are printed in the order
  given. Each result is the report that path would print alone, under a
  header line `# ` and the path as given. Every result is printed on
  standard output, including every refusal. The exit code is 1 when any
  book is refused.

  `--fuel` bounds how far the checker reduces (default
  `Muro.Check.default_fuel/0`). The same bound applies to every file.
  Running out is reported as an error, not as a type error; raise the
  fuel and check again. Every definition is checked, and every error is
  reported, in book order.

  `--json` writes one JSON document on standard output and leaves
  standard error empty. The schema is `muro.check/v1`. Exit codes are
  unchanged. A definition may include `doc`, `equation`, and `refutes`;
  each file has a `docs` list. `--fuel` applies. `--json` does not combine with
  `--expect-refused` or `--against`. See `manual/check-json.md`.

  `--max-states N` is the most reachable states one keyed family's
  search keeps in memory (default `Muro.Family.Graph.default_max_states/0`, which
  is 1,000,000). Past N each temporal declaration over that family
  whose search hits the bound fails with `more than N reachable states`.
  A formula whose own search hits the bound does not fail the family
  declaration. That is not acceptance. Every held `for every key`
  obligation is discharged by `Muro.Family.Unified.once-every-obligation`
  without a search, under either `--family-search`, so `--max-states`
  bounds only the formulas that still search.

  `--family-search full|cone` says how a keyed family's `always`
  formulas are decided. `cone`, the default, decides each `always`
  formula that no hold-rule lemma discharges on a smaller model that
  keeps only the kinds and once steps it reads, and prints `holds in N
  reachable states of its smaller model`. A formula that does not hold
  there, or that cone does not reduce, is decided on the full search.
  Once a formula falls back to the full search and that search fits
  under `--max-states`, the family's later formulas are decided on it
  too, without a smaller model. `full` decides every non-lemma formula
  on one search of the fixed script. Every held `for every key`
  obligation is discharged by `Muro.Family.Unified.once-every-obligation`
  without a search.
  `eventually` and `leads_to` always use the full search. See
  `manual/temporal.md`.

  `--expect-refused NAME` checks one book that must be refused. Repeat
  the flag for each requirement. The book must parse, every other
  declaration must check, and each named requirement must fail. Success
  prints the version and `refused as expected: <path> (<names>)`. It
  does not print `All terms check`. `--against PATH` parses that book
  and requires each named requirement to be the same formula in both.
  Comments, whitespace, and line numbers are ignored. Any other outcome
  is an error.

  The self-contained executable runs this same check and skips Mix
  startup. See `manual/binary.md`.

  `import "std:file.muro"` loads a book of the ordinary library compiled
  into this copy of muro. The same bytes are used from a Hex install,
  from the self-contained executable, and from a checkout. A missing
  name lists the books. A path that leaves the library is refused.
  `import "pkg:name/file.muro"` loads a package file. A relative path
  is relative to the importing file. A file reached twice joins once.

  The first line is the version that checked the book (`Muro v` and the
  version from the application spec). Each keyed family then prints
  `family <name>: <meeting> per key of <kind>`, and each temporal
  declaration that holds prints `temporal <name>: holds in <n> reachable
  states`. A family marked `may redeliver` prints that mark on the same
  line. A family marked `may revert` prints that mark after it. The
  printed order is fixed. A formula that says `relies` and a closed-list entry
  (`idempotent init`, `in order`, or `dense`), and holds, prints
  `<name>: depends on contract <entry>` on the next line.
  `may redeliver` and `may revert` are not that line. Those lines are in book order. Each choreography then prints
  one `choreography <name>: <role> with <role> = <session>` line per
  ordered pair of roles. Each definition the entry file reaches that
  depends on an axiom and is not a `run` then prints
  `<name>: depends on <File.axiom>`. The entry file reaches every
  definition it declares, and every definition mentioned from one it
  reaches. An imported definition that chain does not mention is not
  printed. Several axioms on one line are separated by `, `, in the
  order the axioms are declared. On success the next line is
  `All terms check. Design rule: evidence never becomes a run.`
  `--expect-refused` prints its own line instead. A book with no
  family, no temporal declaration, no choreography, and no reached
  definition that depends on an axiom prints that line immediately
  after the version. When the book imports packages, one
  `conforms to <name> <version> (sha256 <hash>)` line follows for each
  package it loaded. A book that imports no package, and the built-in
  check with no path, print only those two lines. A refusal of one file
  prints the errors after the version line, on standard error. A `run`
  that depends on an axiom is
  one of those errors, including a `run` in an imported book, and it
  is not emitted. A `spec` or `evidence` definition that is reached
  and depends on an axiom is a line, not an error.
  """

  def run(args) do
    Mix.Tasks.Muro.ensure_started()
    Muro.CLI.Output.mix(Muro.CLI.Check.run(args))
  end
end
