#!/usr/bin/env bash
# Decide whether a pull request must run Agda agreement.
#
# One changed path per line on stdin. Prints `true` or `false`.
# Empty input prints `true` (a diff with no names still runs agreement).
#
# `false` only when every path is on this allowlist:
#   * an emitter under lib/muro/emit/
#   * a test that is not a .muro book
#   * documentation (Markdown anywhere, llms.txt, LICENSE files, manual/manifest.yml)
#   * a workflow other than .github/workflows/ci.yml
# Anything else prints `true`, including mix.exs. A path cannot tell a
# version bump from a dependency change.
set -euo pipefail

docs='(^|/)[^/]*\.md$|^llms\.txt$|^(ui/)?LICENSE[^/]*$|^manual/manifest\.yml$'
saw=false
run=false

while IFS= read -r f || [ -n "${f:-}" ]; do
  if [ -z "$f" ]; then
    continue
  fi
  saw=true
  case "$f" in
    lib/muro/emit/*)
      ;;
    .github/workflows/ci.yml)
      run=true
      ;;
    .github/workflows/*)
      ;;
    test/*)
      case "$f" in
        *.muro) run=true ;;
      esac
      ;;
    *)
      if ! printf '%s\n' "$f" | grep -E -q "$docs"; then
        run=true
      fi
      ;;
  esac
done

if [ "$saw" = false ] || [ "$run" = true ]; then
  printf 'true\n'
else
  printf 'false\n'
fi
