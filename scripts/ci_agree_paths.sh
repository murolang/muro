#!/usr/bin/env bash
# Decide whether a pull request must run Agda agreement.
#
# One changed path per line on stdin. Prints `true` or `false`.
# Usage: ci_agree_paths.sh [base-ref [head-ref]]
# head-ref defaults to HEAD. Empty input prints `true`.
#
# `false` only when every path is allowlisted:
#   * an emitter under lib/muro/emit/, except lib/muro/emit/nat_prim.ex
#     and anything under lib/muro/emit/nat_prim/ (the checker calls
#     Muro.Emit.NatPrim, and that table is part of the compared verdict)
#   * a test that is not a .muro book
#   * documentation (Markdown anywhere, llms.txt, LICENSE files, manual/manifest.yml)
#   * a workflow other than .github/workflows/ci.yml
#   * mix.exs, ui/mix.exs, or ui/test/package_test.exs, and only when
#     `git diff -U0 --no-renames <base> <head> -- <file>` is a modification
#     whose every changed line is the version pin:
#       mix.exs: a `version: "..."` or `@version "..."` line
#       ui/mix.exs and ui/test/package_test.exs: a `{:muro, "~> ..."}` requirement
#     The two sides of a hunk may differ only inside that pin. An added,
#     deleted, or renamed file is not that diff.
#
# A missing base or head ref, a failed git diff, any other hunk, or no
# base ref at all (so the version files cannot be inspected) prints `true`.
set -euo pipefail

base="${1:-}"
head="${2:-HEAD}"

# bash 3.2 applies `=~` to a global pattern. A local copy is matched as text.
agree_mix_re='^[[:space:]]*(version:[[:space:]]*"[^"]*"|@version[[:space:]]+"[^"]*")[[:space:]]*,?[[:space:]]*$'
agree_req_re='^[[:space:]]*\{:muro,[[:space:]]*"~>[[:space:]]*[^"]*"[[:space:]]*(,[^}]*)?\}[[:space:]]*=?[[:space:]]*$'

docs='(^|/)[^/]*\.md$|^llms\.txt$|^(ui/)?LICENSE[^/]*$|^manual/manifest\.yml$'

agree_mix_pin() {
  [[ "$1" =~ $agree_mix_re ]]
}

agree_req_pin() {
  [[ "$1" =~ $agree_req_re ]]
}

# Replace the first quoted string so two pins compare equal outside it.
agree_blank_quote() {
  local s="$1" pre rest post
  pre=${s%%\"*}
  rest=${s#*\"}
  if [ "$rest" = "$s" ]; then
    printf '%s\n' "$s"
    return 0
  fi
  post=${rest#*\"}
  printf '%s\n' "${pre}\"V\"${post}"
}

agree_same_pin() {
  local kind="$1" old="$2" new="$3"
  case "$kind" in
    mix)
      agree_mix_pin "$old" && agree_mix_pin "$new" || return 1
      [ "$(agree_blank_quote "$old")" = "$(agree_blank_quote "$new")" ]
      ;;
    req)
      agree_req_pin "$old" && agree_req_pin "$new" || return 1
      [ "$(agree_blank_quote "$old")" = "$(agree_blank_quote "$new")" ]
      ;;
    *)
      return 1
      ;;
  esac
}

agree_flush_hunk() {
  local n p i old new
  if [ "$agree_in_hunk" != true ]; then
    return 0
  fi
  agree_in_hunk=false
  n=${#agree_minus[@]}
  p=${#agree_plus[@]}
  if [ "$n" -eq 0 ] || [ "$n" -ne "$p" ]; then
    agree_bad=true
    return 0
  fi
  i=0
  while [ "$i" -lt "$n" ]; do
    old=${agree_minus[$i]}
    new=${agree_plus[$i]}
    if ! agree_same_pin "$agree_kind" "$old" "$new"; then
      agree_bad=true
    fi
    i=$((i + 1))
  done
  agree_saw=true
}

agree_version_diff_ok() {
  local text="$1" line
  agree_bad=false
  agree_saw=false
  agree_in_hunk=false
  agree_minus=()
  agree_plus=()

  while IFS= read -r line || [ -n "${line:-}" ]; do
    line=${line%$'\r'}
    if [ "$agree_in_hunk" = true ]; then
      case "$line" in
        @@*)
          agree_flush_hunk
          agree_in_hunk=true
          agree_minus=()
          agree_plus=()
          ;;
        "diff --git "*)
          agree_flush_hunk
          ;;
        +*)
          agree_plus+=("${line:1}")
          ;;
        -*)
          agree_minus+=("${line:1}")
          ;;
        \\*)
          agree_bad=true
          ;;
        *)
          agree_bad=true
          ;;
      esac
    else
      case "$line" in
        @@*)
          agree_in_hunk=true
          agree_minus=()
          agree_plus=()
          ;;
      esac
    fi
  done <<< "$text"

  agree_flush_hunk

  if [ "$agree_bad" = true ] || [ "$agree_saw" != true ]; then
    return 1
  fi
  return 0
}

# 0 when FILE's diff from base to head is a version pin and nothing else.
version_file_ok() {
  local file="$1" kind diff_text
  case "$file" in
    mix.exs) kind=mix ;;
    ui/mix.exs|ui/test/package_test.exs) kind=req ;;
    *) return 1 ;;
  esac
  if [ -z "$base" ]; then
    return 1
  fi
  # --diff-filter=M drops an add, delete, or rename (--no-renames keeps
  # both paths, and neither is a modification). An empty diff is not a pin.
  diff_text=$(git -c color.ui=false diff --no-ext-diff -U0 --no-renames --diff-filter=M "$base" "$head" -- "$file") || return 1
  if [ -z "$diff_text" ]; then
    return 1
  fi
  case "$diff_text" in
    *"old mode "*|*"new mode "*|*"new file mode "*|*"deleted file mode "*|*"rename from "*|*"rename to "*|*"Binary files "*)
      return 1
      ;;
  esac
  agree_kind=$kind
  agree_version_diff_ok "$diff_text"
}

paths=()
while IFS= read -r f || [ -n "${f:-}" ]; do
  f=${f%$'\r'}
  if [ -z "$f" ]; then
    continue
  fi
  paths+=("$f")
done

if [ "${#paths[@]}" -eq 0 ]; then
  printf 'true\n'
  exit 0
fi

if [ -n "$base" ]; then
  if ! git rev-parse --verify --quiet "${base}^{commit}" >/dev/null 2>&1; then
    printf 'true\n'
    exit 0
  fi
  if ! git rev-parse --verify --quiet "${head}^{commit}" >/dev/null 2>&1; then
    printf 'true\n'
    exit 0
  fi
fi

run=false
for f in "${paths[@]}"; do
  case "$f" in
    lib/muro/emit/nat_prim.ex|lib/muro/emit/nat_prim/*)
      run=true
      ;;
    lib/muro/emit/*)
      ;;
    mix.exs|ui/mix.exs|ui/test/package_test.exs)
      if ! version_file_ok "$f"; then
        run=true
      fi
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

if [ "$run" = true ]; then
  printf 'true\n'
else
  printf 'false\n'
fi
