#!/usr/bin/env bash
# Check a source-only snapshot without updating any existing Rocq object.
set -eu -o pipefail
codex_dir=$(cd -- "$(dirname -- "$0")" && pwd)
revive_dir=$(cd -- "$codex_dir/../.." && pwd)
if ! command -v rocq >/dev/null && [[ -x "$HOME/.opam/rocq-9.1/bin/rocq" ]]; then
    export PATH="$HOME/.opam/rocq-9.1/bin:$PATH"
fi
check_dir=$(mktemp -d "${TMPDIR:-/tmp}/fresh-param-check.XXXXXXXX")
trap 'rm -rf -- "$check_dir"' EXIT
mkdir -p "$check_dir/Revive/gen"
cp "$revive_dir"/gen/{core,unscoped}.v "$check_dir/Revive/gen/"
(cd "$revive_dir" && find FreshParam -name '*.v' -print0 |
    tar --null -T - -cf -) | (cd "$check_dir/Revive" && tar -xf -)
cd "$check_dir"
mapfile -t sources < <(find Revive -name '*.v' | LC_ALL=C sort)
rocq -v
rocq makefile -Q Revive Revive -arg -w -arg -notation-overridden "${sources[@]}" -o Makefile
if (( $# )); then
    targets=()
    for file in "$@"; do targets+=("Revive/FreshParam/Codex/${file%.v}.vo"); done
    make -s -j"${JOBS:-2}" "${targets[@]}"
else
    make -s -j"${JOBS:-2}"
fi
