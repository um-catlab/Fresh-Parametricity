#!/usr/bin/env bash
# Recheck the actual PL rules and their interpreter with writer event-counting
# observations. The alternative interpretation has a private build tree.
set -euo pipefail
writer_dir=$(cd -- "$(dirname -- "$0")" && pwd)
fresh_dir=$(cd -- "$writer_dir/../../.." && pwd)
if ! command -v rocq >/dev/null && [[ -x "$HOME/.opam/rocq-9.1/bin/rocq" ]]; then
  export PATH="$HOME/.opam/rocq-9.1/bin:$PATH"
fi
writer_build=$(mktemp -d "${TMPDIR:-/tmp}/fresh-param-writer.XXXXXXXX")
trap 'rm -rf -- "$writer_build"' EXIT
build_fp="$writer_build/Revive/FreshParam"
mkdir -p "$writer_build/Revive/gen" "$build_fp/gen" "$build_fp/Codex/Operational"
cp "$fresh_dir"/../gen/{core,unscoped}.v "$writer_build/Revive/gen/"
cp "$fresh_dir"/{Syntax,Typing,OpSem,Safety,Derived,CtxEquiv,OblTests,Translate,PLLogic,PLRules,PLExamples,Realizers,Erase,Unwind,TT,Model,SemSubst,Fundamental,LogicModel,Soundness}.v "$build_fp/"
cp "$fresh_dir/UC.sig" "$build_fp/"
cp "$fresh_dir/gen/FP_syntax.v" "$build_fp/gen/"
cp "$fresh_dir"/Codex/Operational/{Separate,ChurchDictionary,Canonical,Replay}.v "$build_fp/Codex/Operational/"
cp "$writer_dir/Events.v.in" "$build_fp/Events.v"
cp "$writer_dir/Countermodel.v.in" "$build_fp/Countermodel.v"
(
  cd "$build_fp"
  patch --silent -p1 < "$writer_dir/writer.patch"
  "${AUTOSUBST:-$HOME/.local/bin/autosubst}" UC.sig -o gen/UC_syntax.v -s ucoq -v ge813 -f -no-static
  sed -i 's/^Require Import core unscoped\.$/Require Import Revive.gen.core Revive.gen.unscoped./' gen/UC_syntax.v
  sed -i -E '/^Arguments/ s/%([a-zA-Z])/%_\1/g' gen/UC_syntax.v
)
cd "$writer_build"
mapfile -t sources < <(find Revive -name '*.v' | LC_ALL=C sort)
rocq -v
rocq makefile -Q Revive Revive -arg -w -arg -notation-overridden "${sources[@]}" -o Makefile
make -s -j"${JOBS:-2}" Revive/FreshParam/Countermodel.vo
