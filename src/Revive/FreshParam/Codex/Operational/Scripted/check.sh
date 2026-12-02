#!/usr/bin/env bash
# Recheck the actual PL rules and their interpreter with first-class control and a finite branch script
# in observations. The alternative interpretation has a private build tree.
set -euo pipefail
script_dir=$(cd -- "$(dirname -- "$0")" && pwd)
control_dir=$(cd -- "$script_dir/../Control" && pwd)
fresh_dir=$(cd -- "$script_dir/../../.." && pwd)
if ! command -v rocq >/dev/null && [[ -x "$HOME/.opam/rocq-9.1/bin/rocq" ]]; then
  export PATH="$HOME/.opam/rocq-9.1/bin:$PATH"
fi
control_build=$(mktemp -d "${TMPDIR:-/tmp}/fresh-param-scripted.XXXXXXXX")
trap 'rm -rf -- "$control_build"' EXIT
build_fp="$control_build/Revive/FreshParam"
mkdir -p "$control_build/Revive/gen" "$build_fp/gen" "$build_fp/Codex/Operational"
cp "$fresh_dir"/../gen/{core,unscoped}.v "$control_build/Revive/gen/"
cp "$fresh_dir"/{Syntax,Typing,OpSem,Safety,Derived,CtxEquiv,OblTests,Translate,PLLogic,PLRules,PLExamples,Realizers,Erase,Unwind,TT,Model,SemSubst,Fundamental,LogicModel,Soundness}.v "$build_fp/"
cp "$fresh_dir/UC.sig" "$build_fp/"
cp "$fresh_dir/gen/FP_syntax.v" "$build_fp/gen/"
cp "$fresh_dir"/Codex/Operational/{ChurchDictionary,TwoInputs}.v "$build_fp/Codex/Operational/"
cp "$control_dir/ControlOps.v.in" "$build_fp/ControlOps.v"
# The first-class control proof is identical. Retain the shared definitions
# and empty-stack lemma; the old script-free ground test has a different type.
sed -n '1,/^Definition carrier/ { /^Definition carrier/!p; }' \
  "$control_dir/Countermodel.v.in" > "$build_fp/ControlTyped.v"
sed -n '/^Lemma empty_stack/,/^Qed\./p' "$control_dir/Countermodel.v.in" >> "$build_fp/ControlTyped.v"
cp "$script_dir/Scripted.v.in" "$build_fp/Scripted.v"
cp "$script_dir/Dialogue.v.in" "$build_fp/Dialogue.v"
extra_targets=()
for extra_module in "$@"; do
  module_file=$(basename -- "$extra_module" .in)
  cp -- "$extra_module" "$build_fp/$module_file"
  extra_targets+=("Revive/FreshParam/${module_file%.v}.vo")
done
(
  cd "$build_fp"
  patch --silent -p1 < "$control_dir/control.patch"
  patch --silent -p1 < "$script_dir/scripted.patch"
  "${AUTOSUBST:-$HOME/.local/bin/autosubst}" UC.sig -o gen/UC_syntax.v -s ucoq -v ge813 -f -no-static
  sed -i 's/^Require Import core unscoped\.$/Require Import Revive.gen.core Revive.gen.unscoped./' gen/UC_syntax.v
  sed -i -E '/^Arguments/ s/%([a-zA-Z])/%_\1/g' gen/UC_syntax.v
)
cd "$control_build"
mapfile -t sources < <(find Revive -name '*.v' | LC_ALL=C sort)
rocq -v
rocq makefile -Q Revive Revive -arg -w -arg -notation-overridden "${sources[@]}" -o Makefile
make -s -j"${JOBS:-2}" Revive/FreshParam/Dialogue.vo "${extra_targets[@]}"
