#!/usr/bin/env bash
# Reconstruct the archived binary logic in isolation. Its extra PRCase syntax
# is incompatible with the current project's compiled objects.
set -euo pipefail
audit_dir=$(cd -- "$(dirname -- "$0")" && pwd)
revive_dir=$(cd -- "$audit_dir/../../.." && pwd)
storage=${FROZENSTORAGE:-"$HOME/dev/umich/research/FROZENSTORAGE"}
if ! command -v rocq >/dev/null && [[ -x "$HOME/.opam/rocq-9.1/bin/rocq" ]]; then
  export PATH="$HOME/.opam/rocq-9.1/bin:$PATH"
fi
audit_build=$(mktemp -d "${TMPDIR:-/tmp}/fresh-param-archive.XXXXXXXX")
trap 'rm -rf -- "$audit_build"' EXIT
build_fp="$audit_build/Revive/FreshParam"
mkdir -p "$build_fp/gen" "$audit_build/Revive/gen"
cp "$revive_dir"/gen/{core,unscoped}.v "$audit_build/Revive/gen/"
cp "$revive_dir"/FreshParam/{Syntax,Typing,OpSem,Safety,Derived,CtxEquiv,OblTests}.v "$build_fp/"
cp "$storage"/fresh-param-binary/{PLLogic,PLRules,FPLLogic,FPLRules}.v "$build_fp/"
cp "$storage/fresh-param-steps1-7/FP.sig" "$build_fp/"
(
  cd "$build_fp"
  "${AUTOSUBST:-$HOME/.local/bin/autosubst}" FP.sig -o gen/FP_syntax.v -s ucoq -v ge813 -f -no-static
  sed -i 's/^Require Import core unscoped\.$/Require Import Revive.gen.core Revive.gen.unscoped./' gen/FP_syntax.v
  sed -i -E '/^Arguments/ s/%([a-zA-Z])/%_\1/g' gen/FP_syntax.v
)
mode=${1:-}
targets=()
case "$mode" in
  ''|--hmain)
    cp "$audit_dir/Constant.v.in" "$build_fp/Constant.v"
    cp "$audit_dir/NewRel.v.in" "$build_fp/NewRel.v"
    targets+=(Revive/FreshParam/Constant.vo Revive/FreshParam/NewRel.vo)
    ;;
  --restricted|--strict|--stacks)
    (cd "$build_fp" && patch --silent -p1 < "$audit_dir/restricted.patch")
    if [[ $mode == --restricted ]]; then
      cp "$audit_dir/Constant.v.in" "$build_fp/Constant.v"
      targets+=(Revive/FreshParam/Constant.vo)
    fi
    if [[ $mode != --stacks ]]; then
      cp "$audit_dir/Good.v.in" "$build_fp/Good.v"
      targets+=(Revive/FreshParam/Good.vo)
    fi
    ;;
  *) echo "Use --hmain, --restricted, --strict, or --stacks" >&2; exit 2 ;;
esac
if [[ -n $mode ]]; then
  cp "$revive_dir/FreshParam/Translate.v" "$build_fp/"
  cp "$storage"/fresh-param-steps1-7/Obl*.v "$build_fp/"
  cp "$storage"/fresh-param-binary/{H*,TrSubst}.v "$build_fp/"
  targets+=(Revive/FreshParam/HMain.vo)
fi
if [[ $mode != --stacks ]]; then
  cp "$audit_dir/AuditCommon.v.in" "$build_fp/AuditCommon.v"
fi
if [[ $mode == --strict || $mode == --stacks ]]; then
  cp "$audit_dir/Probe.v.in" "$build_fp/Probe.v"
  (cd "$build_fp" && patch --silent -p1 < "$audit_dir/strict.patch")
  if [[ $mode == --stacks ]]; then
    sed -i 's/Definition linear_probes := false\./Definition linear_probes := true./' "$build_fp/FPLLogic.v"
  else
    sed -i 's/(F_AdmEq \[\] \[\] \[\] TObs))./(F_AdmEq [] [] [] TObs) eq_refl eq_refl)./' "$build_fp/AuditCommon.v"
  fi
fi
cd "$audit_build"
mapfile -t sources < <(find Revive -name '*.v' | LC_ALL=C sort)
rocq -v
rocq makefile -Q Revive Revive -arg -w -arg -notation-overridden "${sources[@]}" -o Makefile
make -s -j"${JOBS:-2}" "${targets[@]}"
