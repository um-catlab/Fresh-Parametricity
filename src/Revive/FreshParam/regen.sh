#!/bin/sh
# Regenerate gen/<Name>_syntax.v from <Name>.sig and apply the Rocq 9.3 fixes.
# The static support files (core.v, unscoped.v) are shared: Revive.gen.core, Revive.gen.unscoped.
set -e
cd "$(dirname "$0")"
for n in FP UC; do
  ~/.local/bin/autosubst $n.sig -o gen/${n}_syntax.v -s ucoq -v ge813 -f -no-static
  sed -i 's/^Require Import core unscoped\.$/Require Import Revive.gen.core Revive.gen.unscoped./' gen/${n}_syntax.v
  sed -i -E '/^Arguments/ s/%([a-zA-Z])/%_\1/g' gen/${n}_syntax.v
  echo "regenerated gen/${n}_syntax.v"
done
