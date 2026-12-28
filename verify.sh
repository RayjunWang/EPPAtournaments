#!/bin/sh
set -eu
cd "$(dirname "$0")"

case "${1-}" in
  ""|--fresh) ;;
  *) echo 'Usage: sh verify.sh [--fresh]' >&2; exit 2 ;;
esac

# Ask Mathlib for the transitive dependencies of the imports used here.
# Run again after an interrupted first build.
if [ ! -d .lake/packages/mathlib ] || [ ! -f .lake/build/lib/lean/EPPATournaments.olean ]; then
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  awk '$1 == "import" && $2 ~ /^Mathlib\.[A-Za-z0-9_.]+$/ {print $2}' \
    EPPATournaments.lean EPPATournaments/*.lean Definitions/*.lean |
    sort -u | xargs lake exe cache get
fi

expected=0df444a360eaa60ab8c11dca51a86af692955474
actual=$(git -C .lake/packages/mathlib rev-parse HEAD)
if [ "$actual" != "$expected" ]; then
  echo "Expected Mathlib $expected, found $actual" >&2
  exit 1
fi

lake env lean --version
echo "Mathlib $actual"
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true verification/Check.lean

if [ "${1-}" = "--fresh" ]; then
  lake env leanchecker --fresh --verbose EPPATournaments
  echo "Fresh kernel replay passed."
fi
