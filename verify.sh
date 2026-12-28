#!/bin/sh
set -eu
cd "$(dirname "$0")"

case "${1-}" in
  ""|--fresh) ;;
  *) echo 'Usage: sh verify.sh [--fresh]' >&2; exit 2 ;;
esac

if [ ! -d .lake/packages/mathlib ]; then
  lake exe cache get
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
