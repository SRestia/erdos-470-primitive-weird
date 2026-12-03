#!/usr/bin/env bash
# Run as "lake env bash /path/to/check_884_lean.sh" in formal-conjectures.
set -euo pipefail
source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
trap 'rm -f -- "$build_dir"/PrimitiveWeirdGap.{lean,olean} "$build_dir"/PrimitiveWeird138.{lean,olean}; rmdir -- "$build_dir"' EXIT
printf 'formal-conjectures %s\n' "$(git rev-parse HEAD)"
printf 'mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
lean --version
cp -- "$source_dir"/PrimitiveWeird{Gap,138}.lean "$build_dir/"
cd -- "$build_dir"
sha256sum PrimitiveWeirdGap.lean PrimitiveWeird138.lean
export LEAN_PATH="$build_dir:$LEAN_PATH"
lean -o PrimitiveWeirdGap.olean PrimitiveWeirdGap.lean
lean -o PrimitiveWeird138.olean PrimitiveWeird138.lean
printf '%s\n' 'Both files checked successfully.'
