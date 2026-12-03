#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -f -- "$out/OMAReductions/R_Erdos470_erdos_470_parts_ii_R3.olean" "$out/OfficialPrimitiveCriterion.olean" "$out/WeirdBridge.olean" "$out/AffineDyadicPair.olean"; rmdir -- "$out/OMAReductions" "$out"' EXIT
mkdir "$out/OMAReductions"
# Run via lake env from the pinned formal-conjectures checkout.
printf 'formal-conjectures %s\n' "$(git rev-parse HEAD)"
printf 'mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
lean --version
cd "$src"
export LEAN_PATH="$out:$LEAN_PATH"
sha256sum OMAReductions/*.lean OfficialPrimitiveCriterion.lean ../WeirdBridge.lean AffineDyadicPair.lean
for m in OMAReductions/R_Erdos470_erdos_470_parts_ii_R3 OfficialPrimitiveCriterion WeirdBridge AffineDyadicPair; do
  if [[ "$m" == WeirdBridge ]]; then
    (cd .. && lean -o "$out/$m.olean" WeirdBridge.lean)
  else
    lean -o "$out/$m.olean" "$m.lean"
  fi
done
