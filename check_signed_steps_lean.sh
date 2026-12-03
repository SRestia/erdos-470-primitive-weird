#!/usr/bin/env bash
# Run with lake env bash from the pinned formal-conjectures checkout.
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
build_dir=$(mktemp -d)
modules=(BadRun CubicBarrier WeirdBridge SignedRunGrowth NativeSignedRun SignedRunCongruence)

cleanup() {
  for module in "${modules[@]}"; do
    rm -f -- "$build_dir/$module.lean" "$build_dir/$module.olean"
  done
  rm -f -- "$build_dir/Signatures.lean"
  rmdir -- "$build_dir"
}
trap cleanup EXIT

printf 'formal-conjectures %s\n' "$(git rev-parse HEAD)"
printf 'mathlib %s\n' "$(git -C .lake/packages/mathlib rev-parse HEAD)"
lean --version
for module in "${modules[@]}"; do
  cp -- "$source_dir/$module.lean" "$build_dir/"
done

cd -- "$build_dir"
export LEAN_PATH="$build_dir:$LEAN_PATH"
for module in "${modules[@]}"; do
  sha256sum "$module.lean"
  lean -o "$module.olean" "$module.lean"
done

cat > Signatures.lean <<'LEAN'
import NativeSignedRun
import SignedRunCongruence
#print axioms GoldWeird.quotient_lt_signed_step
#print axioms GoldWeird.quotient_product_of_bad_run
#print axioms GoldWeird.QuotientBound.weird_quotient_product
#print axioms GoldWeird.small_step_divisibility
LEAN
lean Signatures.lean
printf '%s\n' 'All six signed-step modules checked from source.'
