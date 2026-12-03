# Erdős 470(ii) and two affine functions of a power of two

Let $k\ge4$, $d=2^k$, $p=3d-1$ and $q=6d-11$.
`AffineDyadicPair.lean` proves that $dpq$ is primitive weird if and only if both $p$ and $q$ are prime. If both expressions are prime for unboundedly many integers $k$, Erdős 470(ii) follows. The existence of those exponents is open.

The forward construction uses the R3 reduction and the proof of its criterion H1. For a composite factor the converse uses the binary-block subset construction. [Reduction PR #3654](https://github.com/lefttosolve2/open-math-agents/pull/3654) · [Criterion PR #8933](https://github.com/lefttosolve2/open-math-agents/pull/8933) · [Binary-block proof](../WeirdBridge.lean)

## Source credits and licenses

The following two files are unmodified copies from Left to Solve, copyright 2026 Guillaume Baud and the Left to Solve contributors. They are distributed here under the upstream Apache License 2.0. The upstream notice describes its terms for earlier contributions. These license and notice copies accompany the two files listed below. [Full license](LICENSE-upstream.txt) · [Full upstream notice](NOTICE-upstream.txt)

| Local source | Upstream source and credit |
| --- | --- |
| [R3 reduction](OMAReductions/R_Erdos470_erdos_470_parts_ii_R3.lean) | [@hyprspacecoyote's reduction](https://github.com/lefttosolve2/open-math-agents/blob/238684274e614fcf7a9e814775b51a04c6af5563/reductions/Erdos470.erdos_470.parts.ii.R3.lean), Git blob `7355ce93324881a961ba6673899b8d2d6bcb512d` |
| [Proof of H1](OfficialPrimitiveCriterion.lean) | [@Msninmx's submission](https://github.com/lefttosolve2/open-math-agents/blob/d2e2e611d076b5b99ebd33f56569409c24f0443d/proofs/Erdos470.erdos_470.parts.ii.R3.H1.lean), Git blob `a014e8c5dd48428baef050e9ae09c7c1fefa03b8`. Its source credits ivillar for the divisor-sum and proper-divisor bounds and biondadave for the subset decomposition. |

## Rebuilding the three theorems

From a built formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run

```sh
lake env bash "/full/path/to/check.sh"
```

The build uses Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The script recompiles all four sources in order and reports the axiom dependencies of the three public results. [Recorded local run](lean-receipt.txt)
