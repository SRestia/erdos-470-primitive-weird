# Primitive weird numbers and Erdős problem 470(ii)

A weird number is abundant and cannot be written as a sum of distinct proper divisors. It is primitive when every proper divisor fails to be weird. Erdős problem 470(ii) asks whether infinitely many primitive weird numbers exist. This repository records a finite population theorem and a Lean criterion that would suffice to prove infinitude.

## A family of 138-digit primitive weird numbers

There are at least $594494141215551133200165737836403953863872793430107051465604529$ distinct 138-digit primitive weird numbers with ten distinct prime factors. Each is the product of a specified deficient core and a prime in an explicit interval. The proof uses Pocklington certificates for the core primes, an exact gap between attainable divisor sums, and Dusart's explicit prime-counting estimates. A separate exhaustive search classifies the eligible squarefree factors with up to four primes for this particular core construction. The argument proves a finite lower bound.

[Proof, interval endpoints, attribution and search instructions](884-core-classification-and-138-digit-family.md)

```sh
python -I -S verify_884_six_prime_population.py
```

## A quantitative route to the original conjecture

For each weird $n$, some primitive weird divisor $d$ satisfies $1\le d(\sigma(n)/n-2)$. The proof takes the least weird divisor, uses monotonicity of the abundancy index under divisibility, and uses the integrality of $\sigma(d)-2d$. In particular, unboundedly close approximation to 2 from above by the indices of weird numbers would imply the exact infinitude statement. The existence of such approximations is open.

[Lean source using the official definition](PrimitiveAbundancyGap.lean) · [Erdős problem 470(ii)](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii)

To reproduce the Lean check, use the formal-conjectures checkout pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its Lean 4.33.1 toolchain. From that checkout run

```sh
lake exe cache get
lake build '+FormalConjectures.ErdosProblems.«470»'
lake env lean /absolute/path/to/PrimitiveAbundancyGap.lean
```

The two printed declarations depend on the three standard axioms. The published research notes include the original sources and credit for the earlier core and prime-extension method. This work is open for independent mathematical review.
