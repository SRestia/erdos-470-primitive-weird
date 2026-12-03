# Primitive weird numbers and Erdős problem 470(ii)

A weird number is abundant and cannot be written as a sum of distinct proper divisors. It is primitive when every proper divisor fails to be weird. Erdős problem 470(ii) asks whether infinitely many primitive weird numbers exist. This repository proves a finite population theorem and an equivalent formulation of the infinitude question.

## A family of 138-digit primitive weird numbers

There are at least $594494141215551133200165737836403953863872793430107051465604529$ distinct 138-digit primitive weird numbers with ten distinct prime factors. Each is the product of a specified deficient core and a prime in an explicit interval. The proof uses Pocklington certificates for the core primes, an exact gap between attainable divisor sums, and Dusart's explicit prime-counting estimates. A separate exhaustive search classifies the eligible squarefree factors with up to four primes for this particular core construction. The argument proves a finite lower bound.

[Proof, interval endpoints, attribution and search instructions](884-core-classification-and-138-digit-family.md)

```sh
python -I -S verify_884_six_prime_population.py
```

## A quantitative route to the original conjecture

There are infinitely many primitive weird numbers if and only if, for every natural $N$, some weird $n$ has $\sigma(n)/n<2+1/(N+1)$. Both implications have quantitative proofs. Every weird $n$ has a primitive weird divisor $d$ satisfying $1\le d(\sigma(n)/n-2)$. Conversely, every primitive weird integer whose index is at least $2+1/(N+1)$ divides $(2(N+1))!$. The existence of arbitrarily close approximations remains open.

[Lean source using the official definition](PrimitiveAbundancyGap.lean) · [Erdős problem 470(ii)](https://lefttosolve.com/p/Erdos470.erdos_470.parts.ii)

To reproduce the Lean check, use the formal-conjectures checkout pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its Lean 4.33.1 toolchain. From that checkout run

```sh
lake exe cache get
lake build '+FormalConjectures.ErdosProblems.«470»'
lake env lean /absolute/path/to/PrimitiveAbundancyGap.lean
lake env bash /absolute/path/to/check_884_lean.sh
```

The second check proves primitive weirdness for every prime in the specified interval and verifies an explicit 138-digit instance. The four declarations printed by the first check and the three printed by the second use only `propext`, `Classical.choice`, and `Quot.sound`. The numerical lower bound on the number of such primes uses the cited prime-counting inequality and the Python certificate. [Finite-family Lean receipt](884-lean-receipt.txt)

## Primitive weird numbers with two distinct odd prime factors

For a primitive weird number $2^k p^a q^b$ with odd primes $p<q$, only seven pairs $(a,b)$ are possible. Both exponents are at most three. Within this class, any example having an odd cube divisor must have $k\geq20$. The proof gives exhaustive bounds on the candidates for each fixed $k$. [Proof and exclusions](three-prime-multiplicity-cutoff.md) · [Subset-sum witness checks](check_three_prime_cube_cutoff.py)

For any fixed number of distinct odd prime factors, a quantitative separation argument bounds all odd exponents independently of $k$. A separate construction derives the original conjecture from a local upper bound on large gaps between consecutive primes near infinitely many prescribed powers of two. The required local gap estimate remains open. [Fixed exponent patterns](fixed-odd-exponent-pattern-reduction.md) · [Precise prime-gap target](one-sided-prime-gap-target.md)

For every sufficiently large $k$, let $M=2^{k+1}-1$. At least a constant times $M/\log^2 M$ distinct pairs in the divisor-sum windows have a prime first entry and an odd squarefree second entry with at most two prime factors. This unconditional estimate uses the short-interval sieves of Harman, Iwaniec and Li. Infinitude would follow if the second entry could be taken prime for infinitely many $k$. [Sieve argument and balanced Goldbach criterion](unconditional-prime-semiprime-windows.md)

One can also prescribe **every even sum** in a short interval near $4M$: there are then many prime first entries whose partners avoid all prime factors up to a growing cutoff. A separate argument determines how narrow the final prime interval can become when a third odd prime is available to move the center. [Prescribed sums](prescribed-goldbach-sums.md) · [Moving deficient cores](moving-core-terminal-window.md)

For weird $2^k p q$ with positive quotient $T=\lfloor(\sigma(2^kpq)-2^{k+1}pq)/q\rfloor$, the smallest possible absolute signed step in the sequence of missing residues is five. All cases of equality reduce to a single pair of explicit prime conditions. Writing $M=2^{k+1}-1$, the number of coprime odd integer candidates with absolute step at most $Y$ has order $Y^2$ for $M\ge64(Y+2)^3$; the number of actual prime pairs is $O(Y^2/\log^2(2Y))$. [Proof and exact classification](bounded-signed-steps.md)

Run the exact classification from this repository and the Lean check from the pinned formal-conjectures checkout above.

~~~sh
python -I -S check_bounded_signed_steps.py
# From the formal-conjectures checkout
lake env bash /absolute/path/to/check_signed_steps_lean.sh
~~~

The Lean files establish the signed quotient bound, its consequence for the native weird-number predicate, and divisibility by the slope plus one. The small-step classification uses the Python certificate. The counting estimates have written proofs. [Lean build receipt](signed-steps-lean-receipt.txt)

## What happens along bounded chains from 884?

Write the relative deficiency of a deficient core $m$ in lowest terms as $(2m-\sigma(m))/(2m)=D/K$. Starting at 884, allowing prime multiplication while keeping $D$ nonincreasing gives exactly eleven cores, with maximum depth five. Allowing $D\le160$ at every step gives at most 6,949 genuine cores, with maximum depth twelve. The larger computation uses a necessary primality filter, so its state count is an upper bound. [Proof and definition of each search](884-reduced-deficiency-chains.md) · [Exact eleven-core check](check_884_deficiency_descent.py) · [Bounded-prefix check](check_884_bounded_chains.py)

## A conditional route through two primes

For $k\ge4$ and $d=2^k$, the number $d(3d-1)(6d-11)$ is primitive weird precisely when $3d-1$ and $6d-11$ are both prime. The forward construction and its converse are formalized in Lean. Infinitude would follow if the two expressions were simultaneously prime for unboundedly many $k$. The signed-step analysis also gives algebraic restrictions for bounded shifts and a construction of consecutive exponents excluding bounded steps. [Lean proof, upstream credits and reproduction](affine-pair/README.md) · [Signed-step arguments](bounded-signed-steps.md) · [Exact checks](check_bounded_signed_steps.py)
