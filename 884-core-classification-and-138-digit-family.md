# A 138-digit family of primitive weird numbers and an exhaustive four-prime search

There are at least

~~~~text
594494141215551133200165737836403953863872793430107051465604529
~~~~

distinct 138-digit primitive weird numbers with ten distinct prime factors. They share one explicit divisor. The construction also classifies all squarefree factors \(Q\) with at most four prime divisors in the fixed \(884Q\) construction described below. The results are finite. Erdős 470(ii) asks for infinitely many primitive weird numbers. [Original problem and references](https://www.erdosproblems.com/470)

## The explicit family

Let \(Q\) be the product of the following six primes, \(m=884Q\), and \(S=\sigma(m)\).

~~~~text
599  1699  124853  1880509
3106261056995265157  9058624929660165853065585137293
~~~~

Set \(D=2m-S\). Multiplicativity gives \(D=4(442Q-441\sigma(Q))=136\). The accompanying certificate proves primality of all six factors by trial division and recursive Pocklington certificates. For every prime \(r\) in the following **inclusive** interval, \(mr\) is primitive weird.

~~~~text
L = 86767387895726059728122685411419470204535252101564276808769998995621
H = 86861571620443189841864700403818577211968808216809603350255430231222
~~~~

To prove this, put \(g=13Q\). Each divisor of \(m\) has the unique form \(au\) with \(a\mid884\) and \(u\mid Q\). If \(u<Q\), then \(au\le884Q/599<g\). At \(u=Q\), precisely \(a=1,2,4\) give divisors below \(g\). Since \(\sigma(884)=1764\), the sum of all divisors strictly below \(g\) is \(T=S-1764Q+7Q=11Q-D\). The integer endpoints above satisfy
\[
 L=\max\bigl(\lfloor(S-g)/D\rfloor+1,\ \lfloor S/(D+1)\rfloor+1\bigr),
 \qquad H=\lfloor(S-T-1)/D\rfloor .
\]
Consequently the excess \(E=\sigma(mr)-2mr=S-Dr\) satisfies \(0<T<E<\min(g,r)\). A subset of proper divisors totaling \(mr\) would have a complement totaling \(E\). Every term in that complement would be a divisor of \(m\) strictly below \(g\). Their entire sum is \(T<E\), proving weirdness.

Deleting \(r\) leaves the deficient integer \(m\). For a prime power \(\ell^v\parallel mr\), deleting one \(\ell\) multiplies the abundancy index \(\sigma(mr)/(mr)\) by \(1-1/\sigma(\ell^v)\). Each old prime power has divisor sum strictly smaller than \(r+1\). Thus deleting any old prime gives an index even smaller than that of \(m\). All proper divisors are deficient by monotonicity of the index under divisibility. The cost of the factor 2 is accounted for by \(\sigma(2^2)=7\). The other odd factors are 13, 17, the six displayed primes, and \(r\).

Both \(mL\) and \(mH\) have 138 decimal digits. The number of prime choices is \(\pi(H)-\pi(L-1)\). Write \(f_c(x)=x(1/\log x+1/\log^2x+c/\log^3x)\). At our endpoints, Dusart's Theorem 6.9, equation (6.7), gives the lower bound \(f_2(H)-f_{2.334}(L-1)\). The checker rounds logarithms outward using rational intervals, then takes the ceiling of the resulting lower bound. This yields the integer in the opening paragraph. Distinct \(r\) yield distinct products. [Dusart's explicit prime-counting inequalities](https://arxiv.org/pdf/1002.0442#page=9)

One explicit member uses \(r=53995503\cdot 2^{200}+1\). Modular exponentiation gives \(11^{(r-1)/2}\equiv-1\bmod r\). For every prime divisor of \(r\), the order of 11 is divisible by \(2^{200}\), which exceeds \(\sqrt r\). Thus \(r\) is prime. The checker verifies the gap inequalities directly for this \(r\) and displays the 138-digit product.

## Exhausting four prime factors

The search fixes squarefree \(Q\), all of whose primes exceed 68, and \(1\le j(Q)=442Q-441\sigma(Q)\le39\). For \(\omega(Q)\ge2\), one has \(j(Q)\equiv2\pmod4\) and \(j(Q)\equiv Q\pmod{441}\). In particular only \(2,10,22,26,34,38\) can occur. The latter congruence also gives an immediate exclusion of \(j=14\) with any number of appended primes.

Take an increasing prefix \(U\mid Q\) of the prime factor list. Define \(A=442U-441\sigma(U)\), \(B=441\sigma(U)\). The multiplicative factor \(\sigma(Q/U)/(Q/U)\ge1\) and the positivity of \(j(Q)\) force \(A>0\). If \(s\) primes remain, with least member \(p\) and product \(R\), then
\[
 j(Q)=AR-B(\sigma(R)-R),
 \qquad A\le B\bigl((1+1/p)^s-1\bigr)+39/p^s.
\]
The right side decreases strictly with \(p\). Its last possible integer \(p\) is obtained by doubling and bisection with exact integers. After adjoining \(p\), the next prefix has \(A'=Ap-B>0\) and \(B'=B(p+1)\). These inequalities prove completeness at each prefix without a size cap on \(Q\).

For the last two primes, write \(g_0=\gcd(A,B)\), \(a=A/g_0\), \(b=B/g_0\). Every target \(t\) is a multiple of \(g_0\). The exact identity
\[
 (ap-b)(aq-b)=b(b+a)+a(t/g_0)
\]
reduces the search to all positive divisor pairs of the right side. Positivity follows because appending just either of the two primes still gives a deficient prefix. For each pair we test integrality, distinctness, increasing order and primality. The checker validates the product and primality of every factorization it uses. FLINT supplies integer factorization and primality proofs. [FLINT primality algorithms](https://flintlib.org/doc/algorithms/number-theory/primality-proving.html)

| Number of primes in \(Q\) | 0 | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|
| Number of eligible \(Q\) | 1 | 7 | 4 | 3 | 4 |

The complete list with four primes is as follows.

| Primes in increasing order | \(j(Q)\) |
|---|---:|
| 491, 4441, 206993, 2284663 | 34 |
| 599, 1699, 124853, 1880509 | 34 |
| 601, 2389, 5443, 3413897 | 38 |
| 617, 1627, 32119, 7125691335857 | 34 |

Applying the same two-prime identity to the second row yields the six-prime core above. For the previously recorded five-prime prefix \(617,1627,32119,7125691444783,466073798132661672253\), the earlier search had left targets 14, 22 and 34 unsettled. The mod-7 argument excludes 14. For 22 and 34 one has \(a=19\). The certificate lists the complete prime factorizations of \(b(b+a)+a(t/2)\), verifies them with recursive Pocklington proofs, and checks that no divisor pair has both members congruent to \(-b\bmod19\). Thus these two targets fail even before a prime test on the putative extension.

## Reproduction and attribution

Put the three Python files accompanying this note in the same directory. The family, its population bound and the three formerly open exclusions use only the standard library.

~~~~sh
python -I -S verify_884_six_prime_population.py
~~~~

To repeat the entire search through four primes and recover the six-prime extension, install python-flint in a Python environment and run the exhaustive search there.

~~~~sh
python -m pip install python-flint==0.9.0
python classify_884_four_primes.py
~~~~

The Lean development proves the gap criterion, the implication for **every** prime in the displayed interval, and primitive weirdness of the explicit 138-digit instance. Its conclusion uses the upstream definition `Erdos470.PrimitiveWeird`. The certificate evaluates Lucas primality tests by binary powering in the kernel. The standard-library Python checker supplies the numerical population bound using Dusart. [General gap criterion](PrimitiveWeirdGap.lean) · [Interval theorem and explicit instance](PrimitiveWeird138.lean) · [Lean receipt](884-lean-receipt.txt)

From the root of a formal-conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its pinned dependencies prepared, run the following commands. All three theorems depend on `propext`, `Classical.choice`, and `Quot.sound`.

~~~~sh
lake build +FormalConjectures.ErdosProblems.«470»
lake env bash /absolute/path/to/check_884_lean.sh
~~~~

Benkoski and Erdős posed the primitive-weird infinitude problem. The prior project handoff attributes the \(884\) seed with \(617,1627,32119\) and its four-prime extension in the last table row to Claude's independent search. The previous project work supplied the divisor-gap construction, the two-prime factorization identity and the reusable rational counting checker by the name of `check_fixed_core_population.py`. This investigation supplies the exhaustive four-prime classification, the six-prime core, its prime certificates, the 138-digit count, and the three stated exclusions. The remaining infinitude problem would follow from an unbounded sequence of eligible \(Q\), whose existence these computations leave open.
