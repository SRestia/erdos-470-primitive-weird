# All nonincreasing reduced-deficiency chains from 884

For a deficient integer \(m\), let \(\delta=2m-\sigma(m)>0\), and write
\[
 \frac{\delta}{2m}=\frac D K,\qquad \gcd(D,K)=1 .
\]
A step multiplies \(m\) by a prime, requires the result to remain deficient and requires its new numerator to be at most \(D\). Prime factors already dividing \(m\), including 2, are allowed.

**Theorem.** Starting at \(884=2^2\cdot13\cdot17\), the entire tree has eleven vertices, with \(1,3,3,2,1,1\) vertices at depths zero through five. No branch has six steps. Hence this induction, even when the prime at each stage is chosen freely, cannot give infinitely many primitive weird numbers by a final multiplication by a prime.

## Why the list of possible new primes is exhaustive

Set \(g=\gcd(2m,\delta)\). Then \(2m=gK,\ \delta=gD\) and \(K>D\). For a fresh odd prime \(p\), multiplicativity gives
\[
 \delta(mp)=g\bigl((p+1)D-K\bigr),\qquad
 D'=\frac{(p+1)D-K}{\gcd((p+1)D-K,pK)} .
\]
If \(D'=D\), then \(D\mid K\), hence \(D=1\). Consequently every nonincreasing step with fresh odd primes strictly lowers \(D\) until it reaches 1, in at most \(D_0-1\) steps on an infinite path.

Suppose \(D=1\). A deficient child with \(D'=1\) needs \(c=p+1-K>0\) and \(c\mid pK\). The possibility \(c=1\) would give \(p=K\), impossible for a fresh odd prime since \(K\mid2m\). Otherwise \(p>K\ge2\) and \(\gcd(p,c)=\gcd(p,K-1)=1\). Thus the new-prime transitions are exactly
\[
 c\mid K,\quad c>1,\quad p=K+c-1\ \text{a fresh odd prime},\qquad
 K'=(K/c)p.
\]
This enumerates composite \(c\) as well as primes. Each such core has \(\delta(mp)=c\delta(m)\).

For a previously used prime \(r^a\parallel m\), multiplicativity gives a different formula
\[
 \delta(mr)=r\delta(m)-\sigma(m/r^a).
\]
The certificate checks this separately at every vertex. Whenever this is positive, it divides \(2mr\) exactly when the new reduced numerator is still 1.

## The finite tree

Initially \(\sigma(884)=1764,\ \delta=4,\ K=442,\ D=1\). Each listed new prime determines the child by the preceding exact rule.

| Current \(K\) | Admissible new primes |
|---:|---|
| 442 | 443, 467, 883 |
| 97903 | 97919, 98123 |
| 7939 | 15877 |
| 883 | none |
| 563915521 | 1127831041 |
| 43468489 | 86936977 |
| 15877 | none |
| 1127831041 | 2255662081 |
| 86936977 | none |
| 2255662081 | 4511324161 |
| 4511324161 | none |

The four leaf values \(K\) are prime and already divide their respective cores. Their \(c=1\) candidate repeats that prime. For \(c=K\), the four other candidates have the following proper factors.

| \(K\) | \(2K-1\) | Proper factor |
|---:|---:|---:|
| 883 | 1765 | 5 |
| 15877 | 31753 | 113 |
| 86936977 | 173873953 | 11 |
| 4511324161 | 9022648321 | 97 |

Across the eleven vertices there are 57 repeat-prime tests. The child is nondeficient in 39 and has reduced numerator greater than 1 in the remaining 18. The verifier prints the least prime factor for every excluded composite at internal vertices as well as leaves, checks each admitted prime by trial division through its integer square root, and recomputes the exact deficiency and denominator of every child. [Standard-library verifier](check_884_deficiency_descent.py)

~~~sh
python -I -S check_884_deficiency_descent.py
~~~

At every vertex \(D=1\), so a fresh terminal prime \(q\) yields abundance \(g(K-1-q)\). Necessarily \(q<K-1\); terminal multipliers already dividing the core form a finite set as well. The conclusion allows prime factors to be reused, but it requires nonincrease after each individual prime multiplication. Passing through a higher reduced numerator, or starting from a varying seed, remains possible.

The transition rule also explains a limitation of a one-parameter construction for other fixed seeds. On a fresh-prime plateau with \(D=1\), \(\Omega(K')=\Omega(K)-\Omega(c)+1\). On an infinite chain this eventually stabilizes, after which each step replaces just one prime factor of \(K\). If ultimately the same factor alone moves and the product of the others is \(B\), that factor must satisfy \(r_{j+1}=(B+1)r_j-1\). Take \(r_j>B+1\). Iteration of this affine bijection modulo \(r_j\) returns to 0 within \(r_j-1\) steps, as it is conjugate to multiplication by \(B+1\) modulo \(r_j\). The corresponding term is a proper multiple of \(r_j\), ending the prime chain. Thus even away from 884 an infinite chain of fresh primes with nonincreasing reduced deficiency would have to change at least two prime factors infinitely often.

## Allowing the reduced numerator to rise to 160

A larger finite graph allows \(D\) to increase or decrease at each prime multiplication. Fix \(B\ge1\), require the core after **every** step to be deficient, and require \(1\le D\le B\) there. To enumerate the possible next steps from a genuine core, retain all primes already dividing \(m\) for separate testing. For a fresh prime \(p\), put \(U=(p+1)D-K\), \(c=\gcd(p+1,K)\). The new core is deficient exactly when \(U>0\), and its new numerator and denominator are obtained by dividing \(U,pK\) by their gcd. Here \(\gcd(U,K)=c\) because \(\gcd(D,K)=1\).

* When \(p\nmid K-D\), also \(p\nmid U\). Hence \(\gcd(U,pK)=c\). The candidate must be
  \[
       p=(K+cD')/D-1,\qquad c\mid K,\quad 1\le D'\le B,
       \qquad K'=pK/c .
  \]
  Before \(p\) is known one may enumerate all these positive divisors \(c\), including 1, and retain integral candidates. Recomputing the actual deficiency and reduction removes extraneous choices.
* When \(p\mid K-D\), write \(K-D=pz\). Then \(U=p(D-z)>0\), so \(1\le z<D\). Since \(p\nmid K\), the common factor is \(pc\). One has \(D'=(D-z)/c<D\) and \(K'=K/c\). It suffices to try the integral candidates \(p=(K-D)/z\) in this finite range.

For a previously used prime \(r^a\parallel m\), the program computes \(\sigma(mr)=r\sigma(m)+\sigma(m)/(1+r+\cdots+r^a)\). It deduplicates states by the sorted bases **and their exponents**. Along a genuine path those exponents fix \(m,\sigma(m)\) and the depth (the number of prime multiplications after 884). Exact integer division, coprimality, trial factors and Fermat congruences eliminate candidates. A prime cannot fail these tests. The larger search does not certify primality of every passing candidate. A surviving composite is treated as a formal factor, so the reported states give an upper bound for genuine cores. The recovery of divisors of \(K\) can discard an inconsistent formal state, but succeeds on every genuine one since \(K\mid 2m\). [Bounded-prefix verifier](check_884_bounded_chains.py)

For \(B=160\), this computation exhausts 6,949 states, with counts by depth
\[
1,\ 169,\ 465,\ 813,\ 1391,\ 1918,\ 1378,\ 611,\ 151,\ 33,\ 16,\ 2,\ 1 .
\]
Thus at most 6,949 genuine deficient cores are reachable, and no such path takes more than twelve prime multiplications. From each core a fresh terminal prime \(r\) can make the result abundant only if \(r<\sigma(m)/\delta\). Together with the finitely many possible repeat primes, this gives only finitely many terminal products for these paths. The exact eleven-state classification at \(B=1\) has the additional trial-division proof of primality above.

## A small final absolute deficiency can require large intermediate numerators

The original sufficient condition uses odd squarefree \(Q\) with least prime factor exceeding 68 and imposes \(0<2(884Q)-\sigma(884Q)<160\) on the **completed deficient core**. This final condition does not require a bound at each intervening core. The distinction already appears in the archived 138-digit family. Its six primes in \(Q\), in increasing order, are
\[
599,\quad 1699,\quad 124853,\quad 1880509,\quad
3106261056995265157,\quad 9058624929660165853065585137293 .
\]
Here \(884Q\) itself has 70 digits, absolute deficiency 136 and reduced numerator 1. The separate terminal prime \(r\) is selected in the certified inclusive interval; the integer \(884Qr\) has 138 digits. The six displayed numbers are the certified factors of \(Q\). [Explicit family, interval and factor certificates](884-core-classification-and-138-digit-family.md) · [Primality and population verifier](verify_884_six_prime_population.py)

For any subset \(S\) of the six primes, compute \(2m_S=1768\prod_{p\in S}p\) and \(\delta_S=2m_S-1764\prod_{p\in S}(p+1)\). All 64 cores, including \(S=\varnothing\), are deficient. Put \(D_S=\delta_S/\gcd(\delta_S,2m_S)\), and let \(F(S)\) be the minimum over orders of \(S\) of the largest reduced numerator along that order. Conditioning on the final prime gives
\[
 F(\varnothing)=1,\qquad F(S)=\max\!\left(D_S,\ \min_{p\in S}F(S\setminus\{p\})\right).
\]
The minimum \(D_S\) among subsets of sizes one through six is respectively \(37,113,878389,1,1065157,1\). In increasing prime order the prefix numerators, including the root, are \(1,79,113,878389,1,1065157,1\). Hence the smallest possible peak is **1,065,157**, attained in the increasing order. In particular the actual 70-digit core cannot be reached from 884 through deficient prefixes with \(D\le160\), despite its final absolute deficiency of 136. The bounded-prefix theorem leaves the original sufficient condition for an unbounded sequence open. [Subset and optimal-order verification](check_884_deficiency_descent.py)

~~~sh
python -I -S check_884_bounded_chains.py
python -I -S check_884_deficiency_descent.py
python -I -S verify_884_six_prime_population.py
~~~
