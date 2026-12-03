# Infinitude at bounded prime support reduces to a fixed odd exponent pattern

Let \(n=2^k\prod_{i=1}^t p_i^{e_i}\) be primitive weird, with \(p_1<\cdots<p_t\) odd. Then
\[
 \max_i p_i^{e_i}\le 4(48t\,2^k)^{4^t}.                       \tag{1}
\]
In particular every \(e_i\) is at most
\[
        4^t(1+\log_3(48t))+\log_3 4.                         \tag{2}
\]
Thus, if infinitely many primitive weird numbers exist, then either their numbers of distinct odd prime factors are unbounded, or an infinite subfamily has fixed \(t\) and the **same ordered odd exponent vector** \((e_1,\ldots,e_t)\). In the latter subfamily \(k\) and \(p_1\) both tend to infinity. For \(t=2\) the seven explicit patterns in the accompanying note supersede the numerical estimate (2). [Classification with two odd primes](three-prime-multiplicity-cutoff.md)

**Deletion gives a precision estimate.** Every proper divisor of a primitive weird number is deficient. A perfect divisor is semiperfect, a representation of any semiperfect divisor scales to one for \(n\), and any proper abundant divisor left over would itself be weird. Write \(h(n)=\sigma(n)/n\), \(\eta=h(n)-2\) and \(L=\max_i p_i^{e_i}\). On deleting one copy of \(p\) with \(p^e=L\), the index is multiplied by \(1-1/\sigma(p^e)\). Deficiency of \(n/p\) gives
\[
      0<\eta<2/(\sigma(p^e)-1)\le 2/L,\qquad h(n)<3.         \tag{3}
\]
There must be at least one odd prime because a power of \(2\) is deficient.

**Successive rational approximations.** Start with \(H=h(2^k)\) and \(Q=2^k\). Process the \(2t\) integers \(p_i,p_i^{e_i+1}\) in increasing order. At \(p_i\) multiply \(H\) by \(p_i/(p_i-1)\), and at \(p_i^{e_i+1}\) multiply it by \(1-p_i^{-e_i-1}\). In either case multiply \(Q\) by the integer just processed. The reduced denominator of \(H\) is at most \(Q\), and the final \(H\) is \(h(n)\).

At each stage \(H\ne 2\). Indeed \(H=h(b)\prod_{p\in S}p/(p-1)\) for a divisor \(b\mid n\) and a set \(S\) of odd primes coprime to \(b\). If \(S\) is empty, \(H=2\) would give a perfect divisor. Otherwise the largest prime \(l\in S\) divides the reduced denominator of \(2\prod_{p\in S}(p-1)/p\), whereas the denominator of \(h(b)\) divides \(b\). It follows that \(|H-2|\ge1/Q\).

As long as \(Q<L/4\), (3) gives \(|H-h(n)|>1/(2Q)\). Let \(u\) be the next integer to be processed. Such an event exists because the final product \(Q\) already exceeds \(L\). The absolute log of every unprocessed factor is at most \(2/u\) by the elementary bound \(-\log(1-1/x)\le2/x\) for \(x\ge2\). Thus \(|\log(H/h(n))|\le4t/u\). If \(u>8t\), this log has absolute value less than \(1/2\); by \(|e^z-1|\le2|z|\) in that interval,
\[
 |H-h(n)|\le 24t/u.
\]
Consequently \(u\le 48tQ\), which also holds when \(u\le8t\). The next value satisfies \(Q'\le48tQ^2\). Iterate until \(Q\ge L/4\), reached within \(2t\) steps. Starting at \(2^k\) gives (1).

**Bounding exponents.** One always has \(P=p_1>2^k\). In fact, if \(P\le 2^{k+1}-1=M\), then the excess of the proper divisor sum of \(2^kP\) is \(M-P\in[0,M]\), representable by the binary powers through \(2^k\). The complementary proper divisors give semiperfection of \(2^kP\), which would scale to \(n\). Applying (1) with \(2^k<P\), using \(P^{e_i}\le p_i^{e_i}\) and \(P\ge3\), gives (2). For fixed \(t\) and bounded \(k\), (1) leaves finitely many choices for \(n\). Formula (2) and the finite pigeonhole principle give the stated alternative.

The rational approximation argument adapts the existing bounded-support separation estimate by starting with the *completed* binary factor and stopping at the largest odd prime-power cutoff supplied by deletion. Dickson's classical finiteness theorem fixes the binary exponent as well as the support size. The uniform-in-\(k\) exponent conclusion above gives a structural reduction of Erdős 470(ii). It does not settle which of the alternatives, if any, occurs. [Previous event argument](finite-prime-support-near-two.md) · [Dickson, 1913](https://doi.org/10.2307/2370405)
