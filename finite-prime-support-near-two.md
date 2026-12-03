# Bounded prime support near abundancy two

Let \(h(n)=\sigma(n)/n\), assume that \(n\) has no perfect divisor, and write \(r=\omega(n)\ge1\). If \(n\) has an odd prime divisor at most \(P\), then
\[
 |h(n)-2|\ \ge\ \frac{1}{2(100rP^{2r})^{4^r}}.                     \tag{1}
\]
This simple quantitative separation applies on both sides of 2 and allows arbitrary prime exponents. For a deficient or weird number the hypothesis on perfect divisors is automatic. The qualitative prime-support argument is related to Dickson's finiteness theorem for odd primitive abundant numbers and odd perfect numbers with a fixed number of prime factors. [Dickson, 1913](https://doi.org/10.2307/2370405)

**Proof.** For each \(p^e\parallel n\) introduce two events at the integers \(p\) and \(p^{e+1}\) and process them in increasing order. At the first event multiply the running value \(H\), initially 1, by \(p/(p-1)\). At the second event multiply by \(1-p^{-e-1}\). Their product is \(h(p^e)\). Set \(Q\) to the product of all event integers processed so far, initially 1. The reduced denominator of \(H\) is *at most* \(Q\), by multiplying the denominators of its individual factors.

A partial product equals \(h(b)\prod_{p\in S}p/(p-1)\), where \(b\mid n\) is the product of fully processed prime powers and \(S\) is the disjoint set of primes whose second event is pending. If this expression equals 2 and \(S\) contains an odd prime, put \(l=\max S\). The rational number \(2\prod_{p\in S}(p-1)/p=h(b)\) has reduced denominator divisible by \(l\), while the denominator of \(h(b)\) divides \(b\) and \(l\nmid b\). If \(S\) is empty, equality requires the perfect divisor \(b\). If \(S=\{2\}\), equality requires \(b=1\). In particular, **after the first odd prime event** there is always a gap \(|H-2|\ge 1/Q\).

First process all events at most \(P\), which include an odd prime event. Then \(Q\le P^{2r}\). Put \(\eta=|h(n)-2|\), and assume \(\eta\le1\), since otherwise (1) is immediate. If \(\eta\ge1/(2Q)\), the process may stop. Otherwise let \(u\) be the next event integer. There is such an event, since \(H=h(n)\) at the end. The remaining product \(R=h(n)/H\) satisfies \(|\log R|\le4r/u\). Indeed each remaining factor has log of absolute size at most \(2/u\). If \(u\ge8r\), it follows that
\[
    |H-h(n)|=h(n)|e^{-\log R}-1|\le 3\cdot(8r/u).
\]
As \(|H-h(n)|\ge |H-2|-\eta>1/(2Q)\), this implies \(u\le48rQ\); the same bound holds for \(u<8r\). Thus the next product of event integers satisfies \(Q'\le100rQ^2\). There are at most \(2r\) further events, so at every stage \(Q\le(100rP^{2r})^{4^r}\). At the end \(|h(n)-2|\ge1/Q\), or the stopping condition already yielded (1).

**Consequences.** Any sequence of deficient or weird numbers of bounded \(\omega\) with \(h(n)\to2\) has its least odd prime factor tending to infinity, with least odd prime interpreted as infinity for powers of 2. Along the sequence, the odd-part index tends to 1: each local factor is at most \(p/(p-1)\) and the number of factors is bounded. It follows that \(v_2(n)\to\infty\). By the finite-cover theorem, an infinite sequence of distinct primitive weird numbers of bounded \(\omega\), if it exists, necessarily has exactly this dyadic shape. [Finite-cover proof](finite-covers-for-weird-numbers.tex)

For a fixed odd anchor and \(\eta\to0\), (1) gives
\[
  \omega(n)\ \ge\ (1/\log 4-o(1))\log\log(1/\eta).
\]
There is a sharper base 2 when \(n=b\prod_{i=1}^s p_i\) for fixed \(b\), distinct \(p_i\nmid b\), and \(b>1\) deficient. Start with \(H=h(b),Q=b\), and process the new primes in order by multiplying by \((p+1)/p\). Every partial product is now \(h(d)\) with \(d\mid n\), hence differs from 2 by at least \(1/Q\). The same bound for log tails gives \(Q'\le100(s+1)Q^2\) unless \(\eta\ge1/(2Q)\). Consequently \(\eta\ge1/[2(100(s+1)b)^{2^s}]\); equivalently \(s\ge(1/\log2-o(1))\log\log(1/\eta)\).
