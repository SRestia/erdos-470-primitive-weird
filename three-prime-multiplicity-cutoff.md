# A uniform exponent bound for primitive weird numbers with two odd prime divisors

Let \(n\) be a primitive weird number with exactly two different odd prime divisors. Write \(n=2^k p^a q^b\) with \(p<q\) and \(a,b\ge1\). Then
\[
  (a,b)\in\{(1,1),(1,2),(2,1),(2,2),(2,3),(3,1),(3,2)\}.
\]
In particular every such odd part is fourth-power-free. Only three exponent pairs need be considered when looking for an odd cube in this class. The bounds apply uniformly as the binary exponent grows. They give necessary conditions, leaving both the existence of an odd cube and the infinitude of primitive weird numbers open.

**The two prime sizes.** Write \(\sigma(n)\) for the sum of all positive divisors. Every proper divisor of \(n\) is deficient. Indeed a perfect or semiperfect divisor would give a representation of \(n\) by scaling its representation, and a proper abundant divisor without such a representation would itself be weird. Also \(k\ge1\), since \(\sigma(p^a q^b)/(p^a q^b)<(3/2)(5/4)<2\).

Put \(M=2^{k+1}-1\). If \(p\le M\), the proper divisors of \(2^k p\) have excess \(M-p\ge0\) over \(2^kp\). The powers of two through \(2^k\) represent \(M-p\), and the complementary proper divisors sum to \(2^kp\). Thus \(p\ge M+2\) and \(p\ge5\).

Taking both odd Euler factors to their limits strictly increases the abundancy index. After clearing denominators its excess over two has positive integral numerator
\[
 K=Mpq-(M+1)(p-1)(q-1)=(M+1)(p-1)-(p-M-1)q\ge1.
\]
As \(p-M-1\ge1\), this yields
\[
                 p+2\le q\le(p-1)^2-1=p^2-2p.                 \tag{1}
\]

**The two previous exponents.** Deficiency of \(n/q\) gives
\[
 Mpq(1-p^{-a-1})(1-q^{-b})<(M+1)(p-1)(q-1).
\]
Expanding gives the first inequality below, and using \(n/p\) gives the second:
\[
 K<\frac{Mq}{p^a}+\frac{Mp}{q^{b-1}},
 \qquad K<\frac{Mq}{p^{a-1}}+\frac{Mp}{q^b}.            \tag{2}
\]
On the interval (1),
\[
             \frac{Mq}{p^3}+\frac{Mp}{q^2}
       < \frac{q}{p^2}+\frac{p^2}{q^2}<1.                 \tag{3}
\]
For the last assertion the function \(x/p^2+p^2/x^2\) is convex on the positive real axis, so its maximum on (1) occurs at an endpoint. At \(p+2\), the desired inequality is \((p+2)^3<4p^2(p+1)\), valid for \(p\ge5\). At \(p^2-2p\) it is \(1/(p-2)^2<2/p\), also valid there. Since \(K\ge1\), equations (2) and (3) exclude both \(a\ge3,b\ge3\) and \(a\ge4,b\ge2\).

**The remaining imbalanced cases.** For \(r\nmid m\) prime, suppose \(mr^e\) is abundant and \(mr^{e-1}\) deficient. Put \(S=\sigma(m)\) and \(C=rS-2m(r-1)\). The identity
\[
 (r-1)(\sigma(mr^j)-2mr^j)=Cr^j-S
\]
implies \(Cr^{e-1}<S<Cr^e\) and \(C\ge1\). Apply this with \(r=q\) to obtain
\[
  q^{b-1}<M\sigma(p^a)<p^{a+1}.
\]
The last step uses \(M\le p-2\) and the geometric sum. Hence \(b\le a+1\), and \(b\ge4\) would force the already excluded case \(a,b\ge3\). If \(a\ge4\), we have already forced \(b=1\). Applying the same identity at \(r=p\) now gives \(p^3\le p^{a-1}<M(q+1)<p^3\) by (1). This proves the list.

**A cube-free subfamily for every binary exponent.** Put \(d=p-(M+1)\). If \(d\mid M\), then \(p^3\nmid n\) and \(q^3\nmid n\). This includes every prime of the form \(p=2^{k+1}+1\).

Write \(h=M/d\), so \(p=d(h+1)+1\), and put \(m_a=2^k p^a\), \(R_a=\sigma(m_a)/(2m_a-\sigma(m_a))\). Direct evaluation gives
\[
 R_a=hp-\frac{h(M+1)(p-1)}{d p^a+M}.                  \tag{4}
\]
For \(b\ge2\), deficiency of \(m_a q\) gives \(R_a<q\) (this number is a proper divisor). Abundance of \(m_a q^b\) gives \(q-1<R_a\) by replacing the finite Euler factor by \(q/(q-1)\). Thus \(q=\lceil R_a\rceil\). For \(a\ge3\), the fraction in (4) is strictly below one, since \(h\le M<p\). This forces \(q=hp\), impossible for a prime \(q>p\). This excludes \((3,2)\).

For \((2,3)\), the fraction in (4) is strictly below \(h/d\). If \(h\le d\), we again get \(q=hp\). Otherwise the odd numbers \(h,d\) satisfy \(h\ge d+2\), and \(q>R_2>h(p-1)\). In this case
\[
 h(p-1)^2-d(p^2+p+1)=(h-d)p^2-(2h+d)p+(h-d)>0,
\]
since \(p=d(h+1)+1\ge h+d+1\) and \(h-d\ge2\). Consequently \(q^2>M(p^2+p+1)\), contradicting the single-prime bound \(q^{b-1}<M\sigma(p^a)\).

For \((3,1)\), set \(t=hp-q\), \(T=dt\). The excesses at the previous and current exponents are
\[
 \sigma(2^kp^j q)-2^{k+1}p^j q
       =T(1+p+\cdots+p^{j-1})+M-q,\qquad j=2,3 .
\]
Abundance gives \(T>0\). Also \(t\) is even, so \(t\ge2\). Deficiency at \(j=2\) gives \(T(p+1)+M<q=hp-t\), hence \(T<h\). Write \(\Delta\) for the excess at \(j=3\). A representation of \(\Delta\) by distinct proper divisors proves semiperfection by complementation.

If \(d\ge3\), expand
\[
 \Delta-q=(T-1)p^2+(p+T-2h+1)p+\big((d+2)t-d-1\big).   \tag{5}
\]
Each coefficient lies in \([0,M]\). For the last one use \(t\ge2\) and \((d+2)t=(1+2/d)T<(1+2/d)h\le5M/9\). For the middle one use \(2h\le2M/3<p\) and \(2h-T-1\ge h\ge2d+1\ge d+1=p-M\). The coefficient on \(p^2\) is bounded by \(T<h\). The binary powers multiplying \(1,p,p^2\), together with \(q\), now represent \(\Delta\).

If \(d=1\), then \(M=p-2\), \(p=2^{k+1}+1\equiv1\bmod4\), and \(T=t\) is even. Deficiency at \(j=2\) gives
\[
 T<p-5+\frac{12}{p+2}.
\]
For \(p=5\) no positive even \(T\) qualifies. Every larger prime of the specified dyadic form is at least \(17\), so \(T\le p-5\). We have
\[
 \Delta=(T-1)p^2+(T+2)p+(M+2T).
\]
In base \(p\), the units digit cannot be the sole forbidden digit \(p-1\). That would give \(2T\equiv1\bmod p\), hence \(T=(p+1)/2\), odd. The carry is at most two. If \(T\le p-7\), the tens and hundreds digits are also at most \(M\). In the remaining case \(T=p-5\),
\[
                  \Delta-q=(T-1)p^2+2p+(p-17),
\]
again a valid representation. This excludes the last cubic pattern and proves the subfamily result.

**Finite corollary.** For \(1\le k\le19\), every primitive weird number in this class has cube-free odd part, with no upper bound imposed on its size or odd exponents. To obtain a finite check, write \(A=M+1\). The inequality \(K>0\) is equivalent to \((p-A)(q-A)<A(A-1)\), hence \(p<2A\). For each prime \(M<p<2A\) and each of the three cubic patterns, testing \(n,n/p,n/q\) places \(q\) in a finite interval. Its endpoints follow by binary search because the geometric sum \(1+1/q+\cdots+1/q^b\) decreases strictly. The program considers every odd integer in the interval. A representation of the excess by distinct proper divisors excludes weirdness. A surviving composite coordinate can also be rejected by trial division.

To verify a representation, group together divisors with the same odd part \(w=p^i q^j\). A selected subset of the binary weights in this group has the form \(c_w w\), with \(0\le c_w\le M\). The program verifies \(\sum_w c_w w=\sigma(n)-2n\), membership of every used odd part and the proper-divisor bound on its largest selected binary weight. It verifies 77,057, 297 and 1 representations for the patterns \((3,1),(3,2),(2,3)\), respectively, allowing composite trial coordinates. Run `python check_three_prime_cube_cutoff.py` using standard Python 3 with assertions enabled. [Reconstruction program](check_three_prime_cube_cutoff.py)

**Literature and scope.** Dickson's finiteness theorem fixes both the number of distinct prime divisors and, in the even case, the binary exponent. Amato, Hasler, Melfi and Parton discuss this theorem and exhibit primitive weird numbers divisible by squares of odd primes. Their Theorem 4.7 excludes odd cubes in primitive weird numbers with at most seven prime factors counted with multiplicity. The elementary one-prime identity above also appears in the local note on reconstructing a missing prime power. The unrestricted existence of a primitive weird number divisible by an odd prime cube is a question of Melfi. The calculation above concerns exactly two distinct odd primes and does not require an assumption on prime gaps. [Amato et al., *Primitive abundant and weird numbers with many prime factors*](https://arxiv.org/abs/1802.07178) · [Melfi's odd-cube question](https://mathoverflow.net/questions/506281/are-there-primitive-weird-numbers-that-are-multiple-of-a-cube-of-an-odd-prime) · [Single-prime identity](recovering-a-deleted-prime-power.md)
