# The three-quarter phase range for the two-prime problem

Write \(M=2^{k+1}-1\). The curved windows can use any fixed closed subinterval of a phase arc of length \(3/2\) on the circle of circumference 2. This leads to two consequences.

* **Unconditionally**, for every \(0<\tau<13/30\), failure to find a primitive weird number in the two-prime windows at a sufficiently large \(k\) forces a local sum \(\gg_\tau M\log M\) of squared consecutive prime gaps of length \(>M^\tau\), on each side of \(2M\). In particular, a global tail estimate \(\sum_{p_j\le X,\ g_j>p_j^{\tau'}}g_j^2=o(X\log X)\) for any fixed \(0<\tau'<13/30\) suffices for infinitude of primitive weird numbers. The threshold improves the previous \(2/5\). [Previous curved windows](curved-two-prime-windows.md)
* **Under ordinary RH**, each sufficiently large \(k\) admits \(\gg M/\log^2 M\) pairs of odd integers \((p,q)\) satisfying the strict gap between divisor blocks below, with \(p\) prime and \(q\) having at most two prime factors counted with multiplicity. This also follows under the classical density hypothesis. If \(q\) is prime these are primitive weird numbers. A composite \(q\asymp2M\) has an odd prime divisor \(r\le\sqrt q<M\), and then \(2^kr\) is semiperfect, since its abundance \(M-r\in[0,M)\) is representable using powers of 2. Thus the paired almost-prime conclusion alone does not establish infinitude.

## Which phases can supply a whole interval

Put \(p=2M-u\), \(U\le u\le2U\), \(U=M^\alpha\), \(1/2<\alpha<1\), and
\[
 F(p)=M+M^2/(p-M),\qquad \phi(u)=u^2/(M-u),\qquad H=M/U .
\]
Write \(q=F(p)-t=2M+v\), and \(z=ut/M\). The formal two-prime abundance is \(A=M+(M-u)t\). For odd \(p,q\), take the unique integer \(h\) with \(A=M+2Mh+R,\ 0\le R<2M\). The exact congruence is
\[
 R/M\equiv\phi(u)-z\pmod 2 .
\]
Indeed \(A=M+M(u-v)+uv\), \(u-v\) is even, and \(v=Mu/(M-u)-t\). Uniformly for \(z\) in a compact subinterval of \((0,1)\),
\[
 h=t/2+O(1),\qquad v/u=1+O(U/M+M/U^2),
 \qquad hv/M=z/2+o(1),\quad (h+1)u/M=z/2+o(1).
\]
Take \(X=\phi(u)\bmod 2\in[0,2)\). If \(3z/2<X<1+z/2\), with a fixed margin on both inequalities, then \(R/M=X-z\) and
\[
 hv<R<M-(h+1)u,\qquad hq+M<A<(h+1)p. \tag{1}
\]
Such \(z\) exist for precisely \(0<X<3/2\) within this construction, since the open allowable interval is
\[
 \max(0,2X-2)<z<\min(1,2X/3).
\]
For any \(\delta>0\) small and \(X\in[\delta,3/2-\delta]\) its middle third supplies uniform strict margins and gives a \(q\)-interval of length \(\gg_\delta H\). Its endpoints are within \(O(H)\) of \(F(p)\). Also \(A=O(MH)=o(M^2)\), so a term divisible by \(pq\) cannot occur. For prime \(p,q\), sums of proper divisors not exceeding \(A\) have the form \(r+ip+jq\) with \(0\le r,i,j\le M\). Inequality (1) excludes both \(i+j\le h\) and \(i+j\ge h+1\). Removing \(p\) or \(q\) leaves a deficient divisor since both exceed \(M\), and removing 2 decreases the formal abundance by \(2^k(p+q+1)>A\). This proves primitivity.

For the reverse direction start at \(q=2M+v\), \(v\asymp U\), put \(r=F(q)-p\), \(z=vr/M\), and use \(Y=v^2/(M+v)\bmod 2\) with representatives in \([-1/2,3/2)\). Now \(A=M+(M+v)r\), \(R/M\equiv Y+z\bmod2\), and both normalized bounds in (1) again have errors \(o(1)\) around \(z/2\) and \(1-z/2\). The allowable inequalities are \(-z/2<Y<1-3z/2\). Their union for \(0<z<1\) is \((-1/2,1)\), so the same construction gives \(p\)-intervals at every phase in the trimmed arc.

## Counting genuine primes on the first side

The bad phases have relative length \(1/4+\delta\), and their preimage in \(u\in[U,2U]\) has length \((1/4+\delta+o(1))U\). Indeed the phase derivative is \(\asymp U/M\), its second derivative is \(O(1/M)\), and inverse density varies by a relative \(O(M/U^2)\) during one period. There are \(O(U/H+1)\) component intervals, all complete ones of length \(\asymp H\). This holds for either phase function.

Iwaniec's Theorem 14 bounds the prime count on \([x,x+x^\theta]\) by \((2+\epsilon)x^\theta/(\eta(\theta)\log x)\). At \(x\asymp M\), if \(\theta<1-\alpha\) is fixed we can tile each bad component by intervals of length \(x^\theta\), allowing at most one overshoot per component. Their total overshoot \(O((U/H+1)M^\theta)=o(U)\). This proves that the bad population is at most
\[
 \left(\frac{2+\epsilon}{\eta(\theta)}(1/4+\delta)+o(1)\right)\frac U{\log(2M)}.
\]
Whenever \(\eta(\theta)>1/2\), small fixed \(\epsilon,\delta>0\) make the coefficient strictly less than 1. A prime number theorem on the full interval thus guarantees \(\gg U/\log M\) eligible genuine primes. [Iwaniec, Theorem 14, p. 121](https://www.jstage.jst.go.jp/article/jmath1948/34/1/34_1_95/_pdf)

For an exponent pair \((\kappa,\lambda)\) the explicit formula on p. 121 is
\[
 \eta(\theta)=\left(1+\frac{1-\lambda+2\kappa}{3-\lambda-\kappa/2}\right)\theta
                 -\frac{\kappa}{3-\lambda-\kappa/2}.
\]
Four \(A\)-processes from \((1/2,1/2)\) give \((1/62,57/62)\). Applying \(B\) yields \((13/31,16/31)\), so \(\eta(\theta)=(223\theta-26)/141\), greater than \(1/2\) for \(\theta>193/446\). The open interval
\[
 17/30<\alpha<253/446
\]
has positive width \(2/3345\). Here \(\theta\) can be chosen in \((193/446,1-\alpha)\), while the unconditional Guth–Maynard theorem gives the full-interval prime asymptotic. Both estimates are uniform for \(\log U/\log M\) in any fixed compact subinterval. For Guth–Maynard this follows already by tiling with a fixed exponent strictly between \(17/30\) and the lower end, allowing a negligible endpoint. [Guth–Maynard, Corollary 1.3](https://doi.org/10.4007/annals.2026.203.2.6)

## Consecutive prime gaps and the conditional almost-prime count

Fix \(0<\tau<13/30\). Take \(17/30<a<b<\min(1-\tau,253/446)\), and geometrically spaced \(U=8^j\in[M^a,M^b]\). If none of the candidate intervals contains a prime, every interval is contained in a consecutive prime gap \(g\gg M/U>M^\tau\) (eventually, with the fixed positive power margin). Its midpoint is within \(O(M/U)\) of the smooth center \(F(2M-u)\), whose derivative in \(u\) lies between 1 and 2. Thus all the \(u\)'s belonging to one such gap lie in an interval of length \(O(g+M/U)=O_\delta(g)\), even though the chosen \(z\) can vary with phase. Brun–Titchmarsh bounds the number of prime inputs for that gap by \(O_{\tau,\delta}(g/\log M)\). The positive lower bound for eligible primes implies \(\sum g\gg U\); multiplying by the gap lower bound gives \(\sum g^2\gg M\). The centers lie at distance \((1+o(1))u\) from \(2M\), and the unconditional short-interval PNT gives \(g=o(M^a)\) here. Consequently the gaps from different \(U\)'s are disjoint and lie inside \((2M,2M+4M^b)\). Summation over the \(\gg\log M\) scales gives the asserted bound. The left-hand version uses the reverse phase above and the derivative of \(v\mapsto F(2M+v)\), which is bounded above and away from zero in absolute value. For the global sufficient condition choose \(\tau\) strictly between \(\tau'\) and \(13/30\).

For the RH result take \(\alpha=0.51,\theta=0.48\), for which the ordinary pair \((1/2,1/2)\) gives \(\eta=(15\theta-2)/9>1/2\). The RH short-interval PNT gives the full main term. The density hypothesis alone also suffices at any fixed exponent \(>1/2\). [Starichkova, short intervals under the density hypothesis](https://doi.org/10.1016/j.jnt.2025.04.007)

Under the same density hypothesis, the preceding prime-gap implication holds for every fixed \(0<\tau<1/2\): choose \(1/2<a<b<\min(0.51,1-\tau)\), keep \(\theta=0.48\) in the upper sieve, and use the density-hypothesis PNT both for the input main term and for \(g=o(M^a)\). This lowers the extra tail condition needed under ordinary RH to one involving only gaps \(>p^{1/2-\epsilon}\) for some fixed \(\epsilon>0\).

Each eligible \(p\) has a partner interval of length \(\gg M^{0.49}\) near \(2M\). Tiling its interior by disjoint intervals \([w-w^{0.45},w]\) gives \(\gg M^{0.49}/\log M\) odd \(P_2\)'s in total. To check oddness and the quantitative form directly, Iwaniec–Laborde's positive sifted weight \(W\) is \(\gg w^{0.45}/\log w\) by §7, especially the strictly positive \(G(b,c)\) on p. 54. Every term of the weight (3), p. 39, tests coprimality to all primes below a quantity tending to infinity; the extra outer primes in the correction terms exceed this cutoff as well. Deleting the even integers thus leaves \(W\) unchanged. Lemma 1 applied to the odd subsequence lower bounds its \(P_2\) population by this same \(W\). Multiplying by the \(\gg M^{0.51}/\log M\) different eligible \(p\)'s gives the asserted \(\gg M/\log^2 M\) distinct pairs. [Iwaniec–Laborde, pp. 39 and 54](https://www.numdam.org/item/10.5802/aif.848.pdf)
