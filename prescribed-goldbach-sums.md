# Prime inputs for every even total in a common Goldbach interval

Put \(M=2^{k+1}-1\), \(U=M^{16/25}\), \(H=M/U\), and \(I=[U,1.01U]\). Fix \(B>0\). For every sufficiently large \(k\) and **every even integer**
\[
             4M-H/4\le N\le 4M-H/5
\]
there are \(\gg_B U/(\log M\log\log M)\) distinct representations \(N=p+q\), where \(p=2M-u\) is prime, \(u\in I\), and every prime factor of \(q\) exceeds \((\log M)^B\). Each pair passes the strict divisor-block gap for two prime factors. If any of these \(q\)'s is itself prime for infinitely many \(k\), the corresponding integers \(2^kpq\) settle Erdős 470(ii). The argument permits a different \(N\) at each scale and proves the roughness conclusion for every \(N\) in the displayed interval. [Divisor-block gap](wide-phase-prime-pairs.md)

## Geometry with a prescribed sum

Write \(r=4M-N\), \(\phi(u)=u^2/(M-u)\), and \(F(p)=M+M^2/(p-M)\). Then
\[
        F(p)=2M+u+\phi(u),\qquad q=2M+u-r,\qquad
        z:=u(F(p)-q)/M=(u/U)(r/H)+O(U^3/M^2).
\]
Thus \(0.19<z<0.26\) uniformly for large \(k\), since \(U^3/M^2=M^{-2/25}\). Restrict \(u^2/M\bmod 2\) to \((0.64,0.86)\). We have \(\phi(u)-u^2/M=O(U^3/M^2)\); hence \(X=\phi(u)\bmod2\) satisfies \(0.6<X<0.9\). This gives \(3z/2<X<1+z/2\) with fixed margins. The strict gap \(hq+M<A<(h+1)p\) in the cited criterion follows, with formal abundance \(A=M+(M-u)(F(p)-q)\). Both factors are odd for a prime input and an even total. If \(q\) is composite, its least prime factor is at most \(\sqrt q<M\); the divisor obtained by multiplying that prime by \(2^k\) is semiperfect.

## Counting the phase-restricted inputs in progressions

Choose a fixed smooth function \(0\le w\le1\) on \(\mathbb R/\mathbb Z\), of positive integral and supported in \((0.32,0.43)\). Give input \(p\) the weight \((\log p) w((2M-p)^2/(2M))\). For any fixed \(C,A>0\), all \(d\le(\log M)^C\), and all reduced residues \(a\bmod d\), the sum of these weights over \(u\in I\) and primes \(p\equiv a\bmod d\) is
\[
               \frac{V}{\varphi(d)}+O_{A,C,w}(U(\log M)^{-A}),\qquad
               V=\int_I w(u^2/(2M))\,du\asymp_w U . \tag{1}
\]
The uniform maximal correlation theorem of Matomäki, Shao, Tao and Teräväinen applies since \(16/25>5/8\). Use the filtered circle of degree two, the fixed Lipschitz function \(e(x)\), and the polynomial phase \(m(2M-p)^2/(2M)\). Its estimate for \(\Lambda-\Lambda^\sharp\) holds on every arithmetic subprogression of the input interval and uniformly in the integer \(m\). Summation against the absolutely summable Fourier coefficients of \(w\) gives the same estimate for this weight. Proper prime powers contribute \(O(\sqrt M\log^2 M)\) even on the full dyadic interval. [Theorem 1.1(ii) and the maximal sum (1.4)](https://arxiv.org/html/2204.03754)

For the Cramér model \(\Lambda^\sharp\), partition \(I\) into intervals of comparable lengths \(M^{1/10}\). Its progression mass on every such interval of length \(L\) is \(L/\varphi(d)+O(L\exp(-c\sqrt{\log M}))\), by (3.11) of the same paper. The phase weight varies by \(O_w(M^{1/10}U/M)=O_w(M^{-13/50})\) inside each interval, so replacing each value by the value at its left endpoint gives (1), including the corresponding Riemann integral error. To see \(V\asymp U\), change variables \(t=u^2/(2M)\); the \(t\)-interval contains \(\gg U^2/M\) complete unit intervals, on each of which \(du/dt=M/u\asymp M/U\). [Cramér model estimate (3.11)](https://arxiv.org/html/2204.03754)

## Sieving the second summand

Set \(y=(\log M)^B\). For odd primes \(\ell\le y\) with \(\ell\nmid N\), exclude \(p\equiv N\bmod\ell\); the local density is \(g(\ell)=1/(\ell-1)\). There is no obstruction at \(2\), and an odd prime \(\ell\mid N\), \(\ell\le y\), cannot divide \(N-p\), since \(p>y\) is prime. For squarefree products \(d\) of the sieving primes the density is \(g(d)=1/\varphi(d)\) by (1).

The dimension-one bound for the sieve is uniform in \(N\): deleting factors from the standard odd-prime product can only decrease the reciprocal product over an interval of primes. Moreover
\[
 \prod_{\substack{2<\ell\le y\\\ell\nmid N}}\left(1-\frac1{\ell-1}\right)
  \ \ge\ \prod_{2<\ell\le y}\left(1-\frac1{\ell-1}\right)\gg 1/\log y,
\]
by Mertens' theorem and the convergent product \(\prod_{\ell>2}(1-1/(\ell-1)^2)>0\). Apply the lower fundamental lemma at level \(D=y^s\) for a sufficiently large fixed absolute \(s\), obtaining at least a fixed positive fraction of \(V\prod(1-g(\ell))\) before remainder terms. Their total is \(O_{A,B,s,w}(DU(\log M)^{-A})=o(U/\log y)\) by (1) with \(C=Bs\) and \(A>Bs+2\). Divide by the largest possible individual weight \(O(\log M)\) to obtain the asserted count. [Fundamental lemma application and sieve references](https://arxiv.org/html/2204.03754#S3.SS1)

The remaining binary-prime assertion requires a Goldbach representation with the specified short interval and quadratic phase on the first summand. The short-interval mean square in Halupczok's Theorem 2.3 imposes that the size of the other summand is comparable to the length of the prime interval; in these windows the other summand has size \(M\), while that length is of order \(M^{16/25}\). The theorem also has no quadratic phase restriction. [Halupczok, Theorems 2.2–2.3](https://doi.org/10.5802/jtnb.839)

## A superlogarithmic sieve cutoff from quantitative uniformity

There is an absolute \(\delta>0\) such that the same statement holds with
\[
       y=\exp((\log M)^\delta),\qquad
       \#\{p\}\gg U/((\log M)\log y).
\]
Here the constants and cutoff still work for **every** even \(N\) in the indicated interval, including when an exceptional real Dirichlet character exists.

Let \(Z=\exp((\log M)^{1/20})\), and let \(\Lambda_Z\) be the normalized indicator of integers coprime to the primes up to \(Z\). Teräväinen's 2026 preprint proves that, for the reflected input interval \(I'=2M-I\),
\[
 \|\Lambda-\widetilde\Lambda_Z\|_{U^3(I')}
        \ll \exp(-(\log M)^{2c})
\]
for some absolute \(0<c<1/40\). Fix any \(0<\delta<c\) and a sufficiently large constant \(s\); take \(D=y^s\). The model \(\widetilde\Lambda_Z\) equals \(\Lambda_Z\) unless there is an exceptional primitive real character \(\chi\) of conductor \(Q\le Z\) and real zero \(\beta\), in which case the model is \(\Lambda_Z(p)(1-\chi(p)p^{\beta-1})\). [Teräväinen, Theorem 1.1, version 2](https://arxiv.org/html/2610.03707v2#S1)

On \(I'\) restricted to any single residue class, replacing \(\Lambda\) by \(\widetilde\Lambda_Z\) in the weighted count costs \(O_w(U\exp(-(\log M)^{2c}))\). To verify this for a residue class modulo \(d\), Fourier-expand its indicator, whose coefficients have absolute sum one, and also expand the fixed smooth \(w\) into its absolutely summable Fourier series. Each resulting test is a polynomial phase of degree at most two. Multiplying a zero-extended function by such a phase preserves its integer \(U^3\) norm, since the phases cancel on every cube. The absolute value of the sum of the function is bounded by a constant times \(|I'|\) times its normalized \(U^3(I')\) norm by the Gowers–Cauchy–Schwarz inequality (embed the supporting interval into a cyclic group of size comparable to, and greater than eight times, its length). Removing prime powers contributes \(O(\sqrt M\log^2M)\).

For completeness, the uncorrected model has the following local estimate. On an interval of length \(L\asymp M^{1/10}\), its mass on any reduced residue modulo \(b\le ZD^2\) with prime factors at most \(Z\) is
\[
       L/\varphi(b) + O\big(L\exp(-(\log M)^{1/2})\big).
\]
Apply the upper and lower fundamental lemma to integers in the progression with sieve bound \(Z\), at level \(M^{1/30}\). The level divided logarithmically by \(Z\) tends to infinity as a constant times \((\log M)^{19/20}\). The contribution of the progression counting remainders is \(O(M^{1/30}\log Z)\) after normalizing. The local sieve factors cancel the normalization except for the factors dividing \(b\), giving the displayed main term. Summing the estimate over the fine intervals as for (1) gives weighted mass \(V/\varphi(b)\) with absolute error \(O_w(U\exp(-(\log M)^{1/2}))\). [Cramér model progression argument](https://arxiv.org/html/2204.03754#S3.SS1)

If there is no exceptional character, the same lower sieve as above applies. If \(Q>D\), the character term on \(p\equiv N\bmod d\), \(d\le D\) coprime to \(N\), has zero main term: average over reduced residue classes modulo \(\operatorname{lcm}(Q,d)\). Primitivity implies that \(\chi\) is nontrivial on the kernel of reduction modulo \(\gcd(Q,d)<Q\), so its sum on the compatible unit classes vanishes. Every prime of \(Q\) is at most \(Z\); the uncorrected model is supported on units modulo \(Q\). One may replace \(p^{\beta-1}\) by \((2M)^{\beta-1}\) with uniform error \(O(U/M)\). Summing the preceding model errors over at most \(Q\le Z\) residues is harmless. Summing all progression errors through \(d\le D\) still costs \(o(U/\log y)\).

It remains to handle \(Q\le D\). Restrict to residue classes \(a\bmod Q\) with \((a,Q)=1,\ \chi(a)=-1\), and \(a\not\equiv N\bmod\ell\) for each \(\ell\le y\) dividing \(Q\). On each such class the model multiplier is \(1+(2M)^{\beta-1}+O(U/M)\). Sieve by the other primes \(\ell\le y,\ \ell\nmid QN\). For a sieve modulus \(d\) the combined progression is reduced modulo \(Qd\); its weighted main term is \((1+(2M)^{\beta-1})V/\varphi(Qd)\). The total progression error over all \(d\le D\) and all classes \(a\) is \(O_w(D^2U\exp(-(\log M)^{2c}))+o(U/\log y)=o(U/\log y)\).

At least one third of the unit classes compatible with the exclusions at \(\ell\mid Q\) have \(\chi(a)=-1\). Indeed a primitive real conductor has squarefree odd part and its 2-part is at most 8. Any exceptional conductor tends to infinity as \(Z\to\infty\), since each fixed real character is nonvanishing at 1. Thus \(Q\) has some prime factor \(\ell\ge5\). The mean of its nontrivial local quadratic character among the units is zero; if one unit is forbidden its mean has absolute value at most \(1/(\ell-2)\le1/3\). The Chinese remainder theorem factors the full average over the compatible classes, so this estimate also bounds its absolute value. The fraction of all units which are compatible is exactly \(\prod_{\ell\mid Q,\ 2<\ell\le y,\ \ell\nmid N}(1-1/(\ell-1))\). Multiplying this by the remaining sieve factors gives the previous lower product up to a constant, and completes the stronger bound.
