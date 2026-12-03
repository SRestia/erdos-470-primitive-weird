# The terminal window for a moving deficient core \(2^k r\)

Let \(M=2^{k+1}-1\), and let \(p<q\) and \(r\) be distinct odd primes with \(p>M\). Write \(C=2^kpq\), \(P=pq\), \(W=M(1+p+q)\), and suppose \(C\) is deficient with deficiency \(\delta=P-W>0\). A primitive weird \(Cr\) automatically satisfies this deficiency condition. Set
\[
 g=q-p,\qquad t_0=\left\lceil\frac{p-M-1}{g}\right\rceil,\qquad L=t_0p,\qquad S=\sigma(C)=W+MP .
\]
If \(g\le M+1\), \(t_0\le M\), and
\[
              r<W-2L,\qquad Mr>\delta+2L ,
\]
then every weird \(Cr\) satisfies
\[
                        0<\Delta=S-r\delta<L.                 \tag{1}
\]
In particular, for fixed \(p,q\) the terminal prime lies in a single explicit interval of length \(L/\delta\). This is an instance of the divisor-interval mechanism for [one large terminal prime](one-unrestricted-terminal-prime.md). Here the two earlier odd primes give an explicit initial interval and the binary divisors remove every exterior window.

## Proof by intervals of divisor sums

Let \(C_0\) be the set of integers \(a+ip+jq\) with \(0\le a,i,j\le M\). Each sum uses distinct divisors of \(C\), by binary expansion of the three coefficients. If \(0\le t=i+j\le M\), the choices of \(j\) fill the entire interval \([tp,tq+M]\) in the integers, because successive left endpoints are \(g\le M+1\) apart. For \(t\ge t_0\), the next such interval begins no later than \(tq+M+1\). Hence \([L,Mq+M]\subset C_0\). Reflection in \(W/2\) is valid by complementing the coefficients, and the reflected interval starts at \(Mp\le Mq+M\). Consequently
\[
                           [L,W-L]\cap\mathbb Z\ \subset C_0 .
\]
The full divisor sums of \(C\) form \(\bigcup_{l=0}^{M}(lP+C_0)\). Its missing integers in \([0,S]\) are therefore contained in the intervals
\[
 (lP-\delta-L,lP+L),\qquad 0\le l\le M+1.
\]
These intervals have width \(\delta+2L\). The distance between two consecutive intervals is \(P-\delta-2L=W-2L>r\).

Suppose \(Cr\) is weird. It is abundant and \(\Delta=S-r\delta\) is its actual abundance. For every \(0\le j\le\min(M,\lfloor\Delta/r\rfloor)\), the value \(\Delta-jr\) must be missing from the full divisor sums of \(C\). Otherwise use the binary divisors \(r,2r,\ldots,2^kr\) to add \(jr\), then complement the resulting proper-divisor sum for \(Cr\). The two sets of divisors are disjoint. Consecutive missing values are \(r\) apart, so all these values belong to one of the displayed intervals. If \(\Delta\ge Mr\), their span \(Mr>\delta+2L\) is impossible. Otherwise they reach \(\Delta\bmod r<r\). This remainder lies strictly below \(P-\delta-L=W-L\), the start of the second interval. Thus the only possible interval is the first one, whose upper endpoint is \(L\), proving (1).

For example, \(k=2,\,(p,q,r)=(17,23,29)\) gives \(M=7,\delta=104,L=34,\Delta=8\). The divisors of \(Cr=45356\) up to 8 are \(1,2,4\). Their sum is 7, so this candidate is weird. The maximal proper divisors are deficient, as can be checked from multiplicativity.

## Size of the surviving prime intervals

Suppose \(M\to\infty\), \(M=o(R)\), \(R=o(M^2)\), \(r\asymp R\), \(p,q=(2+o(1))M\), and \(q-p\asymp U\), where \(U\to\infty\) and \(U=o(M)\). These are the sizes suggested by replacing the binary core by \(2^k r\). Its normalized abundance parameter is
\[
 B(r)=\frac{M(r+1)}{r-M}=M+\frac{M(M+1)}{r-M}.
\]
In a dyadic range of \(r\), the center \(2B(r)\) sweeps through a distance of order \(T=M^2/R\).

For any primitive weird candidate in this range, the exact theorem applies automatically. The bounds \(L=O(M^2/U)=o(M^2)\), \(W\sim4M^2\), and \(0<\delta=o(M^2)\) give \(r<W-2L\) and \(Mr>\delta+2L\). Now \(S\sim4M^3\) and \(\Delta<L\) imply \(\delta\sim 4M^3/r\). In particular, at fixed \(p,q\) all candidate \(r\)'s satisfy
\[
              \frac{S-L}{\delta}<r<\frac S\delta,\qquad
              \frac L\delta\ll \frac{R}{MU}=o(\sqrt R).
\]
The final comparison uses \(R=o(M^2)\). When \(R=o(MU)\) there is at most one integer \(r\) for each \(p,q\).

There is a stronger restriction in the other direction. For fixed \(r,p\), actual abundance is the affine function
\[
 \Delta=M(r+1)(p+1)-q\big((r-M)p-M(r+1)\big).
\]
The coefficient \(D=(r-M)p-M(r+1)\sim rM\) is positive. Since \(L\ll M^2/U\) uniformly over candidates, the entire possible set of \(q\)'s is contained in
\[
 \frac{M(r+1)(p+1)}D-O\!\left(\frac{M}{RU}\right)
      <q<\frac{M(r+1)(p+1)}D .
\]
This interval has length \(o(1)\). For all large \(M\), the only possible partner is the greatest integer strictly below the upper endpoint. Thus \(r\) moves the center but simultaneously removes the positive-length partner window which underlies the two-prime gap argument. Averaging the remaining joint integer and primality constraints is a separate question.

There is also a bound for the number of survivors over the whole moving range. For \(r\in[R,2R]\) and \(U\le q-p\le 2U\), it is
\[
                    O(TU+M),\qquad T=M^2/R .
\]
To see this, put \(Q(p,B)=B(p+1)/(p-B)\). Its fixed point in \(p\) is \(B+\sqrt{B^2+B}=2B+O(1)\). Near \(2M\), its derivative in \(p\) is \(-1+o(1)\), and its derivative in \(B\) is \(O(1)\). The preceding interval places \(q\) within \(o(1)\) of \(Q(p,B(r))\). Since \(q-p=O(U)\), the possible \(p\)'s lie in an interval of length \(O(T+U)\). At fixed \(p\) the \(q\)'s lie in an interval of length \(O(T)\) as \(B\) varies, as well as the interval of length \(U\) prescribed by \(q-p\). At fixed \(p,q\) there are \(O(1+R/(MU))\) terminal integers. Multiplying gives \(O((T+U)\min(T,U)(1+R/(MU)))=O(TU+M)\).

If \(U,T\ge M^\varepsilon\) for fixed \(\varepsilon>0\), Brun–Titchmarsh with modulus one saves two factors of \(\log M\), from \(p\) and \(q\). If also \(R/(MU)\ge M^\varepsilon\), one obtains \(O_\varepsilon(M/\log^3 M)\) by the same bound for \(r\). The count uses no independence assumption on these three primes.

## An additional restriction on the three prime residues

In the exact theorem, assume also \(p,q\le3M\) and put \(J=\lfloor\Delta/r\rfloor\). For \(\|x\|\) the distance to the nearest integer, every weird candidate satisfies
\[
               J\max\bigl(\|2r/p\|,\|2r/q\|\bigr)<2.            \tag{2}
\]
Indeed \(J<M\), and \(0\le\Delta-jr<L\le Mp\) for \(0\le j\le J\). Modulo either \(v=p\) or \(v=q\), the least nonnegative residue of \(\Delta-jr\) must exceed \(M\). Otherwise \(\Delta-jr=iv+a\) with \(0\le i,a\le M\) supplies a proper-divisor representation after adding \(jr\).

Set \(f=M/v\ge1/3\), \(a=\|r/v\|\), \(b=\|2r/v\|\). Both norms are positive since the primes are odd and distinct. For any \(0<h\le1/2\), the points \(0,h,\ldots,\lfloor1/h\rfloor h\) have maximum circular gap at most \(h\). A translate of these points or their negatives must hit every closed interval of length \(h\). If \(a\le f\), the forbidden arc \([0,f]\) is hit after at most \(\lfloor1/a\rfloor\le2/b\) steps, because \(b\le2a\). If \(a>f\), then \(b=1-2a<1-2f\le f\), and the even-indexed subsequence hits the arc after at most \(2\lfloor1/b\rfloor\) steps. This proves (2).

In the range of the preceding section, if either norm is at least a fixed \(\eta>0\), (2) forces \(\Delta=O_\eta(R)\). For fixed \(p,q\) such terminal candidates lie in an interval of length \(O_\eta(R/\delta)=O_\eta(R^2/M^3)\). When \(R=o(M^{3/2})\) this leaves at most one integer \(r\). Retaining a wider terminal interval in this range requires simultaneous approximation of \(2r/p\) and \(2r/q\) by integers.

## A prime \(r\) just above \(M\)

Now take \(r=M+s\) with \(s\to\infty\), \(s=o(M)\). Write \(V=M(r+1)\), \(B=V/s\), and take distinct odd primes \(p<q\), both \((2+o(1))B\), coprime to \(r\). The mobile center \(2B\asymp M^2/s\) is far larger than \(M\) in this regime.

Suppose first that \(p\) is at distance at least \(s\) from every multiple of \(r\). Then the following criterion is exact for all sufficiently large \(M\). Write
\[
 D=sp-V,\qquad A=V(p+1),\qquad \Delta=A-Dq .
\]
The integer \(2^krpq\) is primitive weird if and only if
\[
      0<\Delta<p,\qquad \Delta\bmod r>M .                    \tag{3}
\]
Thus for fixed \(r,p\) the only possible prime \(q\) is the greatest integer strictly below \(A/D\).

To prove this, start with the divisor sums \(E=\{a+ir:0\le a,i\le M\}\). In \([0,V]\), membership means exactly that the residue modulo \(r\) is at most \(M\). The missing residues form a single cyclic interval of \(s-1\) points. Its translate by \(p\) is disjoint. Therefore \(E\cup(p+E)\) contains every integer in \([p,V]\). Since \(V\ge2p\) for large \(M\), translating by \(jp\) for \(0\le j<M\) gives
\[
 [p,V+(M-1)p]\subset\{a+ir+jp:0\le a,i,j\le M\}.
\]
Use the terminal-chain argument of the first section with the earlier primes now \(r,p\), product \(rp\), first-layer total \(W'=V+Mp\), deficiency \(D=rp-W'\), and central loss \(L'=p\). That argument requires only the central interval just proved and the two inequalities \(q<W'-2p\), \(Mq>D+2p\). Both hold because \(D\sim M^2\), \(q\sim2M^2/s\) and \(s=o(M)\). Thus weirdness forces \(\Delta<p\). In this range all divisors at most \(\Delta\) come from \(2^kr\); their subset sums form \(E\), and \(p<V\). The complementary proper-divisor criterion gives precisely the residue test in (3).

To check primitivity in the reverse implication, put \(n=2^krpq\). Removing any odd prime \(\ell\) leaves a deficient divisor since \(\Delta<2n/\ell\). Removing a factor of two leaves a deficient divisor since \(\Delta<(r+1)(p+1)(q+1)\). Both facts follow directly from multiplicativity and \(\Delta<p<q\). Every smaller divisor divides one of these maximal proper divisors. Finally \(p/D\asymp1/s=o(1)\), giving uniqueness of the integer \(q\).

Interchanging \(p,q\) in the necessary argument shows that if \(\Delta\ge q\), **both** \(p\) and \(q\) must be within \(s\) of multiples of \(r\). For fixed \(r\), on any interval \([cB,CB]\) with \(0<c<C\), the exceptional locations lie in \(O(B/r+1)\) intervals of length \(2s\). Their total length is \(O(M)\), and Brun–Titchmarsh bounds their prime count by \(O(M/\log s)\). If \(s=M^{\eta+o(1)}\) for fixed \(0<\eta<1\), their proportion among the primes in this macroscopic interval tends to zero. Controlling how often the unique candidate in (3), or the doubly restricted candidates outside (3), are actually prime remains open.
