# One unrestricted extra prime over a polynomially smooth odd part

Let \(c=2^kR,\ M=2^{k+1}-1,\ R>1\) odd, \(P=P^-(R)\). Assume \(P^+(R)\le P^A\) and \(M\le P/(\log P)^{3+\epsilon}\), for fixed \(A>1,\epsilon>0\) and sufficiently large \(P\). Let \(q>P^A\) be a prime occurring to exponent one in \(n=cq\). It need not be bounded by any power of \(P\). In the results below \(R\) and \(c\) may be much larger than every fixed power of \(P\).

If \(c\) is semiperfect (in particular if it is perfect), \(n\) is semiperfect. If \(c\) is weird then \(n\) has a proper weird divisor and is not primitive. For a fixed weird \(c\), every prime \(q>\sigma(c)\) actually makes \(cq\) weird with excess \(q\Delta(c)+\sigma(c)\): representing \(cq\) would require a subset sum of the divisors of \(c\) equal to a multiple of \(q\), and the sole such sum is zero. The remaining \(q\)-scaled terms would make \(c\) semiperfect. This elementary observation also appears in Benkoski–Erdős. [Benkoski–Erdős, p. 622](https://www.renyi.hu/~p_erdos/1974-24.pdf)

Suppose now that \(c\) is **deficient**. Write \(\delta=2c-\sigma(c)>0\). Abundance of \(n\) is equivalent to
\[
        \Delta:=\sigma(n)-2n=\sigma(c)-q\delta
                  =(M+1)R-(q+1)\delta>0.                         \tag{1}
\]
If no such \(q>P^A\) makes \(cq\) abundant, there is nothing to search. Otherwise the following conclusions hold for this fixed core, with the same integer \(l\) for every candidate \(q\).

1. There is \(1\le l\le C_A MP^{2A}(\log P)^2\) such that every weird product satisfies, for some \(0\le a\le M+1\),
   \[
                 aR-\delta-l<q\delta<aR+l.                       \tag{2}
   \]
   Hence at most \(O(M(1+l/\delta))\) integers \(q\) can occur in the entire range \(q>P^A\). If \(\delta\ge 2l\), each \(a\) contributes at most two integers.
2. If \(cq\) is weird and \(q<R-2l-2(M+1)\), then \(\Delta<l\). In particular every prime \(P^A<q\le R/2\) satisfies the original polynomial excess bound whenever the product is weird.
3. For **all** \(q>P^A\), if \(cq\) is weird then every proper divisor of \(cq\) is deficient. For this assertion \(c\) must be deficient as stipulated above.
4. In the remaining range \(q\ge R-2l-2(M+1)\) one has \(\delta<2(M+1)\). The candidates of (2), near the rationals \(aR/\delta\), can be decided exactly by one small subset-sum bitmap. Below we also give a uniform algorithm valid in the whole range.

### An interval common to all terminal primes

Abundance for one such prime implies \(h(R)>(1+1/M)/(1+1/q)\). Since \(q>4M\) for sufficiently large \(P\), the logarithmic inequalities from the smooth-core proof yield \(\sum_{p\mid R}1/p\ge1/(8M)\). The strong-bin lemma, the degree expansion and the terminal descent of that proof require just this lower bound, with harmless changes of absolute constants (in the descent replace \(8j\) by \(16j\)). They give an integer \(l\) as above such that the set \(S\) of subset sums on all odd parts \(u\mid R,\ u<R\), with coefficients \(0,\ldots,M\), satisfies
\[
 I=[l,W_0-l]\subset S,\qquad
 W_0=M(\sigma(R)-R)=R-\delta,\qquad S=W_0-S .
\]
Increase \(l\) to \(1\) if necessary. Also \(\omega(R)\ge P/(8M)\) and \(R\) exceeds every fixed power of \(P\). In particular \(l=o(R)\). From (1), every abundant candidate has \(\delta<(M+1)R/(q+1)=o(R)\). The final lower endpoint and \(S\) are independent of \(q\). [Smooth-core argument](growing-binary-part.tex)

The set \(C\) of subset sums of **all** divisors of \(c\) is exactly \(\bigcup_{j=0}^M(jR+S)\), with total \(\sigma(c)=(M+1)R-\delta\). Every missing integer \(z\in[0,\sigma(c)]\) therefore lies in a gap
\[
                     aR-\delta-l<z<aR+l
                     \quad(0\le a\le M+1).                       \tag{3}
\]
If \(q\delta\in C\), its complement \(\Delta\) belongs to \(C\), whose divisors are proper divisors of \(cq\). This proves (2) and its integer count, since each open interval for \(q\) has length \(1+2l/\delta\).

### Polynomial excess throughout the interior range

Put \(W=R-\delta-2l\). If \(ql\le W+1\), then \(q\le W+1\) and all translates \(I+qt\), \(t\in I\), join. They meet or adjoin \(I\), because their first element is \((q+1)l\le R-\delta-l+1\). Together these intervals cover \([l,(q+1)(R-\delta-l)]\), using ordinary divisors and disjoint \(q\)-multiples. The upper end minus \(\Delta\) is exactly \((q-M)R-(q+1)l>0\), since \(q/M\to\infty\) and \(l=o(R)\). Weirdness then forces \(\Delta<l\).

Otherwise \(ql>W+1\) implies \(q\gg R/l\), so \(\delta\ll (M+1)l\) by (1). As \(R\) exceeds every fixed power of \(P\), this gives \(q>\delta+2l\) for sufficiently large \(P\). Put \(D=\delta+2l\). When \(D<q<R-D\), if \(\Delta\ge q\), both \(\Delta\) and \(\Delta-q\) must be missing from \(C\): either representation, in the second case with the additional divisor \(q\), would contradict weirdness. By (3) their difference is within \(D\) of a multiple of \(R\), which is impossible. Thus \(\Delta<q<R-D\); (3) applied just to \(\Delta\) then forces \(\Delta<l\). For \(q\le R/2\) the condition \(q<R-D\) holds automatically here. For \(R/2<q<R-2l-2(M+1)\), use \(\delta<2(M+1)\) from (1) to get \(q<R-D\). This proves the second and fourth assertions concerning the sizes of the parameters.

For automatic primitivity consider an exact prime power \(p^e\parallel c\). The maximal proper divisor \(n/p\) is deficient if \(\Delta<\sigma(n)/\sigma(p^e)\), whose right side is at least \(n/p^e\ge qP^{\omega(R)-1}\). For \(q<R/2\) this exceeds \(l\) and therefore \(\Delta\). For \(q\ge R/2\) it exceeds \((M+1)R\) since \(P^{\omega(R)-1}\gg M+1\); (1) again suffices. Removing \(q\) gives the deficient \(c\) by hypothesis. Monotonicity of the abundancy ratio under divisibility completes the third assertion.

### Exact decisions on the residual candidates

For any \(0\le z\le\sigma(c)\), decide membership in \(C\) by testing \(a=0,\ldots,M\). Put \(b=z-aR\) and retain \(0\le b\le W_0\). Membership in \(C\) holds if and only if some retained \(b\) belongs to \(S\). It suffices to consult a bitmap for \(S\) up to \(l\): membership is certain throughout \(I\), and reflection about \(W_0/2\) handles its upper fringe.

If \(\Delta<l\), a direct small proper-divisor bitmap decides semiperfection. If \(ql\le W+1\) and \(\Delta\ge l\), the preceding construction already proves semiperfection. In the remaining case \(ql>W+1\), put \(T=\lfloor\Delta/q\rfloor\ll(M+1)l\). Since \(T<R\), the achievable sums \(t\le T\) from divisors of \(c\) all belong to \(S\); none can use the odd part \(R\). The product is semiperfect if and only if for some such \(t\) the membership test above accepts \(\Delta-qt\). Indeed every proper-divisor subset of \(cq\) splits uniquely into a subset of divisors of \(c\) and \(q\) times a subset of proper divisors of \(c\). The latter automatically excludes \(c\) at these small targets. One bitmap up to \(\max(l,T)\) suffices. At that scale enumerate only divisors of \(c\) with odd part \(<R\) and process each once. A known explicit upper bound for \(l\) can replace it throughout; for sufficiently large \(P\), \(\lceil P^{2A+3}\rceil\) works. The bitmap has polynomially many entries in \(P\), irrespective of \(q\) or \(R\); arithmetic on the input integers still depends on their bit lengths.

A finite integer check uses every deficient \(3\le c\le2000\) with nontrivial odd part and a nonempty central interval, and every fresh odd prime \(q\) making \(cq\) abundant. It computes the actual central loss and compares the predicted decision with a separate truncated proper-divisor bitmap. It covers 1,725 abundant products, including 28 weird ones, and 1,306 cases where the exact fringe algorithm's small-target condition applies. The finite check uses the displayed literal length conditions in place of asymptotic estimates. [Terminal-prime checker](check_one_terminal_prime.py)

This leaves as arithmetic inputs the existence of sufficiently nearly perfect deficient cores when \(q\ge R/2\), and of primes among the surviving integer candidates. The argument gives neither unboundedly many such cores nor an upper bound for \(\Delta\) in every exterior rational window. It only treats one fresh prime to exponent one.
