# Unconditional prime and almost-prime pairs for the Erdős 470(ii) windows

Let \(M=2^{k+1}-1\). For every sufficiently large \(k\), there are \(\gg M/\log ^2 M\) distinct pairs of odd integers \(p<q\) near \(2M\) such that \(p\) is prime, \(q\) has at most two prime factors counted with multiplicity, and the formal abundance \(A=M(p+q+1)-pq\) lies strictly between \(hq+M\) and \((h+1)p\) for an integer \(h\ge0\). The partners \(q\) may all be taken squarefree. The argument is unconditional. A pair with \(q\) prime gives a primitive weird number \(2^kpq\). Whether such a prime partner occurs for infinitely many \(k\) remains open.

## Counting eligible prime inputs

Set \(U=M^{111/200}\), \(H=M/U=M^{89/200}\), \(p=2M-u\) for \(U\le u\le2U\), and \(F(p)=M+M^2/(p-M)\). Fix \(\delta=10^{-5}\). An eligible input has phase \(X=(u^2/(M-u))\bmod 2\) in \([\delta,3/2-\delta]\), taking representatives in \([0,2)\). The middle third of
\[
  \max(0,2X-2)<z<\min(1,2X/3)
\]
gives an interval \(q=F(p)-zM/u\) of length at least \(\delta H/9\) whose every odd integer satisfies the strict divisor-block inequalities above. The two sides of these inequalities have a uniform margin for this trimming. The exact residue identity and the proof for prime partners are in the [three-quarter phase argument](wide-phase-prime-pairs.md).

For any fixed \(11/20<\xi\le7/12\), Lou and Yao prove a lower bound \(0.99x^\xi/\log x\) for primes in \((x-x^\xi,x]\). Tiling the input interval with a fixed exponent \(11/20<\xi<111/200\), leaving a remainder \(o(U)\), therefore gives at least \((0.99-o(1))U/\log(2M)\) primes. Harman's short-interval lower sieve supplies the same lower bound, as recorded by Grimmelt immediately after (7). [Lou–Yao (1993)](https://doi.org/10.46298/hrj.1993.127) · [Harman, Theorem 10.3](https://doi.org/10.1515/9781400845934.201) · [Grimmelt, §1](https://arxiv.org/html/1910.05187v2)

The bad phases have total preimage length \((1/4+\delta+o(1))U\) in \(O(U/H+1)\) component intervals. Indeed, the phase derivative is of order \(U/M\), and its reciprocal varies by relative \(O(M/U^2)\) over a period. Iwaniec's short-interval upper bound with exponent pair \((13/31,16/31)\) has \(\eta(\theta)=(223\theta-26)/141\). Use \(\theta=111/250=0.444<0.445\) and upper constant \(2.001/\eta(\theta)\). Tiling the components with one overshoot each costs \(O((U/H+1)M^\theta)=o(U)\) in length. Their combined prime count is at most
\[
 \left(\frac{2.001(1/4+\delta)}{\eta(111/250)}+o(1)\right)\frac{U}{\log(2M)} .
\]
Here \(\eta(111/250)=18253/35250\), and the displayed coefficient without its error is \(7053807141/7301200000<0.967\). At least \(0.02 U/\log(2M)\) eligible prime inputs remain for all sufficiently large \(k\). [Iwaniec, Theorem 14, p. 121](https://doi.org/10.2969/jmsj/03410095)

## Odd squarefree partners

Let \(\beta=0.4386\). For sufficiently large \(x\), the interval \((x-x^\beta,x]\) contains \(\gg x^\beta/\log x\) odd squarefree \(P_2\)'s. The quantitative claim follows from the positive sieve weight in Hong-Ze Li's proof. The parity and squarefreeness can also be recovered directly as follows. [Li, pp. 1429 and 1441](https://www.sciengine.com/doi/pdf/24f4c4ca33c64e14bb528deed60a9962#page=1)

Write \(D=x^{\theta_1}\) and use Li's fixed parameters \(V>0,T,E\) with \(1/\theta_1<2T+E\) and \(T>E\). The sum of the weights in the interval is at least \(0.0018 x^\beta/\log x\) for all sufficiently large \(x\). Each weight is at most one. A positive weight forces every prime divisor to be at least \(D^V=x^\kappa\), where \(\kappa=\theta_1 V>0\), since any smaller prime has sieve weight \(W(p)=0\) and incurs penalty one. Thus every integer counted is odd.

The contribution from positive-weight integers divisible by \(s^2\) for a prime \(s\in[x^\kappa,x^{1/3}]\) is \(O(x^{\beta-\kappa}+x^{1/3})\), by summing \(x^\beta/s^2+1\). If \(s>x^{1/3}\), write the integer \(ms^2\) with \(m\le x^{1/3}\). For each \(m\) there are \(O(1+x^{\beta-1/2}/\sqrt m)\) possibilities for \(s\), even allowing all integers. This gives \(O(x^{1/3}+x^{\beta-1/3})\) more. Both bounds are \(o(x^\beta/\log x)\).

For a surviving squarefree positive-weight integer \(n\), extend \(W(p)=1\) to \(p\ge D^T\). For each \(p\mid n\) one has
\[
 1-W(p)\ \ge\ \frac{T-\log p/\log D}{T-E}.
\]
This follows from the two branches of Li's weight, since \(E_0\ge E\), and the right-hand side is nonpositive above the cutoff. Three or more prime divisors would make the total penalty at least \((3T-1/\theta_1)/(T-E)>1\), against positivity. This proves the claimed count of odd squarefree \(P_2\)'s.

Since \(\beta<89/200\), disjoint intervals \((x-x^\beta,x]\) tile each partner interval from one endpoint with a loss \(O(M^\beta)=o(H)\). Throughout, \(x\asymp2M\). This yields \(\gg H/\log M\) squarefree odd \(P_2\)'s per eligible input. Multiplying by the eligible prime count proves the pair estimate. If \(q\) is composite, a prime \(s\mid q\) satisfies \(s\le\sqrt q<M\). The divisor \(2^ks\) is semiperfect because its abundance \(M-s\) is a sum of powers of two among its proper divisors. All its multiples, including \(2^kpq\), are semiperfect.

## A stronger prime-gap implication

For every \(0<\tau<9/20\), absence of a prime-prime success at a sufficiently large \(k\) forces a sum \(\gg_\tau M\log M\) of squared consecutive prime gaps of length \(>M^\tau\) on each side of \(2M\). In particular, an upper bound
\[
 \sum_{\substack{p_j\le X\\p_{j+1}-p_j>p_j^{\tau'}}}(p_{j+1}-p_j)^2
       = o(X\log X)
\]
for any fixed \(0<\tau'<9/20\) would imply infinitely many primitive weird numbers.

Choose \(11/20<a<b<\min(111/200,1-\tau)\). For \(M^a\le U\le M^b\) use the same fixed \(\theta=0.444\), \(\delta\), and the same Harman lower bound after tiling at a fixed exponent between \(11/20\) and \(a\). All the positive margins are uniform. There are \(\gg U/\log M\) eligible first primes at every scale. For the opposite direction the prime input is \(q=2M+v\), \(U\le v\le2U\), with phase \(v^2/(M+v)\), now trimmed inside \((-1/2,1)\) modulo two. Its bad proportion is again \(1/4+\delta+o(1)\), giving the same count. [Reverse-window construction](wide-phase-prime-pairs.md)

For either direction, a candidate interval devoid of primes lies in a gap \(g\gg H\), hence \(g>M^\tau\) eventually. The smooth center \(F(2M\pm u)\) has absolute derivative \(1+o(1)\), and its displacement from the candidate is \(O(H)\). A particular gap can therefore serve only an \(O(g)\) range of input values, containing \(O_\tau(g/\log M)\) input primes by Brun–Titchmarsh. Summing gives \(\sum g\gg U\) and then \(\sum g^2\gg UH=M\) at that scale. Harman's theorem at a fixed exponent strictly between \(11/20\) and \(a\) gives \(g=o(M^a)\) near all these windows. Thus the gaps for scales \(U=8^j\) are disjoint on each side, and summing over \(\gg_\tau\log M\) such scales proves the claim. For the global sufficient condition take \(\tau'<\tau<9/20\) so that \(M^\tau>p_j^{\tau'}\) locally for large \(M\).

## A balanced Goldbach formulation with finitely many fixed strips

There is a second sufficient criterion that does not ask for a bound on the measure of large gaps. Keep \(U=M^{111/200}\) and \(s=u/U\in[1,2]\). With \(z\) as above, the exact relation for a real partner \(q\) is
\[
  \lambda=\frac{4M-p-q}{H}=\frac{z}{s}-\frac{u^2}{(M-u)H}.
\]
The last term is \(O(U^3/M^2)=o(1)\) uniformly. On the compact rectangle of eligible \((X,s)\), the endpoints of the \(z\)-interval depend continuously on \((X,s)\), and its width is bounded below by a positive constant. For each point choose a closed interval of positive length strictly inside the middle third divided by \(s\). Continuity preserves that inclusion, with a positive margin, in an open neighborhood. A finite subcover gives fixed intervals \(J_1,\ldots,J_m\) and neighborhoods \(V_1,\ldots,V_m\). For all large \(k\), all \((X,s)\in V_j\) in the rectangle and all \(\lambda\in J_j\) give valid partners. One can first shrink each neighborhood to preserve half its initial margin, so the finite minimum absorbs the uniform \(o(1)\).

Write \(\mathcal P_{k,j}\) for eligible primes whose parameters belong to \(V_j\). At each sufficiently large \(k\), some \(j\) satisfies \(|\mathcal P_{k,j}|\ge0.02U/(m\log(2M))\). For a fixed such \(j\) occurring infinitely often, a lower bound
\[
 \sum_{n\in(4M-HJ_j)\cap\mathbb Z}
       \sum_{p\in\mathcal P_{k,j}}\Lambda(n-p)
        \gg H\,|\mathcal P_{k,j}|
\]
on infinitely many of its scales would imply the original infinitude claim. For a fixed \(p\), prime powers of exponent at least two contribute \(O((\log M)^2)\), since consecutive powers of each exponent are spaced by \(\gg \sqrt M\) near \(2M\), and there are \(O(\log M)\) exponents. Thus an eligible pair of genuine primes would occur. The almost-prime theorem above gives the correct number of pairs with squarefree \(P_2\) partners in these strips too, because every chosen interval \(J_j\) has a fixed positive width.

Grimmelt's short-interval binary Goldbach result controls sums in a short interval, but its Lemma 5.1 puts one summand at scale \(X^{21/40+\varepsilon}\) and the other near \(X\). Here both are close to \(2M\) and the first prime belongs to \(\mathcal P_{k,j}\). The short-pattern theorem of Matomäki, Pandey, Pliego, Teräväinen and Wang starts at box width \(X^{3/5+\varepsilon}\). Its two-dimensional error is \(o(\text{box width}^2)\). Even if one enlarged \(U\) into that range, a strip containing only \(O(UH)=O(M)\) lattice pairs is smaller by a power of \(M\) than the scale of this error. Neither published bound gives the displayed restricted convolution estimate. [Grimmelt, Lemma 5.1](https://arxiv.org/html/1910.05187v2) · [Matomäki et al., Theorem 1.8](https://arxiv.org/html/2610.09567v1)

## What direct subtraction of composite weights would require

Li's choice of parameters has \(\theta_1 T<0.481\). An integer with two prime factors both exceeding \(x^{0.481}\) receives weight one, exactly as a prime does. One narrow band of such composite factors already exceeds the numerical lower bound \(0.0018\) on a positive proportion of ordinary interval centers. This claim concerns centers in a full dyadic range and does not control the centers selected by the first prime in the curved windows. [Li, the parameter choices on p. 1440](https://www.sciengine.com/doi/pdf/24f4c4ca33c64e14bb528deed60a9962#page=1)

For large \(X\), count \(X<n\le2X\) of the form \(n=ab\) with primes \(X^{0.49}\le a\le X^{0.495}\) and \(X/a<b\le2X/a\). Each product is counted once. The prime number theorem in the fixed-ratio interval for \(b\), followed by partial summation over \(a\), gives
\[
 (c+o(1))\frac{X}{\log X},\qquad
 c=\int_{0.49}^{0.495}\frac{ds}{s(1-s)}>0.020 .
\]
All these \(n\)'s have weight one at every center \(x\in[X,2X]\) whose interval contains \(n\). Put \(H=X^{0.4386}\) and let \(N(x)\) count this family in \((x-x^{0.4386},x]\). Integrating over centers, each \(n\le2X-H\) contributes at least \(H\). Dropping the end segment costs \(O(H)\) products. The mean of \(N(x)\) is therefore at least \((c-o(1))H/\log X\).

Uniformly in \(x\), \(N(x)\ll H/\log X\). One direct proof is the dimension-one upper Selberg sieve on this interval with \(z=H^{1/8}\). All the products are free of primes below \(z\). For the interval, the count of multiples of each \(d\) is its length divided by \(d\), with error at most one. The upper sieve gives a main term \(O(H/\log z)\) and error \(O(z^2\log^2 z)\), which give the claimed bound. Consequently, on a positive proportion of centers, \(N(x)\ge0.01 x^{0.4386}/\log x\): the threshold is at most \((0.01\cdot 2^{0.4386}+o(1))H/\log X<0.014H/\log X\), strictly below the lower mean. A uniform upper bound on this composite contribution small enough to subtract it from \(0.0018x^{0.4386}/\log x\) is therefore impossible. The remaining possibility involves correlation with the eligible prime inputs, or different weights.
