# Bounded signed steps in two-prime weird numbers

Let \(n=k+1,\ M=2^n-1,\ d=p-M\), where \(p<q\) are odd primes and \(2^kpq\) is weird. Write \(A=M(p+1)-dq\), \(T=\lfloor A/q\rfloor\), and assume \(T\ge1\). The step \(e\) is the unique signed representative of \(q\) modulo \(p\) occurring as the difference of successive residues below. Put \(h=|e|\).

The run satisfies
\[
  T<h,\qquad T(T+1)\le d-2.
\]
For \(M\ge64(h+2)^3\), write \(q=sp+e\). Then \(s+1\) divides \(e\) or \(e+1\). Uniformly for \(M\ge64(Y+2)^3\) with \(Y\ge2\), the number of qualifying pairs with \(h\le Y\) is \(O(Y^2/\log^2(2Y))\). For coprime odd integer candidates satisfying the same divisor-block test, the count has exact order \(\Theta(Y^2)\) as \(Y\) grows.

For true prime pairs, the minimum possible \(h\) is 5. Equality holds precisely when \(n\ge6\) is even and both \(p=5\cdot2^{n-2}-3\) and \(q=5\cdot2^n-7\) are prime. For example \(n=10\) gives \(p=1277\), \(q=5113\). These results concern the positive-quotient branch and give no infinite set of prime pairs.

## The residue interval

The three-block criterion gives \(M<p<2M\). If \(q\le2M-1\), the identity
\[
 A=M-(q-p)/2+\bigl(M-(q+1)/2\bigr)p+\bigl(M-(p-1)/2\bigr)q
\]
represents \(A\) using three binary blocks of proper divisors. Thus \(q>2M\). Since \(0<A<M(p+1)<pq\), any sum of proper divisors equal to \(A\) would equal \(r+ip+jq\) with \(0\le r,i,j\le M\). For each \(0\le j\le T\), one has \(0\le A-jq<(M+1)p\). Such a representation exists exactly when \((A-jq)\bmod p\le M\) for some such \(j\). This gives the necessary and sufficient condition
\[
 0<u_{d+j}=(-(d+j)q\bmod p)<d,\qquad 0\le j\le T .
\]
Here \(T<M\). Since \(2d<p\), every difference \(u_{d+j}-u_{d+j+1}\) equals the same signed integer \(e\ne0\). With integers \(s,b\) one has
\[
 q=sp+e,\quad u_{d+j}=bp-(d+j)e,\quad hT\le d-2 .
\]
The two endpoints suffice. Evaluating at \(j=0\) gives \(p\le(h+1)d\). Indeed \(b\ne0\). For \(b>0\) use \(bp=u_d+de<(h+1)d\). For \(b<0\) use \(-bp=-u_d-de<hd\). Also \(q<(h+1)p\), since \(dq<M(p+1)<p^2\). In particular \(1\le s\le h+1\). [Pajunen's criterion](https://plouffe.fr/Fibonacci%20Quartely/pajunen.pdf) · [Iannucci's definitions](https://arxiv.org/abs/1504.02761)

## Quotient and step

Put \(H=s+1,\ D=M-sd\). Then \(p=Hd+D\), and \(A=M+pD-ed\). The real affine function \(bp-ex\) lies in \([1,d-1]\) throughout \([d,d+T]\). At \(x=p/H\) it equals \(x(Hb-e)\), an integer multiple of \(x\). If \(x\ge d\), this value cannot lie in the allowed interval. Consequently \(D<0\) or \(D>HT\).

If \(D<0\), then \(A<M+hd\le hp<hq\), proving \(T<h\). If \(D>0\), then \(s<h\) by \(p\le(h+1)d\). Using \(D\ge HT+1\) in \(M+pD-ed=A<(T+1)(sp+e)\) gives
\[
 (T+1-s)p< e(d+T+1)-M \le (h+1-s)d+h-2-D .
\]
The last bound uses \(hT\le d-2\). If \(T\ge h\), setting \(K=h+1-s>0\) gives \(KM<h-2-D\), contradicting \(M>d>h\). This proves the two displayed quotient bounds. Their leading constant in \(T^2/d\) is sharp among odd integer candidates. In the previous cubic construction take \(s=2^t\ge4,\ M=s^3-1,\ d=s^2-s+2,\ p=M+d,\ q=s(p+1)+1\). There \(0<(s-2)q-A=2p+s-2-M+1<q\), hence \(T=s-3\) and \(T^2/d\to1\). Indeed \(p=(s+1)d+z\) with \(z=s(s-2)-1\), and \(q\equiv s+1\bmod p\). The two endpoint residues are \(z\) and \(z-(s+1)(s-3)=2\), both in \((0,d)\).

Yu's published argument proves \((T+1)(2T+3)\le M\); in its nonnegative-\(D\) case it also proves \(h\ge T+2\), and in its negative-\(D\) case it obtains \(d-2>4T^2\). Thus the quotient inequalities above follow already from that work. The short argument below has also been checked from the native Mathlib predicate for weird numbers, including \(T=0\) in the product bound. The finite small-step classification and the uniform divisibility condition are separate consequences of retaining the individual signed step. [Yu's original manuscript](https://zenodo.org/records/24721868) · [Signed-run Lean proof](SignedRunGrowth.lean) · [Native weird-number theorem](NativeSignedRun.lean)

## Uniform congruences and counting

In the negative branch \(A>0\) gives \(D>-(h+1)\). In the positive branch \(T<D/H\), hence
\[
 (p-e)D < H\bigl(sp+e(d+1)-M\bigr).
\]
Since \(h<d<p/2\), both signs satisfy
\[
  -h-1<D<2H(s+h),\qquad |D|\le4H(h+1).
\]
This reduces each fixed \(h\) to finitely many triples \((s,e,D)\). If \(M\ge64(h+2)^3\), then \(d=(M-D)/s>32(h+2)^2\). Thus \(p=Hd+D\ge Hd/2\) and \(|b|<(h+1)d/p\le2(h+1)/H\). In particular \(|bD|<d\). In
\[
 u_d=(Hb-e)d+bD,\qquad 0<u_d<d
\]
the integer \(Hb-e\) must therefore be 0 or 1. Lean verifies this divisibility implication from the two endpoints. [Congruence proof](SignedRunCongruence.lean)

The identity also determines the sign restriction on \(bD\) in each case.

Each sign \(e=\pm h\) and divisor \(H\ge2\) of \(e\) or \(e+1\) allows \(O(h)\) possible \(D\), using \(D\equiv M\bmod 2s\), \(s\le h+1\) and \(H/s\le2\). Each \(D\) determines \(p,q\). The case \(h=1\) has \(s\le2\). For the rest, summing the ordinary divisor function at \(h-1,h,h+1\) and using \(\sum_{j\le Y+1}\tau(j)=O(Y\log(2Y))\) gives a preliminary upper bound \(O(Y^2\log(2Y))\).

For each fixed triple write \(M=sd+D,\ p=Hd+D,\ q=sp+e\). Then
\[
 A=(s+HD-e)d+D(D+1).
\]
The quotient of the two affine functions \(A,q\) has eventually constant floor, even when its limit is an integer. The same observation applies to \(b\) obtained by reducing \(-de\) modulo \(p\). The endpoint inequalities become affine inequalities in \(d\), with eventually constant truth values. The integrality and parity of \(d=(2^n-1-D)/s\) restrict \(2^n\bmod 2s\) to an eventually periodic set of exponents. Thus the whole fixed-step branch is, up to a finite initial range, precisely a finite union of simultaneous-primality conditions on explicit pairs of affine functions of \(2^n\).

### Exact order for the integer candidates

Uniformly for \(M\ge64(Y+2)^3,\ Y\ge2\), the upper bound is in fact \(O(Y^2)\). In the positive branch the inequality for \((p-e)D\), together with \(p-e>p/2,\ p\ge Hd/2\), gives \(D<2Hs+8h\). The negative branch has \(D>-h-1\). After restricting to \(D\equiv M\bmod 2s\), each admissible \(H\) therefore allows \(O(1+s+h/s)\) values of \(D\). Now \(s=H-1\) is comparable to \(H\), and \(H\) divides one of \(h-1,h,h+1\) for \(h\ge2\). Summing the terms proportional to \(H\) uses \(\sum_{r\le Y+1}\sum_{H\mid r}H=O(Y^2)\). The terms proportional to \(h/H\) cost \(O(Y\sum_{r\le Y+1}\sum_{H\mid r}1/H)=O(Y^2)\). Both estimates follow by reversing the divisor sums.

The order is attained even among coprime odd integers when \(Y\) tends to infinity. For even \(h\le Y\), take odd \(h/2<D<h\), \(p=2M-D,\ q=p+h,\ d=M-D\), so \(s=1\). Direct subtraction gives
\[
 A-(D-h/2)q=M+(h/2)(h-D)\in(0,q).
\]
Thus \(T=D-h/2\) and the two missing residues are \(hD/2\) and \(h(h-D)/2\), both strictly between 0 and \(d\). The interval for \(D\) has length \(h/2\). Since \(\gcd(p,q)=\gcd(2M-D,h)\) and \(h\) is even, inclusion and exclusion counts \(\varphi(h)/2+O(\tau(h))\) choices coprime to \(h\), all automatically odd. Summing gives \(\gg Y^2\), since \(\varphi(2j)\ge\varphi(j)\) and \(\sum_{j\le X}\varphi(j)\gg X^2\). Different \((h,D)\) give different ordered pairs. This establishes \(\Theta(Y^2)\) throughout the stated growing range.

### Upper bound for genuine prime pairs

In the same range the number of pairs of primes is \(O(Y^2/\log^2(2Y))\). Here is the uniform sieve and summation argument. In a dyadic range \(Z/2<h\le Z\), write \(h=Hj+c\) with \(c\in\{-1,0,1\}\), \(j\ge1,\ H\ge2\). Bounded \(h\) can be handled separately. Each \(s,e\) restricts the prime input \(p=M+(M-D)/s\) to one interval enlargeable to length \(L=C(H+j)\) with an absolute \(C\). Thus \(L\gg\sqrt Z\). The second prime must be \((H-1)p+e\).

For an interval of length \(L\), the two-prime upper-bound sieve gives
\[
 \ll \frac{L}{\log^2 L} f((H-1)h),\qquad
 f(a)=\prod_{\ell\mid a,\,\ell\text{ prime}}(1+6/\ell).
\]
For completeness, sieve only by primes \(\ell\nmid 2(H-1)h\). Each has exactly two forbidden residues. At a squarefree good modulus \(d\) the counting error is at most \(2^{\omega(d)}\), uniformly in the interval start. The usual Selberg upper-bound inequality with cutoff \(z=L^{1/8}\) gives main term \(L/G(z)\), and error \(O(z^2\log^2(2z))\) by \(|\lambda_d|\le1\) and \(\sum_{d\le z}2^{\omega(d)}=O(z\log(2z))\). Its denominator is the sum over squarefree good \(d\le z\) with weight \(\prod_{\ell\mid d}2/(\ell-2)\). Restrict first to products of good primes up to \(w=z^{1/10}\). With these product weights normalized as a probability, the mean of \(\log d\) is at most \(2\sum_{\ell\le w}\log(\ell)/\ell=2\log w+O(1)\). At least half of the product weight has \(d\le z\) for large \(z\), by Markov's inequality. Mertens' product estimate therefore gives \(G(z)\gg(\log z)^2/f((H-1)h)\): the loss from each excluded odd prime is at most \(\ell/(\ell-2)\le1+6/\ell\). Both input primes exceed \(z\). [Selberg upper-bound sieve, §1](https://web.math.princeton.edu/~gyujino/Selbergsieve.pdf)

It remains to bound the singular factors in the short list of slopes. For each fixed \(c\), one has
\[
 \sum_{\substack{Hj\le Z+1\\H\ge2,\,j\ge1}}
     (H+j)f((H-1)(Hj+c))=O(Z^2).
\]
Indeed, if \(1\le a\le X\) and \(c=\pm1\), the mean of \(f(ax+c)^2\) over \(1\le x\le X\), omitting zero, is \(O(1)\) uniformly in \(a\). Expand \(f(n)^2=\sum_{d\mid n}g(d)\), with nonnegative squarefree-supported \(g(d)\le C_0^{\omega(d)}/d\). For each contributing \(d\) the progression is empty or gives at most \(X/d+1\) values. The mean is bounded by the convergent sum \(\sum_d g(d)/d\), plus \(O((\log(2X))^{C_0}/X)\) from \(d\le X^2+1\). The same uniform second-moment bound holds for \(f(x)\) and \(f(x-1)\), omitting zero. For \(H\ge j\), fix \(j\) and sum over \(H\le (Z+1)/j=X\), where \(j\le X\). Cauchy–Schwarz and submultiplicativity give \(O(X^2)\), with an extra \(f(j)\) if \(c=0\). For \(j\ge H\), fixing \(H\) instead gives \(O(X^2 f(H-1)f(H))\), \(X=(Z+1)/H\). The remaining series with weights \(j^{-2}\) or \(H^{-2}\) converge since \(f(r)=O_\epsilon(r^\epsilon)\). This proves the weighted sum. The dyadic interval contributes \(O(Z^2/\log^2(2Z))\), and summing it proves the prime upper bound. Getting a positive number of genuine pairs at infinitely many dyadic bases remains a separate prime lower-bound problem.

## A fixed step escaping every finite prime sieve

Take \((s,e,D)=(2,-9,-1)\). For \(n\ge5\), put \(d=2^{n-1}\). The two coordinates and the abundance are
\[
 M=2d-1,\qquad p=3d-1,\qquad q=6d-11=2p-9,\qquad A=8d .
\]
Here \(M<p<2M<q\) and \(q\le A<2q\). The two residues from the original test are \(9d\bmod p=3\) and \(9(d+1)\bmod p=12\), both strictly between zero and \(d\). Whenever both coordinates are prime this gives a primitive weird number. For example, \(n=7,8\) give \((191,373)\) and \((383,757)\).

For any finite set of odd primes \(S\), take \(n\ge5\) divisible by every \(\operatorname{ord}_r(2)\) for \(r\in S\). Then \(2p=3\cdot2^n-2\equiv1\bmod r\) and \(q=3\cdot2^n-11\equiv-8\bmod r\). Both coordinates are odd. Thus they simultaneously escape every prime in any prescribed finite sieve on an infinite arithmetic progression of exponents. Also \(\gcd(p,q)=\gcd(p,9)=1\). At stage \(i\), putting the prime factors of every earlier coordinate and all odd primes up to \(i\) in the sieve gives an increasing sequence of exponents whose coordinate products are pairwise coprime and whose two least prime factors both tend to infinity.

On any exponent progression \(n=a+Lt\), \(a\ge0,\ L\ge1\), put \(X=2^t\). The two coordinate polynomials, after multiplying the first by 2, are \(3\cdot2^aX^L-2\) and \(3\cdot2^aX^L-11\). Their reciprocal polynomials are Eisenstein at 3, so both are irreducible over \(\mathbb Q\). This checks algebraic factorization after progression restriction as well as finite prime sieving. Simultaneous primality for infinitely many exponents in this branch remains open.

The distinction between the two checks occurs already at step 4. The classified branch \((s,e,D)=(3,4,9)\) has \(p=(2^{n+2}-13)/3,\ q=2^{n+2}-9\) for even \(n\). Given a finite set \(S\) of odd primes, choose \(n+2\) to be an even multiple of the order of 2 modulo \(3\prod_{r\in S}r\). Then \(p\equiv-4,\ q\equiv-8\bmod r\) for every \(r\in S\), including \(r=3\) if present. Nevertheless \(q=(2^{(n+2)/2}-3)(2^{(n+2)/2}+3)\) throughout this branch, and both factors exceed 1 for large even \(n\). Thus finite local admissibility alone is insufficient even among the classified signed steps.

There are also arbitrarily large compatible sets on **both** sides. Take any integers \(a\ge3\) and \(1\le b<a\), and put
\[
 P_a=2^{n+1}-(2^a+1),\qquad Q_b=2^{n+1}+(2^b-1).
\]
The slope-one formulas above apply with \(D=2^a-1,\ h=2^a+2^b\). They give \(T=D-h/2\ge1\) and endpoint residues \(hD/2,\ h(h-D)/2\). These are strictly between 0 and \(d=M-D\) for all sufficiently large \(n\). In particular, choose any two finite sets of indices with \(\min a>\max b\) and \(\min a\ge3\). At every sufficiently large \(n\) each cross pair satisfies the integer divisor-block test. If \(n+1\) is a multiple of all the orders from \(S\), then \(P_a\equiv-2^a\) and \(Q_b\equiv2^b\bmod r\) for all \(r\in S\) and all indices simultaneously. If each \(a\equiv1,5\bmod6\) and each \(b\equiv2,4\bmod6\), then \(2^a+1\) and \(2^b-1\) are divisible exactly once by 3, as seen modulo 9. Every coordinate polynomial in \(2^t\) is then Eisenstein at 3 along every exponent progression \(n=c+Lt\), \(c\ge0,\ L\ge1\). A prime on each side at the same exponent gives a genuine pair.

Dirichlet's theorem does supply **prime exponents** in this construction. Indeed \(n\equiv-1\bmod L\), where \(L\) is the least common multiple of the orders, is a reduced residue class. For any fixed choice of these two finite sets of indices, one can choose increasing prime exponents \(n_i\) so that all coordinate values across all stages are pairwise coprime and at stage \(i\) every coordinate has least prime factor larger than \(i\). At each stage add to \(S\) the odd prime divisors of all differences of distinct coordinate shifts, the prime divisors of every earlier coordinate, and all odd primes up to \(i\). A common divisor of two coordinates within one stage would divide the difference of their shifts.

The least prime factors in this selection can all exceed \(c\log n_i\) for an absolute \(c>0\). Choose \(y\) larger than every earlier coordinate and every fixed shift difference, and \(L_y=\operatorname{lcm}(1,\ldots,\lfloor y\rfloor)\). Each odd prime \(r\le y\) has \(\operatorname{ord}_r(2)\mid L_y\). Linnik's theorem gives a prime \(n_i\equiv-1\bmod L_y\) with \(L_y-1\le n_i\ll L_y^C\) for an absolute \(C\). Therefore \(\log n_i=O(y)\) by the Chebyshev bound, and all coordinates are free of prime factors up to \(y\). [Linnik's theorem](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=6196&wshow=paper)

For fixed finite index sets the translation in these linear forms is restricted to \(x=2^{n+1}\), giving \(O(\log X)\) possible translates up to \(X\). Maynard's theorem locates bounded prime clusters with a varying integer translate. Baker and Pollack can confine the cluster to an interval of length \(X^{7/12+\varepsilon}\), which still leaves its translate free within that interval. To apply a cluster result to the displayed construction one needs a prime on each side at the same dyadic translate. [Maynard](https://annals.math.princeton.edu/2015/181-1/p07) · [Baker and Pollack](https://ems.press/journals/rmi/articles/15006)

## Consecutive exponents excluding all bounded steps

For any integers \(Y\ge2\) and \(J\ge1\), there is an arithmetic progression of starting exponents \(N\) such that at each of \(N,\ldots,N+J-1\), **both** coordinates of every candidate in the positive-quotient branch with \(|e|\le Y\) are composite. The starts can also be restricted to any given residue class of exponents. This disproves bounded waiting times for this bounded-step family.

To prove it, write \(H=s+1\) and use \(s\le Y+1,\ |D|\le4H(Y+1)\) from the endpoint bounds. For each fixed triple define its rational coordinates at any exponent \(j\) by
\[
 p_j=(H(2^j-1)-D)/s,\qquad q_j=H(2^j-1)-D+e.
\]
Take \(m=\lceil\log_2(16(Y+2))\rceil\), \(B=4(Y+2)2^{m+J}\), and \(L=\operatorname{lcm}(1,\ldots,B)\). If a prescribed starting class modulo \(K\) is required, increase \(m\) to an exponent in this class and enlarge \(B\) to be at least \(K\). Use starts \(N=m+iL\) with \(i\ge1\). For \(m\le j<m+J\) write \(n=j+iL\). Whenever \(b\le B\) and \(v_2(b)\le j\), we have \(2^n\equiv2^j\bmod b\). Indeed both powers vanish modulo the 2-part of \(b\), and Euler's theorem applies to its odd part \(b'\) since \(\varphi(b')\le B\) divides \(L\).

Given a candidate at \(n\), first use this congruence with \(b=2s\), whose 2-adic valuation is at most \(m\). The quantity \((2^j-1-D)/s\) is consequently an even integer, just as at \(n\). Thus \(p_j,q_j\) are odd integers. Since \(2^j\ge16(Y+2)\), the displayed formula and bound on \(D\) give \(p_j,q_j>1\) and \(sp_j,q_j\le2H2^j<B\). Apply the congruence with \(b=sp_j\) and \(b=q_j\). Their 2-adic valuations are respectively \(v_2(s)\) and 0. It follows that \(p_j\mid p_n,\ q_j\mid q_n\), and both divisors are strictly smaller than their corresponding coordinates at \(n\).

For example, without a prescribed starting class, take \(J=\lfloor\log_2 Y\rfloor\) and \(N=m+L\). The elementary Chebyshev bound \(\log L=O(B)\) gives \(\log N=O(Y^3)\). This yields arbitrarily large starts with a gap of length at least \(\tfrac13\log_2\log N-O(1)\) even at a step cutoff \(c(\log N)^{1/3}\) for an absolute \(c>0\). The argument allows successes at other exponents and does not control unbounded steps or the initial quotient \(T=0\).

Run `python3 check_bounded_signed_steps.py` from the repository root to check the finite examples. The program enumerates the proper-divisor sums for the two step-9 prime pairs, checks both endpoints of the shift construction and verifies modular divisibility for two composite blocks. The proofs above give the statements for unbounded exponents. [Verification program](check_bounded_signed_steps.py)

## The first genuine step

The accompanying standard-library program checks this finite reduction through \(h=5\). It enumerates the full bounds on \(s,e,D\). For \(n=2,\ldots,15\) it compares the endpoints against the original run. For \(n\ge16\), each admissible \(d\) exceeds 4096. To certify an affine comparison on this whole ray, the program checks that its slope is zero or has the same strict sign as its value at 4096. This certifies every division, endpoint, and branch decision over the infinite range. [Exact classifier](check_bounded_signed_steps.py)

| \(e\) | \(s\) | \(D\) | \(T\) | Primality condition |
|---:|---:|---:|---:|---|
| 4 | 1 | 3 | 1 | \(p=2^{n+1}-5,\ q=2^{n+1}-1\) |
| 4 | 3 | 9 | 2 | \(q=2^{n+2}-9\), with even \(n\) |
| 5 | 4 | 7 | 1 | \(p=5\cdot2^{n-2}-3,\ q=5\cdot2^n-7\) |

For the first row, if \(n+1\) is even, \(2^{n+1}-1\) factors; if \(n+1\) is odd, \(3\mid p\), and the admissible \(p\) exceeds 3. In the second row \(3\mid2^n-10\) forces even \(n\), and \(q=(2^{(n+2)/2}-3)(2^{(n+2)/2}+3)\) with both factors greater than 1 throughout the admissible range. In the third row the endpoints are 7 and 2, and \(d=2^{n-2}-2>7\) holds exactly when \(n\ge6\). Odd \(n\ge6\) makes \(3\mid q\). At \(n=10\) both primes pass trial division. An infinity of pairs on this or some other branch would suffice for the two-prime subfamily of [Erdős 470(ii)](https://www.erdosproblems.com/470). The classification supplies no primality theorem along these exponents.
