# A single local prime-gap estimate sufficient for Erdős 470(ii)

Put \(M=2^{k+1}-1\), \(U=M^{567/1000}\), \(H=M/U\), and \(I_k=[2M+U/2,2M+3U]\). The following open sublemma would suffice:
\[
 \sum_{\substack{[p_j,p_{j+1}]\subset I_k\\
                  p_{j+1}-p_j\ge 10^{-7}H}} (p_{j+1}-p_j)
       <10^{-13} U
 \quad\text{for infinitely many }k.                            \tag{*}
\]
This asks for one one-sided interval at each successful dyadic scale. The constants here extract an explicit local corollary of the existing curved-window argument. The estimate (*) itself is unproved. [Curved-window theorem](wide-phase-prime-pairs.md)

Take \(p=2M-u\) with \(U\le u\le2U\), and
\[
 X=\frac{u^2}{M-u}\pmod 2,\qquad
 F(2M-u)=M+\frac{M^2}{M-u}.
\]
Write the phase in \([0,2)\). Take \(\delta=10^{-5}\) and keep \(\delta\le X\le 3/2-\delta\). Guth–Maynard gives the prime number theorem on the whole input interval because \(567/1000>17/30\). The proportion of eligible prime inputs, relative to \(U/\log(2M)\), has lower limit at least
\[
  1-\frac{2.0001(1/4+\delta)}{\eta(0.4329)}
  > 0.0004,\qquad
  \eta(\theta)=(223\theta-26)/141 .
\]
Here \(193/446<0.4329<0.433\) as required for Iwaniec's upper bound in the discarded phase components. Thus at least \(10^{-4}U/\log M\) genuine prime inputs remain for all sufficiently large \(k\). [Guth–Maynard, Corollary 1.3](https://doi.org/10.4007/annals.2026.203.2.6) · [Iwaniec, Theorem 14](https://www.jstage.jst.go.jp/article/jmath1948/34/1/34_1_95/_pdf)

For each such prime, vary \(z\) through the middle third of
\[
 \max(0,2X-2)<z<\min(1,2X/3)
\]
and take \(q=F(p)-z M/u\). Before taking the middle third the interval has length at least \(2\delta/3\), so the resulting candidate interval in \(q\) has length at least \(\delta H/9>10^{-7}H\). The curved-window inequalities show that **every prime \(q\) in this interval** gives a primitive weird \(2^kpq\). The fixed trimming gives uniform strict margins.

If all candidates fail, each interval lies inside a consecutive prime gap of length \(g\ge10^{-7}H\). Here \(F(p)=2M+(1+o(1))u\), and \(q\) differs from \(F(p)\) by at most \(H\). Each such gap lies entirely in \(I_k\), since the short-interval prime number theorem at any fixed exponent between \(17/30\) and \(567/1000\) gives \(g=o(U)\) locally. The preimage for any one gap has length at most \(g+H\): the derivative of \(F(2M-u)\) in \(u\) is at least one. An interval of this length contains at most \(10^8g/\log M\) prime inputs for sufficiently large \(k\), by Brun–Titchmarsh with modulus one; indeed \(g+H\le(1+10^7)g\) and \(\log(g+H)\ge(0.433-o(1))\log M\). Summing over all the gaps used gives a total length at least \(10^{-12}U\), contradicting (*). Distinct successful dyadic exponents give distinct integers.

Järviniemi proves a global upper bound \(O_\epsilon(X^{0.63+\epsilon})\) for the first moment of gaps of size at least \(X^{0.45}\), and \(O_\epsilon(X^{0.57+\epsilon})\) at the square-root threshold. Here the required cut is \(10^{-7}M^{0.433}\), the local comparison is \(M^{0.567}\), and the center is prescribed. Those global estimates do not supply (*). [Järviniemi, Theorems 1.1–1.2](https://arxiv.org/abs/2212.10965)
