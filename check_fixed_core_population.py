"""Count primitive weird extensions using Dusart's explicit bounds and rational arithmetic."""

from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json


@cache
def prime_proof(p):
    factors = proof_data.get(str(p))
    if factors is None:
        assert 2 <= p < 10**13
        assert p == 2 or (p % 2 == 1 and all(p % d for d in range(3, isqrt(p)+1, 2)))
        return
    assert len(set(q for q, _, _ in factors)) == len(factors)
    known = 1
    for q, exponent, witness in factors:
        assert 2 <= q < p and exponent > 0
        prime_proof(q)
        assert pow(witness, p-1, p) == 1
        assert gcd(pow(witness, (p-1)//q, p)-1, p) == 1
        known *= q**exponent
    assert (p-1) % known == 0 and known**2 > p


def log_bounds(x):
    """Return rigorous lower and upper bounds for log(x) with rational endpoints."""
    def ratio_log(z):
        # log((1+z)/(1-z)); here 0 <= z <= 1/3.
        n = 18
        lower = 2 * sum(z ** (2*i+1) / (2*i+1) for i in range(n))
        tail = 2*z**(2*n+1) / ((2*n+1)*(1-z*z))
        return lower, lower + tail

    j = x.bit_length()-1
    unit_low, unit_high = ratio_log(Fraction(1, 3))
    residual_low, residual_high = ratio_log(Fraction(x-2**j, x+2**j))
    # Round outward before cubing, to keep the final fractions short.
    scale = 10**12
    lo = scale * (j*unit_low + residual_low)
    hi = scale * (j*unit_high + residual_high)
    return Fraction(lo.numerator//lo.denominator, scale), Fraction(-(-hi.numerator//hi.denominator), scale)


def pi_expression(x, logarithm, c):
    return x * (1/logarithm + 1/logarithm**2 + c/logarithm**3)


def verify(odd, gap):
    assert len(set(odd)) == len(odd)
    for p in odd:
        assert p >= 3 and p % 2
        prime_proof(p)
    m = 4 * prod(odd)
    ds = [1, 2, 4]
    for p in odd:
        ds += [d*p for d in ds]
    s = sum(ds)
    assert max(ds) == m and s == 7*prod(p+1 for p in odd) and len(ds) == len(set(ds))
    deficit = 2*m-s
    prefix = sum(d for d in ds if d < gap)
    assert deficit > 0 and gap in ds and prefix < gap
    low = max((s-gap)//deficit+1, s//(deficit+1)+1)
    high = (s-prefix-1)//deficit
    assert low <= high and low > max(7, *(p+1 for p in odd))
    assert prefix < s-high*deficit <= s-low*deficit < min(low, gap)
    assert low-1 > 2953652287
    lower = (pi_expression(high, log_bounds(high)[1], 2)
             - pi_expression(low-1, log_bounds(low-1)[0], Fraction(2334, 1000)))
    guaranteed = -(-lower.numerator//lower.denominator)
    print("core", m, "deficiency", deficit, "divisors", len(ds))
    print("inclusive terminal interval", low, high, "digits", len(str(low*m)), len(str(high*m)))
    print("rigorous lower count", guaranteed)
    return guaranteed


if __name__ == "__main__":
    proof_data = json.loads(Path(__file__).with_name("884-two-prime-certificate.json").read_text())["certificates"]
    for extension, target in (
        ([7125691335857], 5*10**19),
        ([7138067819921, 4109702536372253], 18*10**34),
        ([7125691444783, 466073798132661672253], 34*10**38),
    ):
        extra = [617, 1627, 32119, *extension]
        result = verify([13, 17, *extra], 13*prod(extra))
        assert result > target
