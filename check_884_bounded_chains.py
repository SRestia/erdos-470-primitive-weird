"""Bound deficient prime-multiplication chains from 884 with reduced numerator <= 160."""
from collections import Counter, deque
from itertools import product
from math import gcd


def passes_prime_filter(n):
    """Every prime passes. A passing composite only enlarges the upper bound."""
    for prime in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if n % prime == 0:
            return n == prime
    return n > 1 and pow(2, n - 1, n) == 1 and pow(3, n - 1, n) == 1


def denominator_divisors(denominator, factors):
    """Recover all divisors using the known factors of twice the core."""
    remaining = denominator
    divisors = [1]
    for prime, exponent in factors:
        previous = tuple(divisors)
        power = 1
        for _ in range(exponent + int(prime == 2)):
            if remaining % prime:
                break
            remaining //= prime
            power *= prime
            divisors.extend(divisor * power for divisor in previous)
    # A composite symbol admitted by the filter can give inconsistent factors.
    # Unique factorization guarantees this test passes on every genuine path.
    return divisors if remaining == 1 else []


def next_multipliers(numerator, denominator, divisors, factors, bound):
    candidates = set(dict(factors))
    difference = denominator - numerator
    for quotient in range(1, numerator):
        if difference % quotient == 0:
            candidates.add(difference // quotient)
    for divisor, new_numerator in product(divisors, range(1, bound + 1)):
        total = denominator + divisor * new_numerator
        if total % numerator == 0:
            candidates.add(total // numerator - 1)
    return candidates


def bounded_chains(bound):
    initial_factors = ((2, 2), (13, 1), (17, 1))
    queue = deque([(initial_factors, 884, 1764, 0)])
    seen = {initial_factors}
    levels = Counter()
    while queue:
        factors, core, sigma, depth = queue.popleft()
        levels[depth] += 1
        deficit = 2 * core - sigma
        common = gcd(2 * core, deficit)
        numerator, denominator = deficit // common, 2 * core // common
        assert 1 <= numerator <= bound and numerator < denominator
        divisors = denominator_divisors(denominator, factors)
        if not divisors:
            continue
        exponents = dict(factors)
        candidates = next_multipliers(numerator, denominator, divisors, factors, bound)
        for prime in candidates:
            if prime < 2:
                continue
            exponent = exponents.get(prime, 0)
            if not exponent and (gcd(prime, core) != 1 or not passes_prime_filter(prime)):
                continue
            prime_sum = (prime ** (exponent + 1) - 1) // (prime - 1)
            assert sigma % prime_sum == 0
            next_sigma = prime * sigma + sigma // prime_sum
            next_core = prime * core
            next_deficit = 2 * next_core - next_sigma
            if next_deficit <= 0 or next_deficit // gcd(2 * next_core, next_deficit) > bound:
                continue
            next_factors = tuple(sorted((exponents | {prime: exponent + 1}).items()))
            if next_factors not in seen:
                seen.add(next_factors)
                queue.append((next_factors, next_core, next_sigma, depth + 1))
    return [levels[depth] for depth in range(len(levels))]


if __name__ == "__main__":
    for bound, expected in [
        (1, [1, 3, 3, 2, 1, 1]),
        (160, [1, 169, 465, 813, 1391, 1918, 1378, 611, 151, 33, 16, 2, 1]),
    ]:
        levels = bounded_chains(bound)
        print(f"bound {bound}: {sum(levels)} states, maximum depth {len(levels)-1}, layers {levels}")
        assert levels == expected
