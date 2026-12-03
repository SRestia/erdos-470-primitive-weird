"""Enumerate all squarefree 884-cores with at most four appended primes.

Run with Python 3 and python-flint. All bounds use integers. FLINT proves
primality of the factors and of any reported appended primes.
"""

from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod

from flint import fmpz


LIMIT = 39
MULTIPRIME_TARGETS = tuple(t for t in range(2, LIMIT + 1, 4) if gcd(t, 441) == 1)


@lru_cache(maxsize=100_000)
def proven_prime(number):
    return bool(fmpz(number).is_prime())


def last_possible_smallest(deficit, sigma_term, count):
    def too_large(candidate):
        power = candidate**count
        return deficit * power > sigma_term * ((candidate + 1)**count - power) + LIMIT

    low, high = 1, 2
    while not too_large(high):
        low, high = high, 2 * high
    while high - low > 1:
        middle = (high + low) // 2
        if too_large(middle):
            high = middle
        else:
            low = middle
    return low


def certified_divisors(value):
    factors = [(int(p), int(e)) for p, e in fmpz(value).factor()]
    assert prod(p**e for p, e in factors) == value
    assert all(e >= 1 and proven_prime(p) for p, e in factors)
    divisors = [1]
    for p, e in factors:
        divisors = [d * p**i for d in divisors for i in range(e + 1)]
    return divisors


def last_two(prefix, deficit, sigma_term, targets):
    g = gcd(deficit, sigma_term)
    a, b = deficit // g, sigma_term // g
    lower = prefix[-1] if prefix else 68
    for target in targets:
        if target % g:
            continue
        product = b * (b + a) + a * (target // g)
        for left in certified_divisors(product):
            if left >= isqrt(product) + 1:
                continue
            right = product // left
            if (left + b) % a or (right + b) % a:
                continue
            p, q = (left + b) // a, (right + b) // a
            if lower < p < q and proven_prime(p) and proven_prime(q):
                yield prefix + (p, q), target


def search(count):
    if count == 0:
        yield (), 1
        return
    if count == 1:
        for p in range(442, 442 + LIMIT):
            if proven_prime(p):
                yield (p,), p - 441
        return

    def extend(prefix, deficit, sigma_term, remaining):
        if remaining == 2:
            yield from last_two(prefix, deficit, sigma_term, MULTIPRIME_TARGETS)
            return
        lower = max(prefix[-1] if prefix else 68, sigma_term // deficit)
        upper = last_possible_smallest(deficit, sigma_term, remaining)
        for p in range(lower + 1 + (lower % 2), upper + 1, 2):
            if proven_prime(p):
                yield from extend(prefix + (p,), deficit * p - sigma_term,
                                  sigma_term * (p + 1), remaining - 1)

    yield from extend((), 1, 441, count)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all factor checks are enabled.")
    for count in range(5):
        hits = sorted(search(count))
        assert len(hits) == (1, 7, 4, 3, 4)[count]
        assert len(set(hits)) == len(hits)
        for primes, target in hits:
            assert target == 442 * prod(primes) - 441 * prod(p + 1 for p in primes)
            assert all(proven_prime(p) and p > 68 for p in primes)
            assert tuple(sorted(set(primes))) == primes
            print(f"{target:2d}  " + " ".join(str(p) for p in primes))
        print(f"r={count} count={len(hits)} targets={dict(sorted(Counter(t for _, t in hits).items()))}", flush=True)
    seed = (599, 1699, 124853, 1880509)
    sigma_term = 441 * prod(p + 1 for p in seed)
    deficit = 442 * prod(seed) - sigma_term
    extensions = list(last_two(seed, deficit, sigma_term, MULTIPRIME_TARGETS))
    assert len(extensions) == 1
    print("Two-prime continuation of", seed, "gives", extensions[0])


if __name__ == "__main__":
    main()
