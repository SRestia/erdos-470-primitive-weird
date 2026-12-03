"""Exclude odd cubes with two odd prime divisors and v_2(n) <= 19."""

from collections import Counter
from math import isqrt


def prime_table(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p, prime in enumerate(flags) if prime]


def sigma_power(p, a):
    return (p ** (a + 1) - 1) // (p - 1)


def last_abundant_q(M, p, a, b, upper):
    # Return p if no q > p works. The finite geometric ratio for q^b
    # decreases strictly with q. The common upper endpoint is deficient.
    total = M * sigma_power(p, a)
    double_n = (M + 1) * p**a
    low = p
    while upper - low > 1:
        mid = (low + upper) // 2
        if total * sigma_power(mid, b) > double_n * mid**b:
            low = mid
        else:
            upper = mid
    return low


def binary_blocks(target, p, a, M):
    # The digit c is the sum of the binary weights chosen from a block.
    digits = []
    for _ in range(a + 1):
        target, c = divmod(target, p)
        if c > M:
            return None
        digits.append(c)
    return digits if target == 0 else None


def representation(excess, M, p, q, a, b):
    secondary = [None, p * q]
    if b >= 2:
        secondary.append(q * q)
    for w in secondary:
        choices = range(1, min(M, excess // w) + 1) if w else [0]
        for u in choices:
            leftover = excess - u * (w or 0)
            for v in range(min(M, leftover // q) + 1):
                digits = binary_blocks(leftover - v * q, p, a, M)
                if digits is not None:
                    blocks = {p**i: c for i, c in enumerate(digits)}
                    blocks[q] = v
                    if w:
                        blocks[w] = u
                    return blocks
    return None


def check():
    primes = prime_table(2**21)
    patterns = [(3, 1), (3, 2), (2, 3)]
    all_counts = Counter()
    for k in range(1, 20):
        M = 2 ** (k + 1) - 1
        counts = Counter()
        for p in primes:
            if p <= M:
                continue
            if p >= 2 * (M + 1):
                break
            upper = (M + 1) * (p - 1) // (p - M - 1) + 1
            if upper <= p + 1:
                continue
            cuts = {(a, b): last_abundant_q(M, p, a, b, upper)
                    for a, b in [(3, 2), (2, 3), (2, 2), (3, 1), (1, 3), (2, 1)]}
            for a, b in patterns:
                lower = max(cuts[a - 1, b], cuts[a, b - 1] if b > 1 else p)
                for q in range((lower + 1) | 1, cuts[a, b] + 1, 2):
                    def excess(i, j):
                        return M * sigma_power(p, i) * sigma_power(q, j) - (M + 1) * p**i * q**j

                    target = excess(a, b)
                    if target <= 0 or excess(a - 1, b) >= 0 or excess(a, b - 1) >= 0:
                        continue
                    cert = representation(target, M, p, q, a, b)
                    if cert is None:
                        # Every prime divisor of a composite q <= p^2 occurs in
                        # the table. Only a surviving prime q can be a counterexample.
                        assert any(q % d == 0 for d in primes if d <= isqrt(q)), (k, p, q, a, b)
                        continue
                    allowed = {p**i * q**j for i in range(a + 1) for j in range(b + 1)}
                    assert all(w in allowed and 0 <= c <= M for w, c in cert.items())
                    assert sum(w * c for w, c in cert.items()) == target
                    # The largest selected binary bit in every used column
                    # must still give a proper divisor.
                    n = 2**k * p**a * q**b
                    assert all(w * 2 ** (c.bit_length() - 1) < n for w, c in cert.items() if c)
                    counts[a, b] += 1
        all_counts.update(counts)
        print(k, *(counts[pattern] for pattern in patterns), flush=True)
    print("Totals (3,1), (3,2), (2,3):", *(all_counts[pattern] for pattern in patterns))


if __name__ == "__main__":
    check()
