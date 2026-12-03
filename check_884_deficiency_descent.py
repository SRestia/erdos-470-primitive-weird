"""Exhaust the deficient extensions of 884 with nonincreasing reduced deficiency."""
from math import gcd, isqrt, prod


def least_factor(n):
    """Return n when it is prime, and its least prime divisor otherwise."""
    if n % 2 == 0:
        return 2
    for divisor in range(3, isqrt(n) + 1, 2):
        if n % divisor == 0:
            return divisor
    return n


def divisor_choices(factors):
    choices = {1}
    for factor in factors:
        choices |= {d * factor for d in choices}
    return sorted(choices)


def check_six_prime_prefixes():
    # Use the same input tuple as the family's independent primality certificate.
    import sys
    from pathlib import Path
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from verify_884_six_prime_population import CORE_PRIMES

    full = (1 << len(CORE_PRIMES)) - 1
    best = {0: 1}
    minima = {}
    ascending = [1]
    for mask in range(1, full + 1):
        subset = [p for i, p in enumerate(CORE_PRIMES) if mask & (1 << i)]
        twice_core = 1768 * prod(subset)
        deficit = twice_core - 1764 * prod(p + 1 for p in subset)
        assert deficit > 0
        numerator = deficit // gcd(twice_core, deficit)
        previous = [best[mask ^ (1 << i)] for i in range(len(CORE_PRIMES))
                    if mask & (1 << i)]
        best[mask] = max(numerator, min(previous))
        size = len(subset)
        minima[size] = min(minima.get(size, numerator), numerator)
        if mask == (1 << size) - 1:
            ascending.append(numerator)
        if mask == full:
            assert deficit == 136 and numerator == 1 and len(str(twice_core // 2)) == 70

    assert [minima[j] for j in range(1, 7)] == [37, 113, 878389, 1, 1065157, 1]
    assert ascending == [1, 79, 113, 878389, 1, 1065157, 1]
    assert best[full] == max(ascending) == 1065157
    print("six-prime minimum numerators by subset size", sorted(minima.items()))
    print("ascending prefix numerators", ascending)
    print("minimum possible largest prefix numerator", best[full])


def main():
    m0 = 884
    sigma0 = 7 * 14 * 18
    initial = (m0, sigma0, (2, 13, 17), frozenset((2, 13, 17)), ())
    stack = [initial]
    layers, leaves, all_steps = {}, [], 0
    deficient_repeats = 0
    total_repeats = 0
    while stack:
        m, sigma, factors, used, path = stack.pop()
        delta = 2*m-sigma
        assert delta > 0
        g = gcd(2*m, delta)
        K = 2*m//g
        assert delta//g == 1 and prod(factors) == K
        assert all(least_factor(f) == f for f in factors)
        layers[len(path)] = layers.get(len(path), 0) + 1
        repeats = []
        for r in sorted(used):
            # Inductively each surviving path has only fresh odd primes after 884.
            a = 2 if r == 2 else 1
            sig_r = (r**(a+1)-1)//(r-1)
            assert m % r**a == 0 and m % r**(a+1) != 0 and sigma % sig_r == 0
            d1 = r*delta - sigma//sig_r
            total_repeats += 1
            if d1 <= 0:
                repeats.append((r, "nondeficient"))
            else:
                D1 = d1//gcd(d1, 2*m*r)
                assert D1 > 1, ("additional repeated-prime branch", m, r, D1)
                deficient_repeats += 1
                repeats.append((r, D1))
        children, excluded = [], []
        for c in divisor_choices(factors):
            p = K + c - 1
            factor = least_factor(p)
            if p in used:
                excluded.append((c, p, "old"))
                continue
            if p == 2 or factor != p:
                excluded.append((c, p, factor))
                continue
            assert gcd(m, p) == 1 and c > 1
            m1 = m*p
            sigma1 = sigma*(p+1)
            delta1 = 2*m1-sigma1
            g1 = gcd(2*m1, delta1)
            assert delta1 == c*delta and delta1 == g1
            assert 2*m1//g1 == K//c*p
            rest = list(factors)
            for f in factors:
                if c % f == 0:
                    rest.remove(f)
                    c //= f
            assert c == 1
            children.append(p)
            stack.append((m1, sigma1, tuple(sorted(rest+[p])), used|{p}, path+(p,)))
            all_steps += 1
        print(f"K={K}, p={children}, exclusions={excluded}, repeat tests={repeats}")
        if not children:
            leaves.append((K,path))
    assert layers == {0:1, 1:3, 2:3, 3:2, 4:1, 5:1}
    assert sorted(K for K, path in leaves) == [883,15877,86936977,4511324161]
    assert all_steps == 10
    print("nodes by depth", sorted(layers.items()))
    print("leaves", sorted(leaves))
    print("repeat tests", total_repeats, "deficient with increased numerator", deficient_repeats)
    assert total_repeats == 57 and deficient_repeats == 18
    check_six_prime_prefixes()


if __name__ == "__main__":
    main()
