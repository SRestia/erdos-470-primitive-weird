"""Exact signed-step classification for 2^k p q with 1 <= |e| <= 5."""
from math import isqrt

D0 = 4096
N0 = 16


def prime(n):
    return n >= 2 and all(n % a for a in range(2, isqrt(n) + 1))


def permitted_D(s, e):
    h = abs(e)
    return range(-h, 2 * (s + 1) * (s + h))


def sign(x):
    return (x > 0) - (x < 0)


def stable_sign(f):
    """Certify the exact sign of the affine line on every integer d >= D0."""
    start, slope = f(D0), f(D0 + 1) - f(D0)
    assert slope == f(D0 + 2) - f(D0 + 1)
    assert slope == 0 or sign(start) == sign(slope), (start, slope)
    return sign(start)


def residues(s):
    # The recurrence enumerates its entire eventual cycle, including its first term.
    r = pow(2, N0, 2 * s)
    seen = set()
    while r not in seen:
        seen.add(r)
        r = 2 * r % (2 * s)
    return seen


def ray(s, e, D):
    H = s + 1
    M = lambda d: s * d + D
    p = lambda d: H * d + D
    q = lambda d: s * p(d) + e
    A = lambda d: (s + H * D - e) * d + D * (D + 1)
    if (stable_sign(lambda d: M(d) - d) <= 0 or
        stable_sign(lambda d: q(d) - 2 * M(d)) <= 0 or
        stable_sign(lambda d: A(d) - q(d)) < 0):
        return None
    T = A(D0) // q(D0)
    assert stable_sign(lambda d: A(d) - T * q(d)) >= 0
    assert stable_sign(lambda d: (T + 1) * q(d) - A(d)) > 0
    u0 = (-D0 * e) % p(D0)
    b = (D0 * e + u0) // p(D0)
    u = lambda d: b * p(d) - e * d
    assert stable_sign(u) >= 0 and stable_sign(lambda d: p(d) - u(d)) > 0
    for shift in (0, -e * T):
        if (stable_sign(lambda d: u(d) + shift) <= 0 or
            stable_sign(lambda d: d - u(d) - shift) <= 0):
            return None
    return e, s, D, T


def small_case(n, s, e, D):
    M = 2**n - 1
    if (M - D) % (2 * s):
        return None
    d = (M - D) // s
    p = M + d
    q = s * p + e
    if d < 2 or d >= M or q <= 2 * M or 2 * abs(e) >= p:
        return None
    A = M * (p + 1) - d * q
    if A < q:
        return None
    T = A // q
    u = -d * q % p
    # Check against the original test, including all intermediate residues.
    raw = all(0 < (-x * q) % p < d for x in range(d, d + T + 1))
    signed = 0 < min(u, u - e * T) and max(u, u - e * T) < d
    assert raw == signed
    if signed:
        return n, e, s, D, T, p, q


def check_coprime_family():
    from math import gcd

    for n, Y in [(20, 20), (24, 50), (30, 200)]:
        M = 2**n - 1
        assert M >= 64 * (Y + 2)**3
        count = 0
        for h in range(2, Y + 1, 2):
            for D in range(h // 2 + 1, h):
                if D % 2 == 0:
                    continue
                p = 2*M - D
                q = p + h
                d = M - D
                A = M*(p + 1) - d*q
                T = A // q
                assert T == D - h//2
                assert [(-x*q) % p for x in (d, d + T)] == [h*D//2, h*(h-D)//2]
                assert all(0 < (-x*q) % p < d for x in range(d, d + T + 1))
                count += gcd(p, q) == 1
        print(f"M=2^{n}-1, Y={Y}: {count} coprime pairs on the slope-one branch")


def main():
    rays, small = set(), []
    for h in range(1, 6):
        for e in (-h, h):
            for s in range(1, h + 2):
                if (s + e) % 2 != 1:
                    continue
                for D in permitted_D(s, e):
                    for n in range(2, N0):
                        row = small_case(n, s, e, D)
                        if row:
                            small.append(row)
                    if (D + 1) % (2 * s) not in residues(s):
                        continue
                    assert (2**N0 - 1 - D) // s >= D0
                    result = ray(s, e, D)
                    if result:
                        rays.add(result)
    assert rays == {(4, 1, 3, 1), (4, 3, 9, 2), (5, 4, 7, 1)}, rays
    prime_rows = [row for row in small if prime(row[-2]) and prime(row[-1])]
    print("Eventual (e,s,D,T):", sorted(rays))
    print("Small distinct (e,s,D,T):", sorted({x[1:5] for x in small}))
    print("Small genuine (n,e,s,D,T,p,q):", prime_rows)
    assert all(r[1:5] in rays for r in small)
    assert prime_rows == [(10, 5, 4, 7, 1, 1277, 5113)]
    check_coprime_family()


if __name__ == "__main__":
    main()
