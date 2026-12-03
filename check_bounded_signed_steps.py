"""Check the signed-step classification, locally admissible families and gap examples."""
from functools import cache
from math import gcd, isqrt, lcm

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


def check_fixed_step():
    for n in range(5, 33):
        d = 2**(n - 1)
        p, q = 3*d - 1, 6*d - 11
        assert small_case(n, 2, -9, -1) == (n, -9, 2, -1, 1, p, q)
        assert [(-j*q) % p for j in (d, d + 1)] == [3, 12]
        assert gcd(p, q) == 1

    for n, p, q in [(7, 191, 373), (8, 383, 757)]:
        assert prime(p) and prime(q)
        N = 2**(n - 1)*p*q
        proper = [2**i*t for i in range(n) for t in (1, p, q, p*q) if 2**i*t < N]
        A = sum(proper) - N
        assert A == 8*2**(n - 1)
        sums = 1
        mask = (1 << (A + 1)) - 1
        for x in proper:
            if x <= A:
                sums |= (sums << x) & mask
        assert (sums >> A) == 0
        for v in (N//2, N//p, N//q):
            assert sum(x for x in proper if x < v and v % x == 0) < v
    print("Step 9: original residues for exponents 5..32 and direct divisor sums at 7, 8 passed")


def check_dyadic_shifts():
    left, right = (5, 7, 11), (2, 4)
    for a in left:
        assert (2**a + 1) % 9 in (3, 6)
        D = 2**a - 1
        for b in right:
            assert (2**b - 1) % 9 in (3, 6)
            h = 2**a + 2**b
            for n in (2*a + 5, 2*a + 8):
                p, q = 2**(n + 1) - (2**a + 1), 2**(n + 1) + (2**b - 1)
                T = D - h//2
                assert small_case(n, 1, h, D) == (n, h, 1, D, T, p, q)
                d = 2**n - 1 - D
                assert [(-j*q) % p for j in (d, d + T)] == [h*D//2, h*(h-D)//2]

    # This period handles division by 3 in the step-4 comparison as well.
    primes = [r for r in range(3, 128) if prime(r)]
    period = lcm(6, *(r-1 for r in primes))
    for r in primes:
        assert (3*pow(2, period-1, r)-1) % r and (3*pow(2, period, r)-11) % r
        assert all((pow(2, period, r) - (2**a+1)) % r for a in left)
        assert all((pow(2, period, r) + (2**b-1)) % r for b in right)
        assert (pow(2, period, 3*r) - 13) % (3*r) == (-12) % (3*r)
        assert (pow(2, period, r) - 9) % r == (-8) % r
    print("Two-sided shift endpoints, modulus 9 and finite-sieve residues passed")


def check_composite_blocks():
    for Y, J in [(2, 3), (4, 2)]:
        m = (16*(Y+2)-1).bit_length()
        B = 4*(Y+2)*2**(m+J)
        period = lcm(*range(1, B+1))
        count = 0
        for j in range(m, m+J):
            @cache
            def shifted_power(modulus):
                return pow(2, j+period, modulus)

            for s in range(1, Y+2):
                H = s+1
                for D in range(-4*H*(Y+1), 4*H*(Y+1)+1):
                    if (shifted_power(2*s)-1-D) % (2*s):
                        continue
                    assert (2**j-1-D) % (2*s) == 0
                    p = (H*(2**j-1)-D)//s
                    assert 1 < p and p % 2 and s*p < B
                    assert (H*(shifted_power(s*p)-1)-D) % (s*p) == 0
                    for e in range(-Y, Y+1):
                        if e == 0 or (s+e) % 2 == 0:
                            continue
                        q = s*p+e
                        assert 1 < q < B and q % 2
                        assert (H*(shifted_power(q)-1)-D+e) % q == 0
                        count += 1
        assert count > 0
        print(f"Composite blocks: Y={Y}, J={J}, checked {count} integral odd coordinate pairs")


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
    check_fixed_step()
    check_dyadic_shifts()
    check_composite_blocks()


if __name__ == "__main__":
    main()
