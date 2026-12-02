"""
Exhaustive verification and counterexample audit for the OEIS A399993 conjecture.
Author: Shi Hanghang (Zhuhai, China)
"""

import math
from typing import Dict, List, Tuple


def factor(n: int) -> Dict[int, int]:
    f: Dict[int, int] = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def tau_sq(n: int) -> int:
    res = 1
    for e in factor(n).values():
        res *= 2 * e + 1
    return res


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def first_primes(k: int) -> List[int]:
    ps: List[int] = []
    cand = 2
    while len(ps) < k:
        if is_prime(cand):
            ps.append(cand)
        cand += 1
    return ps


PRIMES = first_primes(40)


def min_m_for_D(D: int, forbidden: set) -> int:
    """Exact minimum positive integer m coprime to forbidden primes with tau(m^2) = D."""
    avail = [p for p in PRIMES if p not in forbidden]
    best = None

    def dfs(rem: int, min_f: int, factors: List[int]) -> None:
        nonlocal best
        if rem == 1:
            fs = sorted(factors, reverse=True)
            val = 1
            for f, p in zip(fs, avail):
                val *= p ** ((f - 1) // 2)
            if best is None or val < best:
                best = val
            return
        for f in range(min_f, rem + 1, 2):
            if rem % f == 0:
                dfs(rem // f, f, factors + [f])

    dfs(D, 3, [])
    assert best is not None
    return best


def prime_sum_two_sq(p: int) -> Tuple[int, int]:
    for a in range(1, math.isqrt(p) + 1):
        b2 = p - a * a
        b = math.isqrt(b2)
        if b * b == b2:
            return (a, b)
    raise ValueError(f"Prime {p} is not 1 mod 4")


def mul_g(z1: Tuple[int, int], z2: Tuple[int, int]) -> Tuple[int, int]:
    return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])


def pow_g(z: Tuple[int, int], e: int) -> Tuple[int, int]:
    res = (1, 0)
    for _ in range(e):
        res = mul_g(res, z)
    return res


def ap_solutions_for_y(y: int) -> List[Tuple[int, int]]:
    """
    Return all pairs (x, z) with 0 < x < y < z and x^2 + z^2 = 2*y^2.
    Uses Gaussian integer factorization of y^2 = u^2 + v^2, x = v - u, z = v + u.
    """
    fy = factor(y)
    base = 1
    p1s = []
    for p, e in fy.items():
        if p % 4 == 1:
            p1s.append((p, e, prime_sum_two_sq(p)))
        else:
            base *= p ** e
    if not p1s:
        return []
    cur = [(base, 0)]
    for p, e, (a, b) in p1s:
        pi, pic = (a, b), (a, -b)
        nxt = []
        for k in range(2 * e + 1):
            fac = mul_g(pow_g(pi, k), pow_g(pic, 2 * e - k))
            for z in cur:
                nxt.append(mul_g(z, fac))
        cur = nxt
    sols = set()
    for u, v in cur:
        u, v = abs(u), abs(v)
        if u > v:
            u, v = v, u
        if 0 < u < v:
            x, z = v - u, v + u
            if x * x + z * z == 2 * y * y:
                sols.add((x, z))
    return sorted(sols)


def gen_y_for_D(D_target: int, limit: int) -> List[int]:
    """Generate all positive integers y <= limit with tau(y^2) = D_target."""
    pats = set()

    def dfs_f(rem: int, min_f: int, cur: List[int]) -> None:
        if rem == 1:
            pats.add(tuple(sorted(((f - 1) // 2 for f in cur), reverse=True)))
            return
        for f in range(min_f, rem + 1, 2):
            if rem % f == 0:
                dfs_f(rem // f, f, cur + [f])

    dfs_f(D_target, 3, [])
    ys = set()
    for pat in sorted(pats):
        def bt(idx: int, used: set, prod: int, last_p_idx: int) -> None:
            if idx == len(pat):
                ys.add(prod)
                return
            e = pat[idx]
            start_p = last_p_idx if (idx > 0 and pat[idx] == pat[idx - 1]) else 0
            for p_idx in range(start_p, len(PRIMES)):
                p = PRIMES[p_idx]
                if p in used:
                    continue
                if p ** e > limit // prod:
                    break
                used.add(p)
                bt(idx + 1, used, prod * (p ** e), p_idx + 1)
                used.remove(p)

        bt(0, set(), 1, 0)
    return sorted(ys)


def verify_concrete_n284() -> None:
    print("=== 1. Concrete Counterexample at n = 284 ===")
    n = 284
    m_prime = (2 ** 3) * 3 * 5 * 11 * 13
    assert m_prime == 17160
    x, y, z = 7 * m_prime, 17 * m_prime, 23 * m_prime
    assert (x, y, z) == (120120, 291720, 394680)
    assert 0 < x < y < z
    assert x * x + z * z == 2 * y * y
    assert tau_sq(x) == 6 * n - 3 == 1701
    assert tau_sq(y) == 6 * n - 3 == 1701
    assert tau_sq(z) == 6 * n - 3 == 1701

    m0 = min_m_for_D(2 * n - 1, {7, 13, 17})
    assert m0 == (2 ** 4) * (3 ** 3) * 5 * 11 == 23760
    y_conj = 13 * m0
    assert y_conj == 308880
    assert y * y == 85100558400 < 95406854400 == y_conj * y_conj

    # Exhaustive check over all y <= 291720 with tau(y^2) = 1701
    ys = gen_y_for_D(1701, y)
    hits = []
    for cand_y in ys:
        for cand_x, cand_z in ap_solutions_for_y(cand_y):
            if tau_sq(cand_x) == 1701 and tau_sq(cand_z) == 1701:
                hits.append((cand_x, cand_y, cand_z))
    assert hits == [(120120, 291720, 394680)], f"Unexpected hits: {hits}"
    print(f"Verified a(284) = {y}^2 = {y*y} < {y_conj}^2 = {y_conj*y_conj} (unique up to y={y}).")


def verify_least_counterexample() -> None:
    print("\n=== 2. Exhaustive Check for All 1 <= n <= 284 ===")
    counterexamples = []
    for n in range(1, 285):
        D = 2 * n - 1
        m0 = min_m_for_D(D, {7, 13, 17})
        yc = 13 * m0
        ys = gen_y_for_D(3 * D, yc - 1)
        for cand_y in ys:
            for cand_x, cand_z in ap_solutions_for_y(cand_y):
                if tau_sq(cand_x) == 3 * D and tau_sq(cand_z) == 3 * D:
                    counterexamples.append((n, D, yc, cand_y, cand_x, cand_z))
                    break
            if counterexamples and counterexamples[-1][0] == n:
                break
    assert len(counterexamples) == 1 and counterexamples[0][0] == 284, (
        f"Unexpected counterexamples in 1..284: {counterexamples}"
    )
    print("Confirmed: n = 284 is the EXACT smallest counterexample (checked all 1 <= n <= 284).")


def verify_infinite_family() -> None:
    print("\n=== 3. Infinite Family n(p) = (81*p + 1)/2 for Primes p >= 7 ===")
    test_primes = [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    for p in test_primes:
        assert is_prime(p) and p >= 7
        k = (p - 1) // 2
        n = (81 * p + 1) // 2
        assert 2 * n - 1 == 81 * p
        assert 6 * n - 3 == 243 * p

        m_prime = (2 ** k) * 3 * 5 * 11 * 13
        x, y, z = 7 * m_prime, 17 * m_prime, 23 * m_prime
        assert 0 < x < y < z
        assert x * x + z * z == 2 * y * y
        assert tau_sq(x) == 243 * p and tau_sq(y) == 243 * p and tau_sq(z) == 243 * p

        m0 = min_m_for_D(81 * p, {7, 13, 17})
        expected_m0 = 23760 if p == 7 else 3135 * (2 ** k)
        assert m0 == expected_m0, f"p={p}: m0={m0} != {expected_m0}"
        assert y < 13 * m0
        assert 2970 * (2 ** k) <= m0
        print(f"  p={p:2d}, n={n:4d}: y = 36465*2^{k} < 13*m0 = {13*m0} (m0={m0}, ratio={y/(13*m0):.6f})")


if __name__ == "__main__":
    verify_concrete_n284()
    verify_least_counterexample()
    verify_infinite_family()
    print("\nALL PYTHON VERIFICATIONS PASSED.")
