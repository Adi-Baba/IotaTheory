"""Exact finite checks for Paper 9. Run with python3 -B verify_paper9.py.

No numerical evidence here establishes a limit or verifies Tao's theorem.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod

from verify_arithmetic_step import liouville_table


def v2(n):
    return (n & -n).bit_length() - 1


def formal_sign(bases, h):
    """Return the product of contents, or None if primitive pairing fails."""
    counts = Counter()
    contents = 1
    for a, b in bases:
        for offset in (b, b + h):
            d = gcd(a, offset)
            counts[a // d, offset // d] += 1
            contents *= d
    if any(multiplicity % 2 for multiplicity in counts.values()):
        return None
    assert isqrt(contents) ** 2 == contents
    return contents


def check_sign():
    # Include coincident shifted forms and a primitive repeated at different contents.
    pool = [(a, b) for a in range(1, 4) for b in range(5)]
    cases = Counter()
    for h in (1, 2, 3, 4):
        for size in (1, 2, 3, 4, 5):
            for bases in combinations(pool, size):
                cases[formal_sign(bases, h) is not None] += 1
        for a, b in pool:
            ladder = [(a, b), (2 * a, 2 * b), (2 * a, 2 * b + h)]
            assert formal_sign(ladder, h) is not None
            assert formal_sign(ladder + [(a, b)], h) is None
    for u in range(1, 50, 2):
        bases = [(70, 7 * u), (120, 12 * u), (168, 28 * u)]
        assert formal_sign(bases, 8 * u) is not None
    assert cases[False] and cases[True]
    print(f"Formal signs passed for {sum(cases.values())} subsets plus two affine families.")


def density(t):
    correction = Fraction(1, 5) if t % 2 else Fraction(2, 15)
    return Fraction(1, 5) + correction / 4**t


def price_table(t):
    """Scale all prices by 3d. The index 0 represents multiples of d."""
    d = 1 << t
    prices = []
    for n in range(1, d + 1):
        i = v2(n)
        price = d - (-1)**i * (d >> i)
        prices.append(max(d, price) if i == t else price)
    assert Fraction(sum(prices), 3 * d * d) == density(t)
    return [prices[-1]] + prices[:-1]


def check_ladder(N, h, prices):
    t = v2(h)
    d = 1 << t
    u = h // d
    scale = 3 * d
    seen = bytearray(N + 1)
    count = 0

    def select(n):
        nonlocal count
        x, y = 2 * n, 2 * n + h
        assert 0 < n < x < y <= N
        assert not (seen[n] or seen[x] or seen[y])
        assert prices[n % d] + prices[x % d] + prices[y % d] == scale
        seen[n] = seen[x] = seen[y] = 1
        count += 1

    if t % 2:
        for n in range(d // 2, (N - h) // 2 + 1, d):
            select(n)
        boundary = 2 * u
    else:
        m = N // d
        while m >= u + 2:
            k = (m - u) // 2
            j = k // 2
            for r in range(j + 1, k + 1):
                select(d * r)
            m = j
        boundary = (u + 1) * (1 + (N.bit_length() - 1) // 2)
    assert sum(1 - seen[n] for n in range(d, N + 1, d)) <= boundary

    # Scanning in increasing order interleaves the residue-class runs.
    for i in range(t - 1, 0, -1):
        step = 1 << (i + 1)
        for x in range(1 << i, N - h + 1, step):
            if not seen[x] and not seen[x + h]:
                select(x // 2)
        assert sum(1 - seen[x] for x in range(1 << i, N + 1, step)) <= h // (1 << i)

    assert sum(seen) == 3 * count
    Y = sum(prices[n % d] for n in range(1, N + 1))
    assert 0 <= Y - count * scale <= scale * (h + boundary) // 2
    assert abs(Fraction(Y, scale) - density(t) * N) <= Fraction(d, 2)
    assert count >= N * density(t) - Fraction(d + h + boundary, 2)


def check_ladders():
    tables = {t: price_table(t) for t in range(13)}
    tests = 0
    for t, prices in tables.items():
        d = 1 << t
        for n in range(1, d + 1):
            assert prices[n % d] + 2 * prices[2 * n % d] >= 3 * d
        for u in (1, 3, 5):
            check_ladder(131073, d * u, prices)
            tests += 1
    for h in range(1, 66):
        for N in (*range(1, 129), h + 1, h + 2, 4 * h - 1, 4 * h, 4 * h + 1, 20480):
            check_ladder(N, h, tables[v2(h)])
            tests += 1
    print(f"Ladder prices, disjointness and finite bounds passed for {tests} cutoffs and shifts.")


def periodic_weight(j, period):
    """The four-term convolution weights of (6) in twelfths."""
    r = j % period
    if period % 4 == 3:
        return 0 if r % 4 == 0 else 4
    return 6 if r % 4 == 1 else 2


def mixed_weight(N, u):
    """Build final triple weights, then independently sum their loads. Units are 1/12."""
    h = 8 * u
    assert u % 2 == 1 and N >= 7 * h
    upper = (N - h) // 2
    ladders = bytearray(upper + 1)
    for n in range(1, upper + 1):
        if n % 2:
            ladders[n] = 6
        elif n % 8 == 4:
            ladders[n] = 12

    def band(Y):
        if 7 * Y <= 4 * N:
            return 0
        if 7 * Y <= 5 * N - 7 * h:
            return 1
        if 5 * Y <= 4 * N + 7 * h:
            return 2
        return 3

    def increment(Y):
        phase = band(Y)
        if phase != band(Y + 3 * h):
            return 0
        if phase in (0, 2):
            return 3
        target, modulus = (12 * u, 120) if phase == 1 else (28 * u, 168)
        period = modulus // gcd(h, modulus)
        # Find the distance from a marked position without assuming h is invertible.
        for j in range(period):
            if (Y - j * h - target) % modulus == 0:
                return periodic_weight(j, period)
        return 3

    G = 0
    for Y in range(4, N - 3 * h + 1, 8):
        if 2 * Y <= N:
            continue
        w = increment(Y)
        a = Y // 4
        assert w <= ladders[a] <= 6
        ladders[a] -= w
        ladders[2 * a] += w
        ladders[2 * a + h] += w
        G += w

    loads = bytearray(N + 1)
    for n, w in enumerate(ladders):
        if w:
            assert 0 < n < 2 * n < 2 * n + h <= N
            loads[n] += w
            loads[2 * n] += w
            loads[2 * n + h] += w
    E = 0
    for m in range(u % 10, (5 * N - 7 * h) // 84 + 1, 10):
        if 21 * m <= N:
            continue
        z, rem = divmod(7 * (12 * m + h), 5)
        x, y = 7 * m, 12 * m
        assert not rem and 0 < x < y < z <= N
        assert band(y) == 1 and band(z) == 3
        product = prod(i * (i + h) for i in (x, y, z))
        assert isqrt(product) ** 2 == product
        for i in (x, y, z):
            loads[i] += 4
        E += 1

    assert abs(840 * E - N + 7 * h) <= 840
    assert max(loads) <= 12
    total = sum(ladders) + 4 * E
    assert sum(loads) == 3 * total
    slots = sum(2 * Y > N for Y in range(4, N + 1, 8))
    assert 0 <= 12 * slots - 8 * E - 4 * G <= 36 * h
    weight = Fraction(total, 12)
    assert weight >= (density(3) + Fraction(1, 5040)) * N - h - 2
    return E, weight


def check_mixed():
    for period in range(1, 100, 2):
        for j in range(period):
            value = sum(periodic_weight(j - i, period) for i in range(4))
            assert value == (8 if j == 0 else 12)
    tests = 0
    for u in (1, 3, 5, 7, 9, 11, 15, 21, 35, 105):
        h = 8 * u
        for N in (7 * h, 7 * h + 1, 7 * h + 193, 103 * h + 7, 160_009):
            mixed_weight(N, u)
            tests += 1
    for N in range(56, 2049):
        mixed_weight(N, 1)
        tests += 1
    E, W = mixed_weight(2_016_000, 1)
    assert E == 2400 and W == 409896
    assert W - density(3) * 2_016_000 == 396
    print(f"Mixed loads passed for {tests + 1} cases. At N=2016000 and h=8, W={W}.")


def check_transfer(values):
    # (9): compare the exact step-function integral with its jump expansion.
    for q in (1, 2, 3, 7, 31):
        for U, V in ((1, 2), (1, 75), (q, 5 * q), (17, 104), (71, 199)):
            def S(n):
                return sum(values[1:n // q + 1])

            integral = sum(Fraction(S(n), n * (n + 1)) for n in range(U, V))
            jumps = sum(Fraction(values[i], q * i) for i in range(U // q + 1, V // q + 1))
            assert integral == jumps + Fraction(S(U), U) - Fraction(S(V), V)
            discrete = sum(Fraction(S(n), n * n) for n in range(U + 1, V + 1))
            assert abs(discrete - jumps) <= 5
    print("Harmonic transfer, endpoints and integer rounding passed.")


def check_affine(values, primes):
    tests = 0
    for a, b, c, d in ((1, 0, 1, 1), (1, 0, 1, 6), (2, 1, 3, 1), (3, 2, 5, 2),
                       (4, 6, 3, 1), (6, 0, 5, 2), (5, 2, 1, 7)):
        assert a * d != b * c
        for residue in range(a):
            selected = [p for p in primes if p > b and gcd(p, a) == 1 and p % a == residue][:4]
            if not selected:
                continue
            k = len(selected)
            sigma = sum(Fraction(1, p) for p in selected)
            r, = [i for i in range(1, a + 1) if all((p * i - b) % a == 0 for p in selected)]
            offsets = {p: (p * r - b) // a for p in selected}
            assert all(1 <= offsets[p] <= p for p in selected)

            def form(p, j):
                return c * (p * j + offsets[p]) + d

            for p, q in combinations(selected, 2):
                det = c * p * form(q, 0) - c * q * form(p, 0)
                assert det * a == c * (p - q) * (a * d - b * c) != 0
            for N in (1, 2, 9, 23, 59, 100, 251, 509):
                counts = [sum((a * n + b) % p == 0 for p in selected) for n in range(1, N + 1)]
                signs = [values[a * n + b] * values[c * n + d] for n in range(1, N + 1)]
                J = sum(x * y for x, y in zip(counts, signs))
                variance = sum((x - sigma)**2 for x in counts)
                assert variance <= N * sigma + k**2 + 2 * k * sigma
                assert (sigma * sum(signs) - J)**2 <= N * variance

                rows = []
                for j in range(N):
                    group = [p for p in selected if p * j + offsets[p] <= N]
                    for p in group:
                        assert a * (p * j + offsets[p]) + b == p * (a * j + r)
                    rows.append(sum(values[form(p, j)] for p in group))
                assert J == -sum(values[a * j + r] * row for j, row in enumerate(rows))
                energy = sum(row**2 for row in rows)
                assert J**2 <= N * energy
                actual_cross = 0
                raw_cross = 0
                for p, q in combinations(selected, 2):
                    actual = sum(values[form(p, j)] * values[form(q, j)] for j in range(N)
                                 if max(p * j + offsets[p], q * j + offsets[q]) <= N)
                    raw = sum(values[form(p, j)] * values[form(q, j)] for j in range(1, N // q + 1))
                    assert abs(actual - raw) <= 2
                    actual_cross += actual
                    raw_cross += raw
                assert energy == sum(counts) + 2 * actual_cross
                assert abs(energy - N * sigma - 2 * raw_cross) <= k + 2 * k * (k - 1)
                tests += 1
    print(f"Affine residue alignment, variance, determinant and signed energy passed for {tests} cases.")


def check_drift(values, primes):
    cases = 0
    selections = 0
    for h in (1, 2, 3, 6, 8, 15, 24, 31):
        blocks = [[p for p in primes if a <= p < 2 * a and h % p] for a in (2, 4, 8, 16)]
        selected = [p for block in blocks for p in block]
        sigma = sum(Fraction(1, p) for p in selected)
        for N in (1, 2, 7, 17, 32, 53, 64, 111, 247, 512):
            def psi(n):
                return -1 if n <= N else 1

            def corr(n, shift):
                return values[n] * values[n + shift]

            def R(p, q, limit):
                return sum(values[p * m + h] * values[q * m + h] for m in range(1, limit + 1))

            D = sum(psi(n) * corr(n, h) for n in range(1, 2 * N + 1))
            direct = sum(psi(n) * corr(n, h) * sum(n % p == 0 for p in selected)
                         for n in range(1, 2 * N + 1))
            B = 0
            eligible = []
            for a, block in zip((2, 4, 8, 16), blocks):
                if not block:
                    continue
                diagonal = sum(2 * N // p for p in block)
                cross = 0
                for p, q in combinations(block, 2):
                    H = sum(psi(p * m) * psi(q * m) * values[p * m + h] * values[q * m + h]
                            for m in range(1, 2 * N // q + 1))
                    assert H == R(p, q, 2 * N // q) - 2 * R(p, q, N // p) + 2 * R(p, q, N // q)
                    cross += H
                rows = [sum(psi(p * m) * values[p * m + h] for p in block if p * m <= 2 * N)
                        for m in range(1, 2 * N // a + 1)]
                block_sum = sum(values[m] * row for m, row in enumerate(rows, 1))
                assert sum(row**2 for row in rows) == diagonal + 2 * cross
                assert block_sum**2 <= len(rows) * (diagonal + 2 * cross)
                assert (a * block_sum)**2 <= 4 * N**2 * len(block) + 4 * N * a * max(0, cross)
                B += block_sum
                score = Fraction(a * max(0, cross), N * len(block)**2)
                assert 0 <= score <= 1
                if 2 * a <= N:
                    eligible.append((score, block, block_sum))
            assert B == -direct
            assert (D * sigma + B)**2 <= 4 * N * (N + len(selected)) * sigma

            # Check every distinct nonempty selection reached as eta increases.
            for eta in sorted({score for score, _, _ in eligible}):
                chosen = [p for score, block, _ in eligible if score <= eta for p in block]
                gamma = sum(Fraction(1, p) for p in chosen)
                signed = sum(total for score, _, total in eligible if score <= eta)
                weighted = sum(psi(n) * corr(n, h) * sum(n % p == 0 for p in chosen)
                               for n in range(1, 2 * N + 1))
                assert 0 < gamma and len(chosen) <= N
                assert signed == -weighted
                assert (D * gamma + signed)**2 <= 4 * N * (N + len(chosen)) * gamma
                # Exact comparison with a rational lower approximation to (23a).
                def lower_root(x):
                    return Fraction(isqrt(int(x * 2**64)), 2**32)

                rhs = (2 * lower_root(2 / gamma) + 2 * (1 + lower_root(2)) / gamma
                       + 4 * lower_root(eta))
                assert Fraction(abs(D), N) <= rhs
                selections += 1
            cases += 1
    print(f"One-sided drift, prime signs and signed block expansions passed for {cases} cases.")
    print(f"Cutoff-dependent block selection passed for {selections} nonempty selections.")


def check_counts(values):
    def T(h, N):
        return sum(values[n] * values[n + h] for n in range(1, N + 1))

    def M(h, N):
        return sum(values[n] == values[n + h] == values[n + 2 * h] for n in range(1, N + 1))

    tests = 0
    for h in range(1, 17):
        for N in (1, 2, 7, 55, 101, 256, 511):
            C = Fraction(T(h, N), N)
            expansion = Fraction(0)
            for j in range(6):
                shift = h << j
                count = M(shift, N)
                ladder_count = sum(values[n] == values[n + 2 * shift] and
                                   values[2 * n] == values[2 * n + 2 * shift] and
                                   values[2 * n + 2 * shift] == values[2 * n + 4 * shift]
                                   for n in range(1, N + 1))
                assert count == ladder_count
                assert 4 * count - N == (T(2 * shift, N) + T(shift, N)
                                         + T(shift, N + shift) - T(shift, shift))
                Q = Fraction(4 * count - N, N)
                Q2 = Fraction(4 * M(shift, 2 * N) - 2 * N, 2 * N)
                assert Q2 - Q == Fraction(2 * (M(shift, 2 * N) - 2 * count), N)
                expansion += Fraction(-1, 2)**j * Q / 2
                tail = Fraction(-1, 2)**(j + 1) * Fraction(T(2 * shift, N), N)
                assert abs(C - expansion - tail) <= Fraction((j + 1) * h, N)
                tests += 1
    print(f"Monochromatic progressions, exact boundary terms and finite inversions passed for {tests} cases.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. This verifier needs assertions enabled.")
    check_sign()
    check_ladders()
    check_mixed()
    liouville, prime_list = liouville_table(8192)
    check_transfer(liouville)
    check_affine(liouville, prime_list)
    check_drift(liouville, prime_list)
    check_counts(liouville)
    print("All Paper 9 finite checks passed. The pointwise drift estimate remains unproved.")
