"""Exact finite checks for Paper 11. No limiting estimates are tested.

Run with python3 -B Chowla-Iota/verify_paper11.py from the project root.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, gcd, prod

from verify_arithmetic_step import liouville_table


def extraction():
    x, H, Q, b = 12001, 2, 35, 5
    lam, primes = liouville_table(2 * x)
    factors = [p for p in primes if 43 < p <= 101]
    divisors = [p for p in primes if 101 < p < 600 and p % Q == 2]
    rc = (b + H) * pow(2, -1, Q) % Q
    assert rc == 21 and gcd(rc, Q) > 1
    S = sum(F(1, p) for p in factors)
    variance = sum(F(p - 1, p * p) for p in factors)
    rows, extracted = Counter(), Counter()
    repeated = total = 0
    square_error = F(0)
    for d in divisors:
        us = []
        for r in range((x + H) // d + 1, (2 * x + H) // d + 1):
            n = d * r - H
            assert (n % Q == b) == (r % Q == rc)
            count = sum(n % p == 0 for p in factors)
            repeated += sum(n % (p * p) == 0 for p in factors)
            us.append(count)
            if r % Q == rc:
                rows[r] += lam[n]
                extracted[r] += count * lam[n]
        error = sum((u - S) ** 2 for u in us)
        # One rounding error per ordered pair, per linear term and per constant.
        assert abs(error - F(x, d) * variance) <= (len(factors) + S) ** 2
        square_error += error
        total += len(us)
    via_m = Counter()
    for p in factors:
        for m in range(x // p + 1, 2 * x // p + 1):
            if p * m % Q != b:
                continue
            for d in divisors:
                r, rem = divmod(p * m + H, d)
                if not rem:
                    via_m[r] -= lam[m]
    assert extracted == via_m and any(via_m.values()) and repeated
    assert sum(abs(S * rows[r] - extracted[r]) for r in rows) ** 2 <= total * square_error
    assert sum(map(abs, rows.values())) >= abs(sum(rows.values()))
    return total, repeated


def determinant_and_lists():
    H, Y, M, N = 2, 10, 80, 50
    lam, primes = liouville_table(4 * M * N)
    band = [7, 11, 13, 17, 19, 23]
    ds = [a for a in band if Y <= a < 2 * Y]
    ns = [n for n in primes if N < n <= 2 * N]
    ms = range(M + 1, 2 * M + 1)
    sigma = {p: (-1) ** i for i, p in enumerate(band)}
    rows, terms = Counter(), []
    for a, m, n in product(ds, ms, ns):
        r, rem = divmod(m * n + H, a)
        if not rem:
            rows[r] += lam[m] * sigma[a]
            terms.append((r, a, m, n))
    by_row = sum(v * v for v in rows.values())
    same = sum(lam[m] * lam[l] for (r, a, m, n), (t, b, l, s)
               in product(terms, repeat=2) if r == t and a == b)
    # Independently start with all products, without assuming divisibility.
    buckets = defaultdict(list)
    for n, m in product(ns, ms):
        buckets[m * n].append((n, m))
    V = sum(F(1, p) for p in band)
    gamma = F(2) / V ** 2
    off = edges = spurious = 0
    weighted = F(0)
    for a, b, m, n in product(ds, ds, ms, ns):
        target, rem = divmod(b * (m * n + H), a)
        if rem:
            continue
        for s, l in buckets.get(target - H, ()):
            if a == b:
                spurious += (m * n + H) % a != 0
                continue
            assert (m * n + H) % a == (l * s + H) % b == 0
            sign = sigma[a] * sigma[b] * lam[m] * lam[l]
            off += sign
            edges += 1
            weighted += sign * (1 - (F(1, a) + F(1, b)) / V)
    assert by_row == same + off and spurious > 0 and edges > 0

    # Build the matrix endpoints from the unordered sets, with J = K = 1.
    states = []
    for G, m, s in product(combinations(band, 2), ms, ns):
        u = prod(G) * m
        if gcd(u, s) == 1:
            states.append((u, s, frozenset(G), lam[m] * prod(sigma[p] for p in G)))
    by_product = defaultdict(list)
    for u, s, G, val in states:
        for D in G:
            b = prod(G) // D
            if b in ds:
                by_product[D, b, s].append((u, val))
    indexed = {(G, n, u): val for u, n, G, val in states}
    pairing = F(0)
    lifted = 0
    for (D, b, s), points in by_product.items():
        d0 = 1 << (D.bit_length() - 1)
        for (u, left), n, a in product(points, ns, ds):
            if a == b or a == D:
                continue
            w, rem = divmod(u * n - D * H * (a - b), s)
            right = indexed.get((frozenset((D, a)), n, w))
            if rem or right is None:
                continue
            assert u * n - w * s == D * H * (a - b)
            pairing += V ** 2 / d0 * gamma * F(d0, D) / (2 * V) * left * right
            lifted += 1
    assert lifted == edges * (len(band) - 2) and pairing == weighted
    return edges, lifted, spurious


def normalization():
    bands = ((3, 5, 7, 11, 13), (17, 19, 23, 29, 31))
    for J in (1, 2, 3):
        expected = compressed = F(1)
        for band in bands:
            V = sum(F(1, p) for p in band)
            good = sum(F(1, prod(t)) for t in product(band, repeat=J)
                       if len(set(t)) == J and not set(t).intersection(band[:2]))
            expected *= good / V ** J
            compressed *= (V ** 2 * factorial(J + 1) / V ** (J + 1)
                           / (V * (J + 1)) *
                           sum(F(1, prod(t)) for t in combinations(band[2:], J)))
        assert expected == compressed and 0 < expected < 1

def line(z, p):
    """Encode a line by its slope, with p standing for the vertical line."""
    a, b = z
    assert a % p or b % p
    return b * pow(a, -1, p) % p if a % p else p


def law(p, label):
    return F(1, p) if label == 0 else F(p - 1, p * p)


def det(z, w):
    return z[0] * w[1] - z[1] * w[0]


def complement(z):
    a, b = z
    if a == 0:
        return -b, 0
    c = -pow(b, -1, abs(a)) % abs(a)
    return c, (1 + b * c) // a


def relative_coordinates():
    count = 0
    for H, v, u in product((1, 2, 6, 10), (13, 17), range(81, 124)):
        if u % v == 0:
            continue
        d = pow(u, -1, v)
        c = (u * d - 1) // v

        def image(z):
            return u * z[0] - H * c * z[1], v * z[0] - H * d * z[1]

        for z in product(range(-4, 6), repeat=2):
            if gcd(*z) != 1:
                continue
            P = image(z)
            assert (gcd(*P) == 1) == (gcd(z[0], H) == 1)
            if P[0] <= 0 or gcd(*P) != 1:
                continue
            w = complement(z)
            assert det(z, w) == 1 and det(P, image(w)) == -H
            assert (image(w)[0] + H * complement(P)[0]) % P[0] == 0
            for p in (7, 11, 19):
                assert (P[0] % p == 0) == (line(z, p) == line((H * c, u), p))
            count += 1
    return count


def root_law():
    ps = (5, 7)
    S = prod(ps)
    cases = 0
    for H, v in product((1, 2, 6), (73, 101)):
        law_counts = Counter()
        for u, d in product(range(S), repeat=2):
            c = (u * d - 1) * pow(v, -1, S) % S
            law_counts[tuple(line((H * c, u), p) for p in ps)] += 1
        assert len(law_counts) == prod(p + 1 for p in ps)
        for labels, freq in law_counts.items():
            assert F(freq, S * S) == prod(law(p, t) for p, t in zip(ps, labels))
            cases += 1
        # Test the actual completion count over complete periods in u.
        U = v * S
        actual, periodic = Counter(), Counter()
        for u in range(U, 2 * U):
            if u % v:
                c, d = complement((u, v))
                assert d == pow(u, -1, v)
                assert F(c, u) == F(d, v) - F(1, u * v)
                actual[tuple(line((H * c, u), p) for p in ps)] += 1
        for d, residue in product(range(1, v), range(S)):
            c = (residue * d - 1) * pow(v, -1, S) % S
            periodic[tuple(line((H * c, residue), p) for p in ps)] += 1
        assert periodic == actual
    return cases


def incomplete_periods():
    """Check (17) on nonintegral fractions of the u and c/u ranges.

    First compare the exact count to the d/v window. Then count each CRT
    class of u directly and bound both rounding errors separately.
    """
    checked = 0
    for ps, v, H in [((5,), 509, 6), ((7,), 211, 10), ((5, 7), 101, 2)]:
        S = prod(ps)
        U = v * v + 1
        lo, hi = U + 37, 2 * U + 19
        length = hi - lo
        assert length % (v * S)
        actual, rounded = Counter(), Counter()
        for u in range(lo, hi):
            if u % v == 0:
                continue
            c, d = complement((u, v))
            labels = tuple(line((H * c, u), p) for p in ps)
            # The left endpoint is exactly on the d/v grid. The c/u
            # correction really moves points across this boundary.
            if 17 * u <= v * c and 7 * c < 6 * u:
                actual[labels] += 1
            if d >= 17 and 7 * d < 6 * v:
                rounded[labels] += 1
        assert actual != rounded
        via_crt, classes = Counter(), Counter()
        for d in range(17, v):
            if 7 * d >= 6 * v:
                break
            for residue in range(S):
                c = (residue * d - 1) * pow(v, -1, S) % S
                labels = tuple(line((H * c, residue), p) for p in ps)
                u0 = residue + S * ((pow(d, -1, v) - residue) * pow(S, -1, v) % v)
                via_crt[labels] += (hi - 1 - u0) // (v * S) - (lo - 1 - u0) // (v * S)
                classes[labels] += 1
        assert via_crt == rounded
        for labels in product(*(range(p + 1) for p in ps)):
            approx = F(length, v * S) * classes[labels]
            density = prod(law(p, t) for p, t in zip(ps, labels))
            main = length * (F(6, 7) - F(17, v)) * density
            assert abs(actual[labels] - rounded[labels]) <= 2 * (F(length, v) + 1)
            assert abs(rounded[labels] - approx) <= v * S
            assert abs(approx - main) <= F(length * S, v)
            checked += 1
    return checked


def component_pairing():
    """Compare (21) to direct probability integration without square roots.

    Use unnormalized active indicators at both endpoints. Their two norms
    combine with the square roots in (21) and the coordinate weights to
    give the probability of the union of the two active assignments.
    """
    primes = (2, 3, 5, 7)
    G, Gp = {2, 3}, {2, 5}
    z, zp = (1, 0), (1, 2)
    assert det(z, zp) % 2 == 0
    left = {p: line(z, p) for p in G}
    right = {p: line(zp, p) for p in Gp}
    assert left[2] == right[2]
    fixed = {**left, **right}
    union_mass = prod(law(p, t) for p, t in fixed.items())

    def centered(p, t):
        return int(t == 0) - law(p, 0)

    samples = []
    for labels in product(*(range(p + 1) for p in primes)):
        omega = dict(zip(primes, labels))
        mass = prod(law(p, t) for p, t in omega.items())
        samples.append((omega, mass))
    assert sum(mass for _, mass in samples) == 1
    tested = 0
    for I, S, e, ep in product((0, 1), repeat=4):
        E = ({5} if S else set()) | ({7} if e else set())
        Ep = ({3} if I else set()) | ({7} if ep else set())
        direct = F(0)
        for omega, mass in samples:
            if any(omega[p] != t for p, t in left.items()):
                continue
            if any(omega[p] != t for p, t in right.items()):
                continue
            direct += (mass * prod(centered(p, omega[p]) for p in E)
                       * prod(centered(p, omega[p]) for p in Ep))
        via_components = union_mass if e == ep else F(0)
        if e and ep:
            via_components *= law(7, 0) * (1 - law(7, 0))
        if I:
            via_components *= centered(3, left[3])
        if S:
            via_components *= centered(5, right[5])
        assert direct == via_components
        tested += 1
    return tested


def trace_check():
    """Failing to reuse a line on return would change this fourth moment."""
    ps = (2, 3, 5)
    states = [((1, 0), (2, 3)), ((1, 2), (2, 5)), ((1, 3), (3, 5)),
              ((1, 7), (2, 5)), ((1, 6), (2, 3))]
    active = [{p: line(z, p) for p in G} for z, G in states]
    indices = range(len(states))
    kernel = [[0] * len(states) for _ in states]
    for i, j in combinations(indices, 2):
        shared = set(active[i]) & set(active[j])
        if len(shared) == 1 and all(active[i][p] == active[j][p] for p in shared):
            kernel[i][j] = kernel[j][i] = (-1) ** (i * j)
    direct = F(0)
    for labels in product(*(range(p + 1) for p in ps)):
        omega = dict(zip(ps, labels))
        mass = prod(law(p, t) for p, t in omega.items())
        present = [all(omega[p] == t for p, t in A.items()) for A in active]
        vec = [int(i == 0 and present[i]) for i in indices]
        for _ in range(2):
            vec = [int(present[i]) * sum(kernel[i][j] * vec[j] for j in indices)
                   for i in indices]
        direct += mass * sum(t * t for t in vec)
    paths = F(0)
    incompatible = 0
    for i, j, k in product(indices, repeat=3):
        weight = kernel[0][i] * kernel[i][j] * kernel[j][k] * kernel[k][0]
        if weight:
            lines = {(p, t) for h in (0, i, j, k) for p, t in active[h].items()}
            if len(lines) > len(dict(lines)):
                incompatible += 1
            else:
                paths += weight * prod(law(p, t) for p, t in lines)
    assert direct == paths > 0 and incompatible
    return paths, incompatible


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    print("Extraction (pairs, repeated factors):", extraction())
    print("Determinants (coprime, lifted, spurious):", determinant_and_lists())
    normalization()
    print("Two-band list normalization passed for J = 1, 2, 3")
    print("Relative positions:", relative_coordinates())
    print("Line probabilities:", root_law())
    print("Incomplete-period counts:", incomplete_periods())
    print("Component pairings:", component_pairing())
    moment, bad = trace_check()
    print(f"Fourth moment {moment}, incompatible paths {bad}")
    print("Paper 11 finite checks passed.")
