"""Exact finite checks for Paper 10. Run with python3 -B verify_paper10.py.

The small prime bands test the algebra for arbitrary disjoint bands. They are
not an experiment testing Hughes's theorem or the asymptotic hypothesis (W).
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, lcm, prod

from verify_arithmetic_step import liouville_table


def symmetric(counts, k):
    """Compute e_k by polynomial multiplication, independently of the divisor list."""
    coeff = [1] + [0] * k
    for count in counts:
        for i in range(k, 0, -1):
            coeff[i] += count * coeff[i - 1]
    return coeff[k]


def count_bands(m, bands):
    return [sum(m % p == 0 for p in band) for band in bands]


def structure(bands, k, Q):
    primes = [p for band in bands for p in band]
    assert len(primes) == len(set(primes)) and all(gcd(p, Q) == 1 for p in primes)
    assert 1 <= k <= len(bands)
    parts = defaultdict(list)
    by_set = defaultdict(list)
    for T in combinations(range(len(bands)), k):
        for factors in product(*(bands[i] for i in T)):
            d = prod(factors)
            vector = tuple(p % Q for p in factors)
            parts[T, vector].append(d)
            by_set[T].append(d)
    divisors = [d for group in by_set.values() for d in group]
    assert len(set(divisors)) == len(divisors)
    masses = [sum(F(1, p) for p in band) for band in bands]
    V = sum(F(1, d) for d in divisors)
    assert V == symmetric(masses, k)
    overlap = F(0)
    meets = 0
    for T, left in by_set.items():
        for U, right in by_set.items():
            shared = set(T) & set(U)
            meets += bool(shared)
            factor = prod(masses[i] for i in set(T) ^ set(U))
            for i in shared:
                factor *= masses[i]**2 + masses[i] - sum(F(1, p * p) for p in bands[i])
            assert factor == sum(F(1, lcm(d, e)) for d in left for e in right)
            excess = sum(F(gcd(d, e) - 1, d * e) for d in left for e in right)
            if not shared:
                assert excess == 0
            overlap += excess
    assert meets * len(bands) <= k * k * len(by_set)**2
    return parts, divisors, V, overlap


def check_transfer(values, bands, k, Q, b, H, x, data, coverage):
    parts, divisors, V, overlap = data
    I = [n for n in range(x + 1, 2 * x + 1) if (n - b) % Q == 0]
    P = len(I)
    D = len(divisors)
    direct = {}
    for n in I:
        counts = count_bands(n + H, bands)
        direct[n] = symmetric(counts, k)
        assert direct[n] == sum((n + H) % d == 0 for d in divisors)
    variance = sum((w - V)**2 for w in direct.values())
    assert abs(P - F(x, Q)) <= 1
    assert abs(sum(direct.values()) - F(x, Q) * V) <= D
    assert abs(sum(w * w for w in direct.values()) - F(x, Q) * (V**2 + overlap)) <= D**2
    assert variance <= F(x, Q) * overlap + (D + V)**2

    # Enumerate the grouped inner sums by d and r. The direct enumeration above
    # used only n. Invert the product of band residues and never the cofactor.
    ordinary = sum(values[n] * values[n + H] for n in I)
    weighted = sum(w * values[n] * values[n + H] for n, w in direct.items())
    raw = 0
    normalized = F(0)
    energy = Counter()
    loads = defaultdict(F)
    multiplicity = Counter()
    for (T, vector), group in parts.items():
        v = prod(vector) % Q
        target = ((b + H) * pow(v, -1, Q)) % Q if Q != 1 else 0
        inner = Counter()
        for d in group:
            assert d % Q == v
            for r in range((x + H) // d + 1, (2 * x + H) // d + 1):
                if r % Q != target:
                    continue
                n = d * r - H
                assert n in direct
                assert values[n + H] == (-1)**k * values[r]
                inner[r] += values[n]
                multiplicity[n] += 1
                counts = count_bands(r, bands)
                for i in T:
                    counts[i] += 1
                loads[n] += F(1, symmetric(counts, k))
                coverage['shared prime'] += gcd(d, r) > 1
                coverage['nonunit cofactor'] += gcd(r, Q) > 1
        for r, total in inner.items():
            counts = count_bands(r, bands)
            predicted = [c + int(i in T) for i, c in enumerate(counts)]
            denom = symmetric(predicted, k)
            assert denom >= 1
            term = (-1)**k * values[r] * total
            raw += term
            normalized += F(term, denom)
            energy[T] += abs(total)
        coverage['multi-divisor part'] += len(group) > 1
    assert all(multiplicity[n] == direct[n] for n in I)
    assert raw == weighted
    assert normalized == sum(loads[n] * values[n] * values[n + H] for n in I)
    assert (V * ordinary - raw)**2 <= P * variance
    total_energy = sum(energy.values())
    assert abs(raw) <= total_energy and abs(normalized) <= total_energy
    assert max(0, V * abs(ordinary) - total_energy)**2 <= P * variance
    # Constant +1 control in section 6.1.
    assert sum(multiplicity.values()) == sum(direct.values())
    assert total_energy <= sum(multiplicity.values())
    coverage['strict cancellation'] += total_energy < sum(multiplicity.values())
    for T, amount in energy.items():
        assert amount <= F(x, Q) * prod(sum(F(1, p) for p in bands[i]) for i in T) + prod(
            len(bands[i]) for i in T)
    band_primes = [p for group in bands for p in group]
    square = {m for m in range(x + H + 1, 2 * x + H + 1)
              if any(m % (p * p) == 0 for p in band_primes)}
    few = {m for m in range(x + H + 1, 2 * x + H + 1)
           if sum(c > 0 for c in count_bands(m, bands)) < k}
    for n in I:
        assert 0 <= loads[n] <= 1
        if n + H in few:
            assert loads[n] == 0
        elif n + H not in square:
            assert loads[n] == 1
        coverage['fractional load'] += 0 < loads[n] < 1
    assert abs(ordinary - normalized) <= len(few) + len(square)
    assert abs(ordinary) <= total_energy + len(few) + len(square)
    assert len(square) <= sum(F(x, p * p) + 1 for p in band_primes)
    return few


def check_sieve(bands, k, x, H, few):
    union = set()
    for allowed in combinations(range(len(bands)), k - 1):
        excluded = [p for i, band in enumerate(bands) if i not in allowed for p in band]
        histogram = Counter()
        for m in range(x + H + 1, 2 * x + H + 1):
            v = sum(m % p == 0 for p in excluded)
            histogram[v] += 1
            if v == 0:
                union.add(m)
        masses = [F(1, p) for p in excluded]
        s = sum(masses)
        for cutoff in (0, 2, 4, 6):
            truncated = 0
            for v, count in histogram.items():
                coefficient = sum((-1)**i * comb(v, i) for i in range(cutoff + 1))
                assert coefficient == (comb(v - 1, cutoff) if v else 1)
                truncated += count * coefficient
            main = sum((-1)**i * symmetric(masses, i) for i in range(cutoff + 1))
            remainder = sum(s**i / factorial(i) for i in range(cutoff + 1, len(excluded) + 1))
            rounding = sum(comb(len(excluded), i) for i in range(cutoff + 1))
            assert histogram[0] <= truncated
            assert abs(truncated - x * main) <= rounding
            assert main <= prod(1 - v for v in masses) + remainder
    assert few == union


def check_inner(values, primes):
    tests = 0
    coverage = Counter()
    for Q, b, H, bands in (
        (1, 0, 1, ((2, 3), (5, 7), (11, 13), (17, 19))),
        (6, 2, 1, ((5, 11), (7, 13), (17, 19), (23, 29))),
        (35, 5, 2, ((2, 37), (3, 73), (11, 13), (17, 19))),
        (35, 40, 16, ((2, 3), (11, 13), (17, 19), (23, 29))),
        (143, 33, 6, ((2, 3), (5, 7), (17, 19), (23, 29))),
    ):
        assert all(p in primes for band in bands for p in band)
        for k in range(1, len(bands) + 1):
            data = structure(bands, k, Q)
            for x in (1, 7, 41, 222, 1295, 4096):
                few = check_transfer(values, bands, k, Q, b, H, x, data, coverage)
                if x in (41, 1295):
                    check_sieve(bands, k, x, H, few)
                tests += 1
    assert all(count > 0 for count in coverage.values())
    print(f"{tests} divisor, cofactor and variance checks passed, including 40 sieve checks.")
    print("Coverage:", dict(coverage))

def check_progressions(values, primes):
    tests = 0
    for j in (2, 3, 4):
        block = [p for p in primes if 2**j <= p < 2**(j + 1)]
        for p, q in combinations(block, 2):
            for h in (1, 2, 8, 37, 131):
                if h % p == 0 or h % q == 0:
                    continue
                Q, b, H = p * q, p * h, h * (q - p)
                for Y in (F(1, 2), F(15, 7), F(11, 2), F(17), F(24)):
                    # Exact rational endpoints, including the jumps at integers.
                    x = Q * Y
                    raw = sum(values[p * m + h] * values[q * m + h]
                              for m in range(int(Y) + 1, int(2 * Y) + 1))
                    def progression(left, right):
                        lo = int(left) + 1
                        first = lo + (b - lo) % Q
                        return sum(values[n] * values[n + H]
                                   for n in range(first, int(right) + 1, Q))

                    assert raw == progression(x + b, 2 * x + b)
                    assert abs(raw - progression(x, 2 * x)) <= 2 * (1 + F(b, Q))
                    tests += 1
    print(f"{tests} fixed-progression identities and translation error bounds passed.")


def check_blocks(values, primes):
    tests = 0
    for h in (1, 5, 8, 15, 37):
        for N in (3, 7, 8, 15, 16, 31, 32, 63, 64, 129, 513, 2048):
            scores = []
            for j in range(1, 7):
                a = 2**j
                block = [p for p in primes if a <= p < 2 * a and h % p]
                k = len(block)
                sigma = sum((F(1, p) for p in block), F(0))
                cross = 0

                def psi(t):
                    return int(N < t <= 2 * N) - int(1 <= t <= N)

                for p, q in combinations(block, 2):
                    def R(limit):
                        return sum(values[p * i + h] * values[q * i + h] for i in range(1, limit + 1))

                    signed = sum(psi(p * i) * psi(q * i) * values[p * i + h] * values[q * i + h]
                                 for i in range(1, 2 * N // q + 1))
                    assert signed == R(2 * N // q) - 2 * R(N // p) + 2 * R(N // q)
                    cross += signed
                # Independent row-square evaluation of the entire signed block.
                gram = sum(sum(psi(p * i) * values[p * i + h] for p in block if p * i <= 2 * N)**2
                           for i in range(1, 2 * N // a + 1))
                assert gram - sum(2 * N // p for p in block) == 2 * cross
                s = F(a * max(0, cross), N * k * k) if k else F(0)
                assert 0 <= s <= 1
                scores.append((j, sigma, s))
                tests += 1

            # Finite version of Lemma 2 for prefixes known to pass at this cutoff.
            for eta in {F(1, 1024), F(1, 16), *(s for _, _, s in scores)}:
                gamma = sum(w for j, w, s in scores if 2**(j + 1) <= N and s <= eta)
                prefix = F(0)
                for j, w, s in scores[1:]:
                    if 2**(j + 1) > N or s > eta:
                        break
                    prefix += w
                    assert prefix <= gamma
    print(f"{tests} outer block scores, Gram sums and prefix bounds passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. This verifier needs assertions enabled.")
    liouville, prime_list = liouville_table(65536)
    check_inner(liouville, prime_list)
    check_progressions(liouville, prime_list)
    check_blocks(liouville, prime_list)
    print("All Paper 10 finite checks passed. No asymptotic input is tested.")
