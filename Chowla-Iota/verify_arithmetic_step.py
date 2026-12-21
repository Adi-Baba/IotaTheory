"""Finite checks for Paper 1, Sections 20–22.

Run with Python 3; no third-party dependencies are needed. These exact-arithmetic
checks test identities, rounding, and examples. They do not prove asymptotic
cancellation or replace the mathematical proofs in the paper.
"""

from fractions import Fraction
from itertools import combinations


def liouville_table(limit):
    smallest = [0] * (limit + 1)
    primes = []
    for p in range(2, limit + 1):
        if smallest[p] == 0:
            primes.append(p)
            for n in range(p, limit + 1, p):
                if smallest[n] == 0:
                    smallest[n] = p
    values = [1] * (limit + 1)
    for n in range(2, limit + 1):
        values[n] = -values[n // smallest[n]]
    return values, primes


def packed_triples(cutoff):
    triples = []
    while cutoff >= 3:
        k = (cutoff - 1) // 2
        j = k // 2
        triples.extend((n, 2 * n, 2 * n + 1) for n in range(j + 1, k + 1))
        cutoff = j
    return triples


def comparison_function(n):
    sign = 1
    while n % 3 == 0:
        n //= 3
        sign = -sign
    return sign if n % 3 == 1 else -sign


def floor_log_three(n):
    exponent = 0
    while n >= 3:
        n //= 3
        exponent += 1
    return exponent


def check_packing(values):
    total = 0
    for cutoff in range(1, 1025):
        triples = packed_triples(cutoff)
        used = [n for triple in triples for n in triple]
        assert len(used) == len(set(used))
        assert all(1 <= n <= cutoff for n in used)
        stages = 1 + (cutoff.bit_length() - 1) // 2
        assert cutoff - len(used) <= 2 * stages
        for n, left, right in triples:
            correlation = values[n] * values[n + 1]
            children = values[left] * values[left + 1] * values[right] * values[right + 1]
            assert correlation == children
        total += values[cutoff] * values[cutoff + 1]
        assert 3 * total >= -cutoff - 4 * stages
    assert len(packed_triples(15)) == 5
    print("Dyadic packing, identity, and finite lower bound: cutoffs 1–1024 passed.")


def check_comparison():
    f = comparison_function
    assert [f(n) for n in range(1, 8)] == [1, -1, -1, 1, -1, 1, 1]
    for m in range(1, 65):
        for n in range(1, 65):
            assert f(m * n) == f(m) * f(n)
    one_point = two_point = 0
    for cutoff in range(1, 4097):
        one_point += f(cutoff)
        two_point += f(cutoff) * f(cutoff + 1)
        assert abs(one_point) <= 1 + floor_log_three(cutoff)
        if cutoff % 3 == 0:
            assert two_point == -cutoff // 3
        assert abs(Fraction(two_point) + Fraction(cutoff, 3)) <= Fraction(8, 3)
    print("Comparison function: multiplicativity and both sum formulas passed.")


def check_prime_averaging(values, primes):
    cases = 0
    for cutoff in (2, 3, 5, 8, 12, 17, 32, 61, 100):
        available = [p for p in primes[:6] if p <= cutoff]
        for size in range(1, len(available) + 1):
            for selected in combinations(available, size):
                sigma = sum((Fraction(1, p) for p in selected), Fraction(0))
                weights = [sum(n % p == 0 for p in selected) for n in range(1, cutoff + 1)]
                variance = sum((a - sigma) ** 2 for a in weights)
                assert variance <= cutoff * sigma + 2 * sigma * size
                for h in (1, 2, 7):
                    correlations = [values[n] * values[n + h] for n in range(1, cutoff + 1)]
                    total = sum(correlations)
                    bilinear = sum(
                        values[m] * values[p * m + h]
                        for p in selected
                        for m in range(1, cutoff // p + 1)
                    )
                    assert sum(a * c for a, c in zip(weights, correlations)) == -bilinear
                    normalized_error = Fraction(total, cutoff) + Fraction(bilinear, cutoff) / sigma
                    assert normalized_error ** 2 <= (1 + Fraction(2 * size, cutoff)) / sigma

                    cross_terms = [
                        sum(values[p * m + h] * values[q * m + h] for m in range(1, cutoff // q + 1))
                        for p, q in combinations(selected, 2)
                    ]
                    diagonal = sum(cutoff // p for p in selected)
                    energy = sum(
                        sum(values[p * m + h] for p in selected if p * m <= cutoff) ** 2
                        for m in range(1, cutoff // selected[0] + 1)
                    )
                    assert energy == diagonal + 2 * sum(cross_terms)
                    assert bilinear ** 2 <= (cutoff // selected[0]) * energy
                    absolute_cross = sum(abs(term) for term in cross_terms)
                    assert bilinear ** 2 <= Fraction(cutoff, selected[0]) * (
                        cutoff * sigma + 2 * absolute_cross
                    )
                    cases += 1
    print(f"Variance, exact prime identity, replacement error, and energy expansion: {cases} cases passed.")


def floor_log(n, base):
    exponent = 0
    while n >= base:
        n //= base
        exponent += 1
    return exponent


def modified_comparison(n, selected):
    value = comparison_function(n)
    for p in selected:
        while n % p == 0:
            n //= p
            value = -value
    return value


def truncated_local(n, prime, exponent):
    if n % (prime ** exponent) == 0:
        return 0
    if prime == 3:
        return comparison_function(n)
    value = 1
    while n % prime == 0:
        n //= prime
        value = -value
    return value


def check_finite_prime_modifications(values, primes):
    period_cases = 0
    for cutoff in (3, 7, 13):
        selected = [p for p in primes if p <= cutoff and p % 3 == 1]
        factors = [3] + selected
        modulus_base = 1
        expected_limit = Fraction(-1, 3)
        for p in selected:
            expected_limit *= Fraction(p - 3, p + 1)
        for p in factors:
            modulus_base *= p
        assert expected_limit < 0
        if cutoff == 7:
            assert expected_limit == Fraction(-1, 6)
        if cutoff == 13:
            assert expected_limit == Fraction(-5, 42)

        for p in primes:
            if p <= cutoff:
                assert modified_comparison(p, selected) == -1
        for n in range(1, cutoff + 1):
            assert modified_comparison(n, selected) == values[n]
        for m in range(1, 25):
            for n in range(1, 25):
                assert modified_comparison(m * n, selected) == (
                    modified_comparison(m, selected) * modified_comparison(n, selected)
                )

        limit = 512
        convolution = [0] * (limit + 1)
        for d in range(1, limit + 1):
            remaining, coefficient = d, 1
            for p in selected:
                exponent = 0
                while remaining % p == 0:
                    remaining //= p
                    exponent += 1
                if exponent:
                    coefficient *= 2 * (-1) ** exponent
            if remaining == 1:
                for n in range(d, limit + 1, d):
                    convolution[n] += coefficient * comparison_function(n // d)
        partial = 0
        for n in range(1, limit + 1):
            value = modified_comparison(n, selected)
            assert convolution[n] == value
            partial += value
            bound = 2 ** len(selected) * (1 + floor_log(n, 3))
            for p in selected:
                bound *= 1 + floor_log(n, p)
            assert abs(partial) <= bound

        max_exponent = 4 if cutoff == 3 else (3 if cutoff == 7 else 2)
        for exponent in range(1, max_exponent + 1):
            local_product = Fraction(1)
            for p in factors:
                period = p ** exponent
                local_mean = Fraction(sum(
                    truncated_local(n, p, exponent) * truncated_local(n + 1, p, exponent)
                    for n in range(1, period + 1)
                ), period)
                if p == 3:
                    assert local_mean == Fraction(-1, 3)
                else:
                    formula = 1 - Fraction(2, p) + 2 * sum((
                        Fraction((-1) ** j * (p - 1), p ** (j + 1))
                        for j in range(1, exponent)
                    ), Fraction(0))
                    assert local_mean == formula
                    assert abs(local_mean - Fraction(p - 3, p + 1)) == Fraction(
                        2 * (p - 1), (p + 1) * p ** exponent
                    )
                local_product *= local_mean

            period = modulus_base ** exponent
            truncated_values = []
            for n in range(1, period + 2):
                value = 1
                for p in factors:
                    value *= truncated_local(n, p, exponent)
                truncated_values.append(value)
            assert truncated_values[0] == truncated_values[-1]
            full_mean = Fraction(sum(
                truncated_values[n] * truncated_values[n + 1] for n in range(period)
            ), period)
            assert full_mean == local_product
            tail = sum((Fraction(1, p ** exponent) for p in factors), Fraction(0))
            assert abs(full_mean - expected_limit) <= 2 * tail

            total = 0
            for n in range(1, 2001):
                total += modified_comparison(n, selected) * modified_comparison(n + 1, selected)
                if n in (1, 2, 7, 61, 257, 1000, 2000):
                    error_bound = 4 * tail + Fraction(2 * (len(factors) + period), n)
                    assert abs(Fraction(total, n) - expected_limit) <= error_bound
            period_cases += 1
    print(f"Finite-prime modifications: convolution and prime agreement passed; {period_cases} exact CRT period checks passed.")


def check_affine_obstruction():
    f = comparison_function
    for a in range(1, 9):
        if a % 3 == 0:
            continue
        for b in range(1, 6):
            partial = 0
            for length in range(1, 65):
                partial += f(a * (length - 1) + b)
                assert abs(partial) <= 1 + floor_log(a * (length - 1) + b, 3)
    for r in range(256):
        products = [f(2 * (9 * r + t) + 1) * f(5 * (9 * r + t) + 1) for t in range(1, 10)]
        assert products == [-1, 1, 1, -f(2 * r + 1), 1, 1, f(5 * r + 4), 1, 1]
    for length in (1, 2, 5, 31, 1000):
        total = sum(f(2 * m + 1) * f(5 * m + 1) for m in range(1, 9 * length + 1))
        residual = -sum(f(2 * r + 1) for r in range(length)) + sum(f(5 * r + 4) for r in range(length))
        assert total == 5 * length + residual
        assert abs(residual) <= 2 + floor_log(2 * length - 1, 3) + floor_log(5 * length - 1, 3)
    print("Affine obstruction: progression bounds and exact nine-residue identity passed.")


if __name__ == "__main__":
    liouville, primes = liouville_table(1026)
    check_packing(liouville)
    check_comparison()
    check_prime_averaging(liouville, primes)
    check_finite_prime_modifications(liouville, primes)
    check_affine_obstruction()
    print("All finite checks passed. The remaining asymptotic bilinear estimate is unproved.")
