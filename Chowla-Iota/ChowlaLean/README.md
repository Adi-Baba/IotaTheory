# ChowlaLean

A Lean 4 and Mathlib package for the ordinary two-point Liouville problem in the discrete Iota framework.

**Status — conditional on two analytic estimates.** In the `Chowla.Paper11` namespace the [most specific theorem](Chowla/Analysis/ArcKernel.lean) is

```lean
theorem twoPointChowla_of_arcs
    (major_bound : ∀ h : ℕ, 0 < h → MajorEstimate (arcKernel h))
    (minor_bound : ∀ h : ℕ, 0 < h → MinorEstimate h (arcKernel h)) :
    Chowla.TwoPointChowla
```

Both arguments remain open. Lean verifies the implication through Paper 11 §§2–3 and §9.1 for the actual moving bands. The unconditional two-point statement has no proof in this package.

## Build and inspect

Run from `Chowla-Iota/ChowlaLean/`. The toolchain is pinned to Lean 4.33.0-rc1 with Mathlib at `79d0395a1825a6264ad5d269e35e60537518955e`. The matching pair was available locally. The earlier standalone Lean 4.35 files remain outside this package.

```sh
lake exe cache get
./check.sh
```

The first command populates a fresh checkout's dependency cache and may require network access. With dependencies already present, `./check.sh` runs `lake build`, the Lean regression examples, and the axiom audit. For the library alone, run `lake build`. The lockfile pins dependency revisions. The generated `.lake/` directory is ignored.

Read the types printed by the audit alongside the axiom lists. A theorem's explicit hypotheses are part of its type. They do not appear as axioms.

After the build, `lake env leanchecker Chowla` replays every project module through Lean's kernel using its imports. This is an additional consistency check within Lean. It supplies no independent proof of the two analytic estimates.

## Exact target

[DiscreteIota.lean](Chowla/Foundations/DiscreteIota.lean) defines `Chowla.TwoPointChowla` by requiring, for each fixed natural number $h>0$,

$$
\lim_{N\to\infty}\frac1N \sum_{1\le n\le N}\lambda(n)\lambda(n+h)=0.
$$

Here $N$ tends to infinity through all natural numbers. The prefix starts at 1, the dyadic interval is $(N,2N]$, and $n+h$ can exceed $N$. [Liouville.lean](Chowla/Foundations/Liouville.lean) uses Mathlib's integer Liouville function cast to the reals.

## Proof route

The package follows [Paper 11 §9.1](../Paper11_Prime_Extraction_and_the_Cofactor_Estimate.md#91-a-direct-check-of-the-implication) and the variance calculation of [Paper 10 §4](../Paper10_Excluding_Prime_Block_Concentration.md#4-divisor-variance-and-the-proof-of-exclusion). This direct route avoids a separate formalization of the outer block selection argument.

1. [PrimeBands](Chowla/Arithmetic/PrimeBands.lean) indexes positive divisors by pairs $(T,d)$. These tags preserve multiplicities between choices. The transfer applies to any such finite family, which may vary with $N$.
2. [DivisorVariance](Chowla/Arithmetic/DivisorVariance.lean) proves the substitution $n=dr-h$ and a finite Cauchy–Schwarz bound. [Overlap](Chowla/Arithmetic/Overlap.lean) bounds the actual variance by the reciprocal least-common-multiple sum and an endpoint error.
3. [CofactorEstimate](Chowla/Main/CofactorEstimate.lean) proves an exact signed identity and the equivalence of bounded real cofactor tests with the sum of absolute row sums. The specialization uses $\xi(d)=\lambda(d)$, which is the product of prime signs for squarefree band products.
4. [TwoPointChowla](Chowla/Main/TwoPointChowla.lean) combines the estimates. The halving induction in `iota_of_dyadic` handles odd cutoffs and the finite prefix.

### Concrete theorem

[Paper11.lean](Chowla/Main/Paper11.lean) specializes the transfer to [the moving bands](Chowla/Arithmetic/MovingBands.lean) and the exact fixed choice $K=1024$. The Lean index 0 is the paper's first band. The code verifies that enough bands eventually fit. For these even-length products $\lambda(d)=1$, so the inner sum in `rowMass` is unweighted.

- [BandMass](Chowla/Arithmetic/BandMass.lean) proves band separation, uniqueness of product representations and reciprocal mass factorization.
- [PrimeMass](Chowla/Arithmetic/PrimeMass.lean) uses Legendre's formula and elementary factorial inequalities. For $w\ge 8$ it proves $1/16\le\sum_{e^w<p\le e^{8w}}1/p\le16$ for primes $p$ in a band. These bounds suffice for the transfer.
- [BandOverlap](Chowla/Arithmetic/BandOverlap.lean) counts intersecting choices. With one product fixed, each band contains at most one prime dividing it.
- [Budget](Chowla/Arithmetic/Budget.lean) bounds the rounding and overlap terms. For fixed $K>0$ the relative variance is eventually at most $C_K/B + 4/\exp((\log N)/2)$, with $B$ the number of eligible bands. `budget_tendsTo_zero` proves convergence to zero.

### Checked reduction from the two analytic bounds

Here $N$ is the paper's cutoff $x$, $L=\log N$ and $h>0$ is fixed. Lean checks the following chain.

| Result | What is verified |
|---|---|
| [ArcKernel](Chowla/Analysis/ArcKernel.lean) and [Frequency](Chowla/Determinant/Frequency.lean) | A concrete smooth cutoff, the arc integral bound, determinant support, symmetry, vanishing off the shift lattice and the frequency $j+d-e$ at $t=-hj$. |
| [BoxComparison](Chowla/Determinant/BoxComparison.lean), [SharedFactors](Chowla/Determinant/SharedFactors.lean) and [PairBounds](Chowla/Determinant/PairBounds.lean) | Exact grouping of the product coefficients and the split in (7). Both the common-cofactor and comparison terms on noncoprime pairs are included in the error. |
| [ComparisonEstimate](Chowla/Main/ComparisonEstimate.lean) | The common-factor error is eventually at most $NY/(3L^8)$. The major and coprime discrepancy bounds together imply the required box estimate. |
| [BoxEstimate](Chowla/Main/BoxEstimate.lean), [BoxTest](Chowla/Analysis/BoxTest.lean), [BoxBoundary](Chowla/Analysis/BoxBoundary.lean) and [Boxes](Chowla/Analysis/Boxes.lean) | The finite partition, support count and both endpoint strips give (3) from the box bound. |
| [ExtractionMoments](Chowla/Arithmetic/ExtractionMoments.lean), [ExtractionRange](Chowla/Arithmetic/ExtractionRange.lean) and [ExtractionError](Chowla/Arithmetic/ExtractionError.lean) | The Chinese remainder count and (2) have explicit errors. No coprimality between $h$ and $d$ is needed. The diagonal counts a prime once even at higher powers. |
| [Extracted](Chowla/Main/Extracted.lean) | Cancellation in (3) gives the signed cofactor estimate (1) for $K=1024$. This gives `UniformRows h` and then the ordinary unweighted limit. |

For (2), with prime set $P$ and $S=\sum_{p\in P}1/p$, the per-divisor error after subtracting the diagonal main term is at most $(\#P+S)^2$. For the extraction limit we choose $j>0$ first, use $\epsilon_j=1/(4\cdot8^j)$ and take $P=(N^{\epsilon_j},N^{1/4}]\cap\mathbb P$. Eventually $S\ge j/16$. The error bound is uniform over $T$ with this fixed $j$. The proof takes no simultaneous limit in $j$ and $N$.

### Exact open estimates and conventions

[OnBoxes](Chowla/Main/ComparisonEstimate.lean) specifies the quantifiers. Fix $j$ and a logarithmic mesh $0<c<\log 2$. Eventually for every eligible $T$ and both bin indices, each of the following absolute values must be at most $NY/(3L^8)$.

* `MajorEstimate` bounds the signed sum against the arc kernel over **all** divisor pairs.
* `MinorEstimate` bounds the signed difference between the determinant equality indicator and the same kernel over **coprime** pairs.

The specialized proof uses $\xi(d)=\lambda(d)=1$ and real bounded cofactor tests. The divisor bin is $[Y,e^cY)$, the prime bin is $[Z,e^cZ)$ intersected with $P$, and the complementary factor satisfies $N<Zm$ and $e^cZm\le2N$. Thus there are at most $(\lfloor L/c\rfloor+1)^2$ boxes. The mesh is chosen from the boundary tolerance before sending $N$ to infinity. This differs from the shrinking mesh in the draft. The weaker per-box saving $L^{-8}$ suffices in this formulation.

The kernel is defined directly by the reduced real cosine formula, summing the lifted intervals around reduced fractions with multiplicity. [ArcSeparation](Chowla/Analysis/ArcSeparation.lean) proves eventual disjointness, including distinct integer translates, on every nonempty divisor slice. The integral identity with the manuscript's torus union would still need a proof if used. The present transfer uses only the sum. The estimates in §§4–8 must apply to these precise coefficients, intervals and kernel.

### General transfer inputs

For comparison, the general theorem `Chowla.twoPointChowla_of_budget` uses a single family $A(N)$ with three requirements.

| Lean input | Mathematical requirement |
|---|---|
| `MassLowerBound A` | Eventually the reciprocal mass $V$ is positive and at least a fixed positive multiple of the number of choices. |
| `Tendsto (fun N => (A N).varianceBudget N) atTop (𝓝 0)` | The shift-independent upper bound on the relative variance tends to zero. |
| `∀ h, 0 < h → CofactorEstimate A h` | For each fixed positive shift, the signed cofactor test is $o(N)$ uniformly over choices and all bounded real row weights. |

The second requirement is explicit. With $D$ tagged divisors and $C=\sum_{d,e}1/\operatorname{lcm}(d,e)-V^2$, the bound is

$$
\frac{NC+(D+V)^2}{NV^2}.
$$

The alternative theorem `twoPointChowla_of_estimates` allows a different family for each shift and assumes convergence of the actual relative variance. Both theorems are implications. Neither invokes Hughes's cofactor theorem, an ordinary correlation theorem, or an unproved project axiom.

## Review

See [TODO.md](TODO.md) for the outstanding mathematics. [Audit.lean](Audit.lean) prints the target and transfer theorem types. It checks every declaration imported from the project modules against the allowlist `propext`, `Classical.choice`, `Quot.sound`. [Tests.lean](Tests.lean) checks the exact conditional theorem type, endpoints, prime multiplicity, shared shifts, determinant signs, the cutoff and local line counts. The numerical scripts in the parent directory are separate sanity checks. They do not discharge any Lean hypotheses.
