# Formalization ledger

The most specific implication is [twoPointChowla_of_arcs](Chowla/Analysis/ArcKernel.lean). The target is ordinary two-point Liouville Chowla. A checked box means the named result compiles.

## Next milestone

Prove [MajorEstimate and MinorEstimate](Chowla/Main/ComparisonEstimate.lean) for the explicit `arcKernel h`. Both must use the same kernel, for each fixed positive shift. The [README](README.md#exact-open-estimates-and-conventions) records the exact mesh and quantifiers. The formalization uses the reduced interval sum directly. For the major term, establish the three-factor Dirichlet polynomial estimate (8) and derive the required cosine sum bound. For the coprime discrepancy, connect the shifted determinant to the joined-list operator and prove the actual counting lemma (17).

The independent arithmetic steps below establish the mass and variance estimates used in [Paper 10 §4](../Paper10_Excluding_Prime_Block_Concentration.md#4-divisor-variance-and-the-proof-of-exclusion). The full asymptotic formula for the prime reciprocal sum is unnecessary here.

## P0 and P1 — Definitions and transfer

- [x] Use Mathlib's Liouville function and prove its real multiplicative and sign identities.
- [x] Define the ordinary Iota limit and `TwoPointChowla` at every fixed positive shift.
- [x] Pass from dyadic means to all prefixes, including odd cutoffs.
- [x] Prove the exact shifted-divisor substitution and the cofactor identity.
- [x] Prove duality between absolute row sums and bounded real tests.
- [x] Prove the finite Cauchy–Schwarz error and normalized transfer.
- [x] Prove the conditional implication for the actual bands at $K=1024$.

## P2 — Bands, variance and extraction

- [x] Define the prime intervals, cutoff, subsets and products in [MovingBands](Chowla/Arithmetic/MovingBands.lean). Prove enough indices are eventually eligible for every fixed $K$.
- [x] Prove band separation, uniqueness of factor choices and factorization of reciprocal mass.
- [x] Count shifted multiples with exact endpoints and bound the rounding error by one per divisor.
- [x] Prove the finite variance inequality in [Overlap](Chowla/Arithmetic/Overlap.lean). Prove coprime pairs have zero covariance contribution.
- [x] Establish the [two-sided reciprocal prime mass bound](Chowla/Arithmetic/PrimeMass.lean) and discharge `BandLower`.
- [x] Bound intersecting choices by $F^2 K^2/B$. Bound [common-band contributions](Chowla/Arithmetic/BandOverlap.lean) by summing the gcd against each band independently.
- [x] Bound the tagged count by $V N^{1/4}$ eventually and prove convergence of [the variance bound](Chowla/Arithmetic/Budget.lean) for every fixed positive $K$.
- [x] Prove the [prime extraction](Chowla/Arithmetic/PrimeExtraction.lean) sign identity and the finite squared replacement error, including repeated prime factors.
- [x] Count one- and two-prime congruences in [ExtractionMoments](Chowla/Arithmetic/ExtractionMoments.lean) and prove Paper 11 (2).
- [x] Prove mass growth and separation for fixed exponents. Sum the [extraction error](Chowla/Arithmetic/ExtractionError.lean) and derive (1) from (3) in [Extracted](Chowla/Main/Extracted.lean).
- [x] Bound both product-boundary strips, count cofactor support, and derive (3) from the [fixed-mesh version of (5)](Chowla/Main/BoxEstimate.lean).

## P3 and P4 — Determinants and paths

- [x] Establish the coprime determinant equivalence and a counterexample without coprimality in [Comparison](Chowla/Determinant/Comparison.lean).
- [x] Prove the [box identity](Chowla/Determinant/BoxComparison.lean), [shared-prime count](Chowla/Determinant/SharedFactors.lean) and [both terms of the correction](Chowla/Determinant/PairBounds.lean) in (7).
- [x] Define an explicit [cosine kernel](Chowla/Analysis/ArcKernel.lean). Prove the size, support, symmetry, shift divisibility and [scaled discrepancy formula](Chowla/Determinant/Frequency.lean).
- [x] Prove the local kernel equation, exact fiber sizes and nonuniform probability (16) in [RootCounting](Chowla/Determinant/RootCounting.lean).
- [ ] Prove (17) by counting the incomplete interval in the inverse coordinate, then the joint congruence classes. Retain both endpoint errors.
- [x] Prove product weights for prescribed lines, incompatibility of conflicting requests and the weighted summation of counting errors in [PathTransfer](Chowla/Determinant/PathTransfer.lean).
- [ ] Define joined lists and arithmetic states. Formalize the shifted coordinate map, determinant transport, primitivity and the transported ratio.
- [ ] Prove the full comparison of closed paths with the product model in (18), including the number of boundary cells and uniform error at growing moment order. Prove (19) for deleted endpoints.

## P5 and P6 — Operators and moments

- [x] Verify the one-coordinate centered energy split for biased weights in [Decomposition](Chowla/Operators/Decomposition.lean).
- [x] Prove the finite real [weighted Schur test](Chowla/Operators/SchurBounds.lean).
- [x] Prove the [restricted trace inequality](Chowla/Operators/Trace.lean) for real Gram matrices with arbitrary intermediate coordinate sets.
- [ ] Construct the full tensor decomposition and prove the component formula (21), including the changing sets of mean-zero variables.
- [ ] Prove the lattice reduction (22), the Fourier bound (24), the separation test and constrained Schur estimates (25).
- [ ] Prove the moment estimate (20) and bound the degree of the actual matrix power. Use the restricted trace and spectral interpolation to derive (26)–(27).

## P7 — Analytic estimates and final audit

- [x] Prove a finite [major-arc energy split](Chowla/Analysis/MajorArcs.lean) and the exact [square decomposition](Chowla/Analysis/MinorArcs.lean), including the shared-factor correction.
- [x] Establish [strict separation of all integer translates of the rational arcs](Chowla/Analysis/ArcSeparation.lean) on every nonempty divisor slice.
- [ ] Supply the Dirichlet polynomial estimates used in [Paper 11 §4](../Paper11_Prime_Extraction_and_the_Cofactor_Estimate.md#4-major-arcs). Track any external analytic inputs as explicit parameters until proved.
- [ ] Prove the large-value count, character reduction, Mellin separation and truncation estimates. Establish the actual major-arc bound.
- [x] Assemble the comparison implication (7) to (5) with a proved common-factor error. Check the conditional theorem against the ordinary unweighted statement in [Tests](Tests.lean).
- [ ] Discharge `MajorEstimate (arcKernel h)` and `MinorEstimate h (arcKernel h)` for every fixed positive shift. Apply `twoPointChowla_of_arcs` without any explicit analytic hypotheses.
- [x] Run `./check.sh` and `lake env leanchecker Chowla` on the conditional package.
- [ ] Run `./check.sh` and inspect the unconditional theorem with `#print axioms`. An axiom report by itself does not eliminate an explicit hypothesis.

## Proof rules

Keep unfinished statements here. Use no proof holes, project axioms or assumptions equivalent to the conclusion. Record every external hypothesis in the relevant theorem type. Keep the cofactor theorem and ordinary Chowla out of the analytic inputs.
