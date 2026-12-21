# Egyptian Necessity: Uniform Triple Classification

## Paper 8 — every formal triple identity has Egyptian slopes, in one argument

**Status:** Working paper. Proves that any formal product-1 triple identity, with
arbitrary slopes, contents, and intercepts, forces min-slope reciprocal = sum of
the other two. No case analysis on slopes or contents; one matching argument,
one translation-kernel computation, one sign check. Subsumes Paper 4 Sections
3–6 and Paper 5 Section 2. Combined with Paper 6 capacity, the triple avenue is
closed for bounds.

## 1. Setup

Triple of distinct affine bases A,B,C with positive integer slopes α,β,γ and
integer intercepts (distinct bases; a base repeat reduces P to a single varying
c-value, not an identity). Six items: A,A',B,B',C,C' (prime = +h shift),
each yielding one primitive via content extraction. A formal identity induces
a perfect pairing (3 equal pairs). Equal polynomials have equal slopes.

## 2. Forced triangle

No loops: same-base pairs (A,A', or their cofactors) differ by a nonzero
multiple of h, hence never equal. No double edge: two pairs joining the same
base-pair consume all four of its items, stranding the third base's two items,
which differ and never pair — contradiction. Triple edge is count-impossible.
Each base is incident to exactly two pair-ends (two items, each used once),
with no loops or double edges: the base-projection is a simple 2-regular graph
on three vertices, i.e. a triangle. Exactly one pair joins each of
{A,B},{B,C},{C,A}.

## 3. Translation kernel and the Egyptian equation

Pair AB joins an A-form (shift i∈{0,1}, content e_A) with a B-form (shift j,
content e_B). Equality of primitives gives equal slopes α/e_A=β/e_B=:s and
(a₀+ih)/e_A=(b₀+jh)/e_B. Dividing by s: (a₀+ih)/α=(b₀+jh)/β — contents cancel.
Likewise (b₀+kh)/β=(c₀+lh)/γ and (c₀+mh)/γ=(a₀+nh)/α. Translation
(a₀,b₀,c₀)→(a₀+αt,b₀+βt,c₀+γt) shifts both sides of each equation by s·t, so the
direction (α,β,γ) lies in the kernel; the three equations are dependent, as
required. Subtracting and summing telescopes to

(i-n)h/α + (j-k)h/β + (l-m)h/γ = 0.

Each base's two forms are used once each, so {i,n}={j,k}={l,m}={0,1}; every
coefficient is ±1. Hence ε₁/α+ε₂/β+ε₃/γ=0 with εᵢ∈{±1}, h≠0 cancelling — a
pure slope condition, uniform over all contents and intercepts.

Order α≤β≤γ (triangle symmetric), so 1/α≥1/β≥1/γ. Up to overall flip the sign
patterns give: (+++): positive, impossible; (++-): forces s_γ=s_α+s_β,
contradicting s_γ≤s_α; (+-+): forces s_β=s_α+s_γ, contradicting s_β≤s_α;
(+--): 1/α=1/β+1/γ. Unique survivor. In particular equal slopes are
impossible (1=1+1 has no solution), and the two smaller slopes cannot be equal.

## 4. Uniform corollaries

Min slope α satisfies 1/α=1/β+1/γ. Hence: (1,1,γ),(2,2,γ) impossible for every
γ; (1,2,γ) forces γ=2; (α,α,γ) and (α,β,β)-with-α-min impossible unless doubling
(β=γ=2α). Paper 4 Sections 3–6 and Paper 5 Section 2 follow in one stroke.
The ladder (1,2,2) and Egyptian families (2,3,6),(2,4,4),(3,4,12),… satisfy the
slope condition; further intercept/divisibility analysis (Paper 6 sufficiency)
selects actual identities. Combined with Paper 6 packing dominance (Egyptian-γ
proves at most -(1-2/γ)N), no triple shape beats the ladder for bounds.

## 5. Audit and conclusion

| Premise | Used where | Limitation |
|---|---|---|
| Pairing from formal identity | Triangle forcing | Definitional |
| Differing shifted forms unequal | No loops/double edge | h≠0 |
| Contents cancel in normalization | Egyptian equation | Needs equal-slope pairing |
| Translation direction in kernel | Dependency | Holds for every valid pairing |

Triple classification complete at slope level in a single proof: Egyptian or
nothing. Remaining triple work is intercept/divisibility per Egyptian family
(finite per family, infinitely many families) — all packing-dominated by the
ladder regardless. Live targets unchanged: 4-term-minus, affine saving,
subset input, Chowla.

## End of Paper 8 (working draft)
