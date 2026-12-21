# Affine Estimates and Triple Extensions

## Paper 5 — unconditional affine subsequence cancellation and slope-(1,1,γ) closure

**Status:** Working paper. Proves: (i) slope pattern (1,1,γ), γ≥3, admits no formal
identity (with (1,1,2) already closed in Paper 4); (ii) an unconditional
logarithmic affine estimate via Tao's theorem, hence liminf |R|/X=0 per fixed
pair and joint subsequences for finite pair sets; (iii) a 4-term cyclic-pairing
degeneracy lemma. Hypotheses for full Chowla remain unproved.

## 1. Goal

Paper 4 closed linear triples to slope 2 and left γ≥3 open with explicit drop
conditions. This paper closes the (1,1,γ) family for all γ≥3, supplies the first
unconditional affine estimate of this project (logarithmic + subsequence), and
opens the 4-term formal search with a cyclic degeneracy result.

## 2. Slope pattern (1,1,γ) impossible for γ≥3

A,B have slope 1 (content 1 always; no cofactors). C,C' have slope γ≥3 and are
distinct. If either has content 1, it is a primitive of strictly maximal slope
(twin sources: the other C-form is distinct; A/B originals and cofactors have
slope ≤1<γ) and appears once — fail. Hence contents d,d'≥2. Cofactors F,F'
have slopes γ/d,γ/d' and are distinct (equality would force C constant, as in
Paper 4, Section 7).

F needs a twin of slope γ/d. Sources: A/A'/B/B' (slope 1), A/B cofactors
(none exist), F' (distinct). If γ/d>1, no source exists — fail. Thus d=γ (and
likewise d'=γ), forcing γ|c₀ and γ|c₀+h, hence γ|h; otherwise fail. Then F,F'
have slope 1 and differ by h/γ.

Now six slope-1 forms {F,F',A,A',B,B'} need a perfect equal-matching. F pairs
with G in the pool (F' is distinct from F). F' pairs with G'≠G, and G'-G=±h/γ.
Pool pairs {A,A'},{B,B'} differ by h≠±h/γ (γ≥3) and cannot host F,F'. So
{G,G'} is one of {A,B},{A',B'},{A,B'},{A',B} with difference ±h/γ, and the two
remaining pool forms must be equal (else single — fail). Equal non-degenerate
pool pairs are only shifted type: A=B' (a₀=b₀+h) or A'=B (a₀+h=b₀); A=B or
A'=B' would be base repeats (degenerate, excluded). Check each {G,G'}:
{A,B}: remainder {A',B'} equal forces a base repeat — fail. {A',B'}: remainder
{A,B} equal forces a base repeat — fail. {A,B'}: remainder {A',B} equal forces
b₀=a₀+h, but then {G,G'}={A,B'} differs by (b₀+h)-a₀=2h≠±h/γ — contradiction,
so F,F' could not pair there — fail. {A',B}: remainder {A,B'} equal forces
a₀=b₀+h, but then {G,G'} differs by -2h≠±h/γ — fail. All cases fail. ∎

## 3. Unconditional logarithmic affine estimate and joint subsequences

Fix distinct primes p,q and h≥1. Tao's theorem (Paper 1, Section 16.1) applied
to forms (pn+h),(qn+h) (determinant h(p-q)≠0) gives, with ω(x)=x,

Σ_{1<n≤x} λ(pn+h)λ(qn+h)/n = o(log x).

Hence the logarithmic average of R_{p,q,h} tends to 0. Paper 1, Theorem 3
(bounded real sequence) yields 0 in the cluster set of ordinary averages:

liminf_{X→∞} |R_{p,q,h}(X)|/X = 0  for every fixed pair (p,q) and h.

**Corollary (joint subsequence).** For any fixed finite set of pairs, some
X_j→∞ gives R_{p,q,h}(X_j)/X_j→0 for all pairs simultaneously (nested
subsequences: each pair's convergent subsequence contains the next; finiteness
closes it).

Labels: subsequence-only; different pairs a priori need different
subsequences before nesting; no uniformity over growing sets; does not imply
Chowla. This is the first unconditional affine cancellation of this project.

## 4. Four-term cyclic pairing forces degeneracy

Consider four distinct bases A,B,C,D of common slope s with the cyclic
shifted-pairing pattern (A,B'),(B',C),(C,D'),(D,A') (primes denote +h shift).
Equal polynomials force equal intercepts: a₀=b₀+h, b₀+h=c₀, c₀=d₀+h,
d₀+h=a₀. The first two give a₀=c₀, i.e. A=C as polynomials — a base repeat. Then c(A)c(C)=1 and the
product reduces to c(B)c(D), varying, not constant. Hence no non-degenerate
formal identity uses this cyclic pattern. Other 4-term pairing patterns remain
open.

## 5. Audit and conclusion

| Premise | Used where | Limitation |
|---|---|---|
| Contents divide slope and intercept | Section 2 forced drops | Needs integrality throughout |
| Slope-1 forms have no cofactors | Sections 2–4 pool analysis | Leading coefficient 1 |
| Tao's log theorem for two forms | Section 3 | Logarithmic only; fixed pair |
| Nested infinite subsequences | Corollary | Finite pair sets only |
| Equal polys force equal intercepts | Section 4 | Same-slope prerequisite |

Closed: (1,1,γ) for all γ≥3. New unconditional affine facts: per-pair
liminf zero and finite joint subsequences. Still open: (1,2,γ),(2,2,γ) γ≥3
families, other 4-term patterns, uniform power saving, Chowla itself.

## End of Paper 5 (working draft)
