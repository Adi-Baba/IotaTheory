# Affine Correlations and Progression Reduction

## Paper 3 — exact structure of off-diagonal sums and quantified sufficient input

**Status:** Working paper. Proves two unconditional exact lemmas and two conditional
sufficient theorems with exact uniformity thresholds. The hypotheses themselves are
unproved; no Chowla conclusion drawn. Builds on Papers 1–2; notation follows them.
R_{p,q,h}(X)=Σ_{m≤X} λ(pm+h)λ(qm+h) throughout.

## 1. Goal

Paper 1 isolates off-diagonal sums R_{p,q,h} as the remaining barrier (Sections 21, 27,
28, 30). This paper gives their exact arithmetic shape, collapses divisor pairs to
smaller shifts (induction-ready), and quantifies precisely which uniform input would
suffice — globally (δ>1/3) and within blocks (any δ>0).

## 2. Exact affine-to-progression identity

**Lemma P.** Let p<q be primes, h≥1, X≥1. Put Q=pq, r=ph, H=h(q-p)>0. Then

R_{p,q,h}(X) = Σ_{1≤j≤X} c_H(Qj+r),  c_H(t)=λ(t)λ(t+H).

**Proof.** n_j=Qj+r=pqj+ph=p(qj+h), so λ(n_j)=λ(p)λ(qj+h)=-λ(qj+h).
Also n_j+H=pqj+ph+hq-hp=pqj+hq=q(pj+h), so λ(n_j+H)=-λ(pj+h).
Product λ(n_j)λ(n_j+H)=λ(pj+h)λ(qj+h), the R-summand at m=j, since
λ(p)λ(q)=(+1). Summation over integers j≤X is bijective. All arguments are
positive. ∎

Reading: each affine correlation equals an ordinary correlation at shift H,
sampled along one residue class mod Q. Cost of using it: moduli Q≤(max prime)²
and shifts H≤h·(max prime) both grow with N (in Paper 1 range Q≤N^{1/2},
H≤hN^{1/4}). Fixed-form theorems do not apply; see Section 5.

## 3. Divisor-pair collapse (unconditional)

**Lemma D.** Let p<q be primes with p|h and q|h. Put a=h/p, b=h/q (integers,
a>b≥1). Then R_{p,q,h}(X)=T_{a-b}(X+b)-T_{a-b}(b). Hence
|R_{p,q,h}(X)|≤|T_{a-b}(X+b)|+b.

**Proof.** pm+h=p(m+a), so λ(pm+h)=λ(p)λ(m+a)=-λ(m+a); likewise for q with b.
Signs multiply to +1. Thus R=Σ_{m≤X}λ(m+a)λ(m+b)=Σ_{m≤X}c_{a-b}(m+b),
a tail of an ordinary correlation sum. ∎

Inductive reading: s=a-b<h, so in a proof by induction on h (Chowla assumed
below h), every divisor pair contributes o(X). For fixed h only finitely many
such pairs exist. The remaining core has at least one prime ∤h.

## 4. Quantified sufficient uniform input (conditional)

Fix h≥1 and the Paper 1 range P_N={p≤N^{1/4}}, σ_N=Σ1/p, Y=N^{1/4}.
Assume a uniform power saving with constants C, δ>0, X_0 independent of pair:

|R_{p,q,h}(X)| ≤ C·X^{1-δ}  for all distinct primes p,q and X≥X_0.   (★)

For large N every N/q≥N^{3/4}≥X_0, so (★) applies to all pairs used below.

**Theorem S(a) (global).** If (★) holds with δ>1/3, then
E_{P_N,h}(N)=Σ_{p<q}|R_{p,q,h}(N/q)|=o(Nσ_N²). Hence C_h(N)→0 by Paper 1,
Proposition 6 / Section 27.5.

**Proof.** E≤Σ_{p<q}C(N/q)^{1-δ}=CN^{1-δ}Σ_qπ(q)q^{δ-1}
≤CN^{1-δ}Σ_{q≤Y}q^{δ}≤CN^{1-δ}Y^{1+δ}=CN^{5/4-3δ/4}.
Ratio to Nσ_N² is N^{1/4-3δ/4}/σ_N²→0 iff δ>1/3. ∎

**Theorem S(b) (blocks).** If (★) holds for within-block pairs with any δ>0,
then η_{P_N^*,h}(N)→0. Hence C_h(N)→0 by Paper 1, Theorem 13.

**Proof.** In block [a,2a): for 0<δ≤1, E_j≤(k_j²/2)·C(N/a)^{1-δ} since
q≥a. Thus e_j=2aE_j/(Nk_j²)≤C·N^{-δ}a^{δ}≤C·N^{-3δ/4} (a≤N^{1/4}),
uniformly in j. For δ≥1 use |R|≤C: e_j≤Ca/N≤CN^{-3/4}→0. Either way the
weighted mean η→0. ∎

The block version removes pair-counting loss exactly: any δ>0 suffices there,
versus δ>1/3 globally. No hypothesis of Theorem S is proved here.

## 5. Strength audit and conclusion

Lemma P shows the affine input needs uniformity over moduli Q≤N^{1/2} and
shifts H≤hN^{1/4} — stronger than fixed-shift Chowla, not weaker. Tao's
logarithmic theorem is inapplicable (ordinary average, growing forms).
Lemma D removes divisor pairs from the core via induction on h.
Theorem S pins sufficient thresholds (δ>1/3 global, δ>0 in blocks).

| Premise | Used where | Limitation |
|---|---|---|
| Distinct primes p,q; λ(p)=λ(q)=-1 | Lemma P sign cancellation | Needs primality for exact +1 |
| p,q\|h | Lemma D collapse | Finite set for fixed h |
| Uniform (★) with δ>1/3 | Theorem S(a) | Unproved; strong uniformity |
| Uniform (★) in blocks, any δ>0 | Theorem S(b) | Unproved; weaker but still open |
| N/q≥X_0 eventually | Both theorems | Asymptotic only |

The affine route reorganizes rather than shrinks the problem; induction plus
blocks localize it. No cancellation estimate is supplied here.

## End of Paper 3 (working draft)
