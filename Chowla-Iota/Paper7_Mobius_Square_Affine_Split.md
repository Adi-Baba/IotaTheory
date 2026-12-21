# Möbius-Square Decomposition of the Affine Sum

## Paper 7 — unconditional Type-I bound; twisted bilinear core isolated

**Status:** Working paper. Proves an exact Möbius-square identity for λ, uses it
to split R_{p,q,h} into a Type-I piece (unconditional o(X) by square-root
sparsity, uniform over q) and an exact twisted bilinear Type-II piece (open).
Global consequence: the Type-I part of E_{P_N,h} is o(Nσ_N²) unconditionally.
No Chowla conclusion drawn.

## 1. Goal

Paper 3 quantifies sufficient uniform input for the affine sums
R_{p,q,h}(X)=Σ_{m≤X}λ(pm+h)λ(qm+h); Paper 5 adds a logarithmic/subsequence
estimate. This paper attacks R directly and unconditionally: one piece falls to
elementary counting, the other is identified exactly as twisted Möbius–Liouville
bilinear sums.

## 2. Möbius-square identity

**Lemma.** For every n≥1, λ(n)=Σ_{ab²=n} μ(a).

**Proof.** Both sides are multiplicative in n: splitting d=d₁d₂, k=k₁k₂ across
coprime factors is bijective since squares split prime-wise. On prime powers
n=p^e, b=p^f requires 2f≤e; the summand μ(p^{e-2f}) is nonzero only for
e-2f∈{0,1}, giving 1 for e even (f=e/2) and -1 for e odd (f=(e-1)/2),
matching λ(p^e)=(-1)^e. ∎

## 3. Type-I bound (unconditional)

Fix p,q,h≥1 and X≥1. Put D_X=(loglog(3+X))² (→∞, o(X)). Split at a≤D_X:

R_I(X)=Σ_{m≤X} λ(pm+h) Σ_{a≤D_X, ab²=qm+h} μ(a).

**Theorem.** |R_I(X)| ≤ 2√((qX+h)D_X). Hence R_I(X)=o(X) for fixed p,q,h,
uniformly for qD_X=o(X), in particular q≤X^{1/4}.

**Proof.** Bound by absolute values: |R_I|≤Σ_{a≤D_X} #{b≥1 : ∃m≤X, ab²=qm+h}.
For fixed a, b²=(qm+h)/a≤(qX+h)/a, so at most √((qX+h)/a) values of b (the
congruence is ignored — overcounting is valid upward). Sum
Σ_{a≤D_X}a^{-1/2}≤2√D_X. Fixed p,q,h gives O(√(X loglog X))=o(X); the same
formula is uniform for q≤X. ∎

Squares are sparse: this is pure counting, no cancellation input used.

## 4. Type-II twisted core (exact, open)

R_{II}(X)=Σ_{m≤X} λ(pm+h) Σ_{a>D_X, ab²=qm+h} μ(a).
Assume q∤h (the paper's prime sets exclude prime divisors of h). Then
a>D_X forces b²=(qm+h)/a<(qX+h)/D_X=:S₀², and (b,q)=1 (else q|b gives
q|h, no solutions). For such b, a≡h(b²)^{-1} (mod q) with least positive
residue a₀(b)∈[1,q]; write a=a₀+qt. Then m=(ab²-h)/q=m₀+tb² with integer
m₀=(a₀b²-h)/q, and

R_{II}(X)=Σ_{b<S₀,(b,q)=1} Σ_{t} μ(a₀+qt)λ(A_b+B_b t),

with B_b=pb², A_b=pm₀+h, t ranging over a₀+qt>D_X and 1≤m₀+tb²≤X.
The b=1 piece alone, Σ_t μ(a₀+qt)λ(A_1+B_1 t), is a twisted
Möbius–Liouville sum along an arithmetic progression — itself Chowla-hard.
Type II inherits the full difficulty; no bound is claimed here.

## 5. Global consequence

For P_N={p≤N^{1/4}}, X=N/q, D_X≤(loglog(3+N))², qX≤N:

|R_I(N/q)| ≤ 2√((N+h)D_N) = O(√N loglog N) uniformly in q.

With at most Y²/2=N^{1/2}/2 pairs (trivial count, no PNT needed), total
Type-I contribution E_I(N)=O(N loglog(3+N))=o(Nσ_N²), since
σ_N²~(loglog N)². Hence E_{P_N,h}(N)=E_{II}(N)+o(Nσ_N²) unconditionally:
the square part of the bilinear barrier is proved negligible, leaving exactly
the twisted core of Section 4.

## 6. Audit and conclusion

| Premise | Used where | Limitation |
|---|---|---|
| Complete multiplicativity of μ, λ | Identity | Exact, no input |
| Square-root counting | Type-I bound | Needs D_X=o(X); uniformity needs q≤X |
| q∤h | Type-II shape (b,q)=1 | Divisor pairs handled in Paper 3 |
| Trivial pair count Y²/2 | Global consequence | Saves no logs; D=(loglog)² does the work |

Unconditional analytic progress: Type I stripped from R and from E.
Remaining: twisted AP sums Σ_t μ(a₀+qt)λ(A+Bt); uniform power saving;
Chowla itself.

## End of Paper 7 (working draft)
