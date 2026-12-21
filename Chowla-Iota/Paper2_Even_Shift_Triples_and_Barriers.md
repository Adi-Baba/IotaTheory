# Even Shifts: Optimal Triple Bounds, Method Barrier, and New Exact Relations

## Paper 2 — one-sided Liouville correlation bounds at even shifts

**Status:** Working paper. Proves unconditional one-sided bounds for even shifts, a matching
method barrier for the multiplier-triple family, and new exact chain relations. No proof of
Chowla claimed. Complements Paper 1, which gives liminf ≥ -1/3 for odd shifts (Theorem 14)
and leaves even shifts open (child collision).

Notation follows Paper 1: λ Liouville, c_h(n)=λ(n)λ(n+h) ∈ {-1,+1},
T_h(N)=Σ_{n≤N} c_h(n), C_h(N)=T_h(N)/N, P_h(N)=#{n≤N : c_h(n)=+1}.
All results hold for every completely multiplicative f: ℕ→{-1,+1} in place of λ; only
f(2)²=1 and sign values are used unless stated.

## 1. Prior state

Paper 1, Section 29: identity c_h(n)c_h(2n)c_h(2n+h)=1 for all h; disjoint packing for odd h;
liminf C_h(N) ≥ -1/3 for odd h. For even h both children are even; parents differing by h/2
share a child. An earlier scaling reduction gave liminf ≥ -(1-1/(3·2^{t-1})), t=v_2(h).
This paper improves that bound, closes the multiplier-triple method at its optimum, and
opens the attack on new identities.

## 2. Single-stage residue packing

**Theorem A.** Let h≥2 be even, t=v_2(h)≥1, h=2^t·h_odd with h_odd odd. For every N≥1,

T_h(N) ≥ -(1-2^{-t})N - h - 4.

Hence liminf_{N→∞} C_h(N) ≥ -(1-2^{-t}).

**Proof.** The triple identity c_h(n)c_h(2n)c_h(2n+h)=1 holds for all n (complete
multiplicativity; Paper 1, Section 29.1). Each triple therefore holds +1.

Put M=⌊(N-h)/2⌋ and E={n≤M : n≡2^{t-1} (mod 2^t)} (empty if M<1).
Triples T_n={n,2n,2n+h} for n∈E lie in [1,N], since 2n+h≤N by eligibility.

Disjointness: write n=2^{t-1}u with u odd. Parent valuation v_2(n)=t-1.
Children satisfy 2n=2^t·u (v_2≥t) and 2n+h=2^t(u+h_odd) with u+h_odd even
(v_2≥t+1). Hence no parent equals any child. Same-type children agree only for
equal parents. Cross equality 2n_1=2n_2+h forces n_1-n_2=h/2=2^{t-1}h_odd; yet
n_1-n_2=2^{t-1}(u_1-u_2) with u_1-u_2 even, hence divisible by 2^t, while h/2
is not divisible by 2^t. Contradiction. Other cross case symmetric.

Count: K=|E|≥M/2^t-1 (one residue per full block; valid also when M≤0, both
sides nonpositive on the left). Each disjoint triple contributes a distinct +1,
so P_h(N)≥K. Thus T_h(N)=2P_h(N)-N≥2K-N≥-N+(N-h-1)/2^t-2, which implies the
stated finite bound for N>h; for N≤h it follows from T_h(N)≥-N since
N/2^t≤h+4. Divide by N. ∎

**Corollary.** h≡2 (mod 4) (t=1) gives liminf C_h(N) ≥ -1/2, with O(h) finite
error. The prior scaling route gave -2/3.

## 3. Staged half-density packing for all even h

**Theorem B.** For every even h≥2 and N≥1,

T_h(N) ≥ -2N/3 - C_0·h·L_N

for an absolute constant C_0, with L_N=1+⌊log_4 N⌋. Hence liminf C_h(N) ≥ -2/3.

**Proof.** Stage cutoff M≥h+2: k=⌊(M-h)/2⌋, j=⌊k/2⌋. Parent interval (j,k].
With d=h/2, select S={n∈(j,k] : ⌊(n-j-1)/d⌋ even} (alternating blocks of
length d). Same block differs by <d; different selected blocks differ by ≥d+1;
hence no two selected parents differ by exactly d. By the collision analysis
(children collide iff parents differ by ±d), triples over S are pairwise
disjoint. They lie above j (children ≥2j+2>k≥parents) and inside M
(2n+h≤2k+h≤M). Moreover |S|≥(k-j)/2-d.

Recurse on [1,j]. Stages satisfy M_{i+1}=j_i with M_i/4-O(h)≤M_{i+1}≤M_i/4,
so at most L_N nonempty stages. Summation mirrors Paper 1, Theorem 14:
total triples K≥N/6-O(h·L_N). Thus T_h(N)=2P_h(N)-N≥2K-N≥-2N/3-O(h·L_N).
Divide by N. ∎

**Combined even bound.** v_2(h)=1 → liminf ≥ -1/2 (Theorem A); v_2(h)≥2 →
liminf ≥ -2/3 (Theorem B beats Theorem A there).

## 4. Barrier: triple-family optimum for even h

For even h, every triple {n,2n,2n+h} uses two even slots. Hence any disjoint
packing has K≤⌊N/2⌋/2≤N/4. The following LP duality shows no weighting of these
triples beats -N/2 either.

**Proposition (method cap).** Fix even h. Consider weights w_n≥0 on eligible
n≤(N-h)/2 with per-index load a_m=Σ_{n∋m} w_n ≤1. Then T_h(N)≥-N+2W with
W=Σw_n, and W≤N/4 for every feasible weighting.

**Proof.** T_h(N)=Σc(m)=Σa_mc(m)+Σ(1-a_m)c(m)≥-W+Σ(1-a_m)(-1)=-W-N+3W,
using c(m)≥-1, 1-a_m≥0, and Σa_m=3W. Dual: minimize Σy_m subject to
y_n+y_{2n}+y_{2n+h}≥1 for every eligible n, y≥0. Weights y_m=1/2 on evens,
0 on odds are feasible (both children even), value ⌊N/2⌋/2≤N/4. Weak duality
bounds every primal W≤N/4. ∎

Theorem A attains the cap at t=1 (K≈N/4). Full -1/3 for even h therefore needs
an identity outside this triple family. The odd-shift -1/3 faces no such cap
(children split parity).

## 5. Attack: even-compatible identity

### 5.1 Multiplier-shape uniqueness (formal)

**Lemma.** Let k≥2 be an integer, h≥1. Using only λ(ab)=λ(a)λ(b), λ(a)²=1,
and divisibility of affine forms, the product c_h(n)c_h(kn)c_h(kn+h) reduces
to 1 for all n iff k=2.

**Proof.** Expansion gives λ(n)λ(n+h)·λ(kn)λ(kn+h)·λ(kn+h)λ(kn+2h)
=λ(k)λ(n+h)λ(kn+2h), using λ(kn)=λ(k)λ(n) and λ(n)²=1.
If k=2: kn+2h=2(n+h), so λ(kn+2h)=λ(2)λ(n+h), product λ(2)²λ(n+h)²=1.
Let k≠2. Write d=gcd(k,2h), k=d·k', 2h=d·m' with gcd(k',m')=1; then
kn+2h=d(k'n+m'). If k'>1, the cofactor k'n+m' is primitive and differs from
n+h in leading coefficient: product retains two distinct linear forms, each
once — formally nontrivial. If k'=1 (so k=d divides 2h), then
λ(kn+2h)=λ(k)λ(n+m') with m'=2h/k≠h (as k≠2); product λ(n+h)λ(n+m') has two
distinct primitive forms — formally nontrivial. ∎

Consequence: any new even-compatible triple identity must leave multiplier
shape (n,kn,kn+h). Candidates: mixed multipliers, non-linear index maps, or
relations spanning two shifts.

### 5.2 New exact chain relations

Telescoping of consecutive shifts gives, for all n,h,m≥1:

c_h(n)c_h(n+h) = c_{2h}(n),  ∏_{i=0}^{m-1} c_h(n+ih) = c_{mh}(n).

Doubling the multiplier gives a second triple family:

c_h(4n)c_h(4n+h) = c_h(2n),  i.e. c_h(2n)c_h(4n)c_h(4n+h) = 1.

For even h this family uses three even slots per triple (cap K≤N/6, bound
-2N/3 at best); uniform two-family LP weights do not beat Theorem B
(odd loads bind first). These relations are recorded as tools, not bounds.

### 5.3 Failed bootstrap, with reason

From c_{2h}(n)=-1, pair {c_h(n),c_h(n+h)} holds exactly one +1. Disjoint pairs
cover ~N/2 indices, suggesting P_h(N)≥Q_{2h}(subset). But Q_{2h} needs a
*lower* bound on minus-density of c_{2h} restricted to the paired subset;
global liminf bounds do not control subsets. Similarly, consecutive m-tuples
have product c_{mh}(n)≠1, so no unconditional +1 per tuple. Both routes fail
on subset control, not on algebra. Any bootstrap across shifts must supply
subset-uniform input.

### 5.4 Next targets

1. Non-multiplier triple shape with mixed-parity children at even h.
2. Subset-uniform minus-density input for the pair bootstrap.
3. Five-term product-1 relations: each yields +1 per 5-tuple (cap -3/5,
useful only if packable where triples are not).

## 6. Assumptions audit

| Premise | Used where | Limitation |
|---|---|---|
| Complete multiplicativity, sign values | Theorems A/B, cap, chain relations | No prime values or cancellation used |
| v_2(h) residue structure | Theorem A disjointness | Density 1/2^t; capped by Section 4 |
| Alternating-block selection | Theorem B | Density 1/2 per stage; O(h log N) error |
| Formal reduction rules only | Uniqueness lemma | Non-formal identities not ruled out |
| Subset-uniform density | Bootstrap (failed) | Missing; recorded as gap |

## 7. Conclusion

Even shifts now carry liminf ≥ -1/2 at v_2=1 and ≥ -2/3 elsewhere, with the
multiplier-triple method proved optimal at -1/2. Chain relations and a formal
uniqueness lemma channel the next attack: a genuinely new triple shape, or
subset-uniform input. No Chowla conclusion drawn.

## End of Paper 2 (working draft)
