# Capacity Dominance and the Egyptian Family

## Paper 6 — triple search closed for bounds; 4-term-minus is the live target

**Status:** Working paper. Proves a packing-capacity envelope for all product-+1
tuple identities (triples capped at -1/3 universally, lower for even h); exhibits
the infinite Egyptian identity family unifying the ladder; proves Egyptian
packings never exceed ladder bounds; isolates 4-term product-(-1) (cap -1/2 for
all even h) as the sole live tuple target. No Chowla conclusion drawn.

## 1. Packing-capacity envelope

**Theorem (capacity).** Let T₁,…,T_K ⊂ [1,N] be pairwise disjoint index tuples,
each with ∏_{n∈T_i} c_h(n)=+1 (hence each holds +1). Then P_h(N)≥K and
T_h(N)≥2K-N. Moreover, with m=|T_i| (assumed constant), e₀=min evens per tuple,
and Γ such that max(T_i)≥Γ·m_i for distinct positive integers m_i:

K ≤ N/m,   K ≤ ⌊N/2⌋/e₀ (if e₀≥1),   K ≤ N/Γ.

**Proof.** Disjointness: mK≤N; even slots: e₀K≤⌊N/2⌋; distinct m_i≤N/Γ give
K≤N/Γ. Each tuple contributes a distinct +1. ∎

**Corollary (tuple dominance).** Odd-tuple product-+1 identities with 2k+1 terms
(k≥1) cap at K≤N/(2k+1), i.e. at most -(1-2/(2k+1))N, decreasing in k: triple
-1/3, five-term -3/5, seven-term -5/7. Triples dominate all odd tuples for
bounds. Even-tuple product-+1 identities guarantee nothing (all-minus
allowed). Hence, beyond triples, only even-tuple product-(-1) can help lower
bounds: 2k-term -1 gives +1 per tuple (odd minus-count), cap K≤N/2k, best
-(1-1/k)N: 4-term -1/2, 6-term -2/3. Four-term-minus uniquely offers -1/2.

## 2. The Egyptian identity family

**Theorem (Egyptian triples).** Let α,β,γ≥1 integers with 1/α=1/β+1/γ, and let
h≥1 with α|h and β|h. For every m≥1, with c=c_h,

c(αm)·c(βm)·c(γm+(γ/β)h) = 1.

**Proof.** Write A=αm, B=βm, C=γm+(γ/β)h (integers since β|h).
c(A)=λ(α)λ(m)·λ(α)λ(m+h/α)=λ(m)λ(m+h/α), using α|h.
c(B)=λ(m)λ(m+h/β) likewise. C=γ(m+h/β), so λ(C)=λ(γ)λ(m+h/β).
C+h=γm+(γ/β)h+h=γm+h(γ+β)/β=γ(m+h/α), since (γ+β)/β=γ/α follows from
1/α=1/β+1/γ; α|h gives λ(C+h)=λ(γ)λ(m+h/α). Thus
c(C)=λ(m+h/β)λ(m+h/α). Product of the three: each of λ(m),
λ(m+h/α), λ(m+h/β) appears twice. ∎

Remarks. (1,2,2) is the ladder (needs no divisibility via its own pairing;
the content proof above covers h even). (2,3,6) with 6|h, (2,4,4) with 4|h, (3,6,6) with 6|h give new formal
identities, e.g. c(2m)c(3m)c(6m+12)=1 at h=6.
Egyptian slope triples are infinite ((k,k+1,k(k+1)) etc.), but all have
max coefficient Γ=γ≥3 unless (1,2,2).

**Proposition (Egyptian packing dominance).** Egyptian-γ packings prove at most
-(1-2/γ)N, never exceeding ladder bounds (-1/3 odd; -1/2 at v₂(h)=1).

**Proof.** Max index ≥γm with distinct m gives K≤N/γ (capacity theorem), so the
proven bound 2K-N is at most -(1-2/γ)N: γ=3 ties -1/3, γ>3 worse. Even-slot
counting (≥2 evens per triple at even h, as in (2,3,6)) caps further at -1/2,
with range N/γ binding first for γ>4. Ladder attains its caps. ∎

## 3. Four-term-minus: the live target

Product -1 over four terms forces an odd minus-count, hence ≥1 plus per tuple.
Capacity gives K≤N/4, i.e. at most -N/2 — the only tuple shape beating -2/3
for v₂(h)≥2 and matching -1/2 everywhere at even h. Requirements for -1/2:
a formal 4-term product-(-1) identity whose tuples are not all-even
(all-even would cap at K≤N/8, i.e. -3/4) and packable at positive density.
Paper 5, Section 4 rules out the cyclic shifted-pairing pattern (forces a base
repeat). Open patterns: two disjoint shifted pairs, three-plus-one structures,
and mixed content drops. No 4-term-minus identity is exhibited here.

## 4. Audit and conclusion

| Premise | Used where | Limitation |
|---|---|---|
| Disjoint tuples, product +1 each | Capacity theorem | Counting only; no arithmetic |
| 1/α=1/β+1/γ; α\|h, β\|h | Egyptian family | Sufficient divisibility, not necessary |
| Max index ≥Γm, distinct m | Dominance proposition | Upper envelope, not achievability |
| 4-term -1 with mixed parity | Live target | No identity exhibited |

Closed for bounds: all triples (ladder optimal; Egyptian and higher-slope
families packing-dominated), all odd tuples (density-dominated), even-tuple
+1 (no guarantee). Live: 4-term product-(-1) with mixed parity; uniform affine
saving; subset-uniform input; Chowla itself.

## End of Paper 6 (working draft)
