# Linear Triple Shapes and Subset Uniformity

## Paper 4 — classification of formal three-term identities up to slope 2

**Status:** Working paper. Proves that no formal product-1 triple exists outside the
translated ladder for base slopes ≤2, via a uniform matching-parity argument. Higher
slopes reduced to explicit drop conditions (open). Also proves subset uniformity is
independent of global cancellation. No Chowla conclusion drawn.

## 1. Goal

Paper 2, Section 5.1 shows multiplier shape (n,kn,kn+h) forces k=2. This paper
classifies all triples of distinct affine base forms by slope pattern, closing every
pattern with max slope ≤2. A new even-compatible triple must therefore use max slope
≥3 (with forced content drops) or non-linear indices.

## 2. Formal framework

Triple of distinct affine forms A(n)=αn+a₀, B(n)=βn+b₀, C(n)=γn+c₀ with
1≤α≤β≤γ integers and a₀,b₀,c₀≥0 integers. Bases distinct as polynomials (else
P(n)=c(third) varies; degenerate cases excluded). Put
P(n)=c(A)c(B)c(C), c(X)=λ(X)λ(X+h), h≥1 fixed.
Six λ-forms: A,A+h,B,B+h,C,C+h (writing X+h for X(n)+h).

Reduction: F=un+v (u≥1) has content d=gcd(u,v) (d≥1); λ(F)=λ(d)λ(F/d) with F/d
primitive. Fully reduce: P=σ₀·∏λ(F_i), σ₀=±1. P formally constant iff every
distinct primitive appears evenly (then P≡σ₀); otherwise formally non-constant.
Equal primitives pair regardless of content (λ(F)²=1).

**Lemma (maximal-once).** If a max-slope original form is primitive (content 1),
its primitive appears exactly once, so no formal identity exists.

**Proof.** Let C have slope γ maximal and content 1; its primitive is C itself.
Another original F₀ yielding primitive C satisfies F₀=eC for integer e≥1, so
slope(F₀)=eγ≤γ, forcing e=1 and F₀=C. No other source exists. ∎

Consequence: in any formal identity, every max-slope original form is
non-primitive (content ≥2). If C,C' both have content ≥2, their cofactors have
strictly smaller slope. Equal cofactors from distinct originals with equal
contents imply equal originals (X/d=Y/d iff X=Y).

## 3. Slope pattern {1,1,1} impossible

All six forms have slope 1 and content 1 (leading coefficient 1); primitives are
themselves. Pairing needs a perfect matching by equal polynomials. Same-base
pairs (A,A') never equal (differ by h≠0). Base repeats (A=B) are degenerate,
excluded. Every valid edge joins distinct bases with intercepts differing by
exactly ±h (e.g. A'=B iff b₀=a₀+h). Each base occurs in exactly two forms, so
degrees force no double edge (two edges between A,B would give +h and -h).
Hence edges form a triangle on {A,B,C}, giving ±h±h±h=0 around the cycle, i.e.
±1±1±1=0 — impossible. (Double edges would need +h and -h simultaneously;
triple edges cannot be disjoint on four forms.) ∎

## 4. Slope pattern {1,1,2} impossible

C,C' have slope 2; rest slope 1. C=C' never (differ by h). If C has content 1,
C is primitive of strictly maximal slope unless C' also has slope-2 primitive;
C' with content 1 differs from C, so each appears once — fail. If exactly one
of C,C' has content 1, it appears once — fail. Hence both have content 2 (in
particular h even and c₀ even; otherwise instant fail by the same counting).

Cofactors F,F' have slope 1 and differ by h/2. The remaining pool
{A,A',B,B'} consists of h-separated pairs. F cannot equal F'. So F,F' need
partners G,G' in the pool with G'-G=±h/2. The pool's own ±h/2-separated pairs
(if any) are among {A,B},{A',B'},{A,B'},{A',B}, forcing base intercepts to
differ by ±h/2. Whatever {G,G'} is chosen, the two remaining pool forms differ
by ±h/2≠0 (same difference structure), hence are distinct and single — fail.
Pairs {A,A'},{B,B'} differ by h≠±h/2 and cannot host F,F' at all. All cases
fail. ∎

## 5. Slope pattern {1,2,2} forces the translated ladder

Top forms B,B',C,C' (slope 2). Coincidence subcases (equal polynomials,
non-degenerate):

(i) B'=C (b₀+h=c₀). Pair removed. Remaining B,C': B needs a twin (slope-2
equal poly): only C' qualifies (A slope mismatch), but B=C' gives b₀=c₀+h,
contradicting c₀=b₀+h unless h=0. So B must drop: 2|b₀. Then C'=2n+c₀+h has
even intercept, drops too. Cofactors n+b₀/2, n+(b₀+2h)/2 differ by h and pair
with A,A' (differ by h): b₀/2=a₀ gives triple A=n+a₀, B=2n+2a₀,
C=2n+2a₀+h — the ladder translated by a₀. Sign λ(2)²=+1. If b₀ odd, B is
primitive-once — fail. So (i) yields ladder or nothing.

(ii) B=C' (b₀=c₀+h). Pair removed. Remaining B'=B+h, C differ by 2h. Each
needs a twin or drops: twins would be further coincidences, exhausted here, so
both drop (else primitive-once fail; h odd gives both-odd intercepts, hence
two distinct primitives — fail). So h even, cofactors differ by h, pair with
A,A': (b₀-h)/2=a₀ gives b₀=2a₀+h; triple A=n+a₀, B=2n+2a₀+h, C=2n+2a₀ —
the ladder reordered. Sign +1. Hence (ii) yields ladder or nothing.

(iii) B=C or B'=C' as polynomials: base repeat, degenerate (P reduces to a
single c-value, varying) — excluded.

(iv) No coincidence: all of B,B',C,C' drop (else primitive-once fail; needs h
even and even intercepts). Four slope-1 cofactors plus A,A'. Cofactor equality
implies original equality (uniform content 2), so no two cofactors are equal.
Each cofactor must therefore equal A or A' — four items, two slots, and any
slot taking two forces equal cofactors, contradiction. Fail.

Thus {1,2,2} admits exactly the translated ladder (up to order), with formal
value +1. (Swapped cofactor assignments give h=-h and fail.) ∎

## 6. Slope pattern {2,2,2} impossible

All six forms have slope 2. Equal polynomials force equal intercepts; same-base
pairs (A,A') never equal. Base repeats (A=B) are degenerate, excluded.

h odd: intercepts in each ±h pair have opposite parity, so exactly three of the
six intercepts are odd. Odd intercept means content 1, i.e. primitive slope-2
forms; there are three — odd count — so at least one appears once. Fail.

h even: each ±h pair shares parity; bases may differ. Pair up equal
polynomials maximally (size-3 classes force a base repeat, hence degeneracy,
excluded; same-base pairs never equal). Let k count the disjoint shifted-type
pairs. The 6-2k leftovers are pairwise distinct and distinct from paired forms.
Any leftover primitive (content 1) appears once — fail. Hence all leftovers
have content 2, giving distinct slope-1 cofactors (uniform content 2 makes
cofactor equality equivalent to original equality). With no slope-1 originals
present, each cofactor appears once — fail — unless no forms remain, i.e. k=3:
a perfect equal-matching. Its edges join distinct bases (loops impossible, base
repeats excluded), each forcing base intercepts ±h apart. With each base
incident to two edges and no double edge (two edges between one pair would
force +h and -h), the edges form a triangle, giving ±h±h±h=0, i.e. ±1±1±1=0 —
impossible. All paths fail. ∎

## 7. Higher slopes: forced drops and open conditions

Let γ≥3. By the maximal-once lemma, C,C' both have content ≥2; cofactors have
slope ≤γ/2<γ and are distinct (F=F' would force C constant). Each cofactor needs
a twin of equal slope: suppliers are originals of that slope or further
cofactors. In particular γ/d and γ/d' (d,d' the contents) must occur as some
form's slope divided by its content. This cuts the possibilities to explicit
Diophantine conditions per (α,β,γ,d,d',partner-pattern) — finitely many per
slope triple but infinitely many triples (e.g. (2,k,2k) with d=2 needs twin
B-intercepts c₀/2=b₀, then F' at slope k with difference h/2 against h-pairs,
which fails as in Section 4; other families need individual analysis). The
uniform killers of Sections 3–6 (triangle parity, pigeonhole, maximal-once) do
not close γ≥3 in one stroke. A new even-compatible triple, if linear, lives
here: max slope ≥3 with content drops at every level and exact intercept
matching. This finite-per-triple but infinite-family analysis is left open.

## 8. Subset uniformity is independent of global cancellation

**Proposition.** Global Cesàro cancellation does not imply subset-uniform
cancellation for bounded sequences, even along arbitrarily long intervals.

**Proof.** Spikes S=∪_{k≥1}[k³,k³+k] (disjoint; density O(N^{2/3})=o(N)).
Put a_n=1 on S and a_n=-1/log(n+2) off S (|a_n|≤1). Global average tends to 0
(spikes negligible, background →0). On S the average is identically 1, and S
contains intervals of length k→∞. ∎

Consequence: the pair-bootstrap subset input (Paper 3, Section 5.3) is genuinely
independent — it cannot follow from any global Chowla-type bound. Liouville-
specific subset control remains open.

## 9. Audit and conclusion

| Premise | Used where | Limitation |
|---|---|---|
| Distinct bases; h≠0 | All sections | Degenerate triples excluded (varying, not constant) |
| Formal rules only (contents, pairing) | Sections 2–6 | Non-formal identities not ruled out |
| Equal-slope pairing necessity | Triangle arguments | Needs exact polynomial equality |
| Spike construction, density o(N) | Section 8 | Logical point only; not Liouville |

Linear triples with max slope ≤2 are closed: only translated ladders (value +1).
Even -1/3 needs max slope ≥3 with drops, non-linear indices, or subset input.

## End of Paper 4 (working draft)
