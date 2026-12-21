# Prime extraction and the cofactor estimate

## Paper 11 — A proof attempt for (W) at the observed cutoff

**Status.** Research draft for review. We give a derivation of the qualitative estimate in [Paper 10, §3.2](Paper10_Excluding_Prime_Block_Concentration.md#32-a-qualitative-hypothesis-and-its-source) without invoking a cofactor theorem or an ordinary correlation theorem. The argument uses published Dirichlet polynomial estimates and adapts the determinant method of recent preprints. Its independence concerns the **input theorem**. The method owes a substantial debt to those papers. The full proof has not been independently refereed or formally verified. Section 10 describes the [Lean package](ChowlaLean/README.md) and its two outstanding analytic estimates.

### 1. Target and dependencies

Let $L=\log x$, $f=\exp(L^{1/12})$ and take the bands of Paper 10. For clarity, start at $w=L^{1/12}$, multiply $w$ by $64$ at each step, and use the primes in $(e^w,e^{8w}]$ while $8w\le L^{1/4}$. From these choose **any** $K=1024$ bands, renumbered in increasing order as $\mathcal P_1,\ldots,\mathcal P_K$, with left logarithmic endpoints $w_i$. Write

$$
V_i=\sum_{p\in\mathcal P_i}1/p,\qquad V=\prod_i V_i,\qquad
\mathcal D=\left\{\prod_i p_i:p_i\in\mathcal P_i\right\}.
$$

We use $V_i=\log 8+o(1)$ uniformly (Paper 10, §7), $\sum_{d\in\mathcal D}1/d=V$, and $d\le\exp(KL^{1/4})=x^{o(1)}$. All implied constants may depend on $K$ and the fixed positive integer $H$. Other dependencies are indicated where needed.

**Theorem proposed in this draft.** For $|\xi_p|\le1$, put $\xi(d)=\prod_{p\mid d}\xi_p$. Uniformly in the selected bands and these weights,

$$
\sup_{|\gamma|\le1}
\left|\sum_{\substack{d\in\mathcal D,\ r\ge1\\x<dr-H\le2x}}
   \xi(d)\gamma(r)\lambda(dr-H)\right|=o(x).
\tag{1}
$$

Here $\lambda(n)=(-1)^{\Omega(n)}$, with $\Omega$ counting prime factors with multiplicity. The supremum is over arbitrary complex functions of the cofactor. Choosing the phase of each row separately gives its absolute sum. In particular this formulation preserves the order of the absolute values in (W). Section 9 returns to the exact quantifiers of Proposition 5.

**Sources and division of labour.**

- The analytic input on multiplicative functions is [Matomäki, Shao, Tao and Teräväinen, Lemma 3.9(i),(ii), p. 50](https://arxiv.org/pdf/2204.03754#page=50), abbreviated MSTT. We use (i) with the trivial character and (ii) with their $r=1$.
- [Lü, Wang and Wu, §§4–5](https://arxiv.org/pdf/2610.20242v1#page=16) develop the determinant comparison, lists of primes, separation tests and Mellin argument. See also [Lichtman, §§8–11](https://arxiv.org/pdf/2611.28392v1#page=22) on moments and averaging over primitive vectors.
- [Hughes, §§4–8](https://arxiv.org/pdf/2612.15815v1#page=23) gives the undamped tensor argument, the treatment of a general shift and a stronger quantitative cofactor theorem. We adapt the operator argument explicitly. We use none of his Theorems 12, 24 or 28 as lemmas.
- The specialization here is to extract one prime on the **shifted** side by a variance estimate, keep it fixed at the root of a moment, and count complete periods in the long coordinate. This replaces an equidistribution input by an elementary count with a **nonuniform** distribution of lines. Sections 6–8 justify the change in measure. We also handle a whole product of band primes at once on the major arcs.

**Proof outline.** A prime $\ell\in(x^\epsilon,x^{1/4}]$ dividing $dr-H$ leaves a complementary factor of size at least $x^{3/4}$. Cauchy–Schwarz in $r$ produces a determinant equation. We compare it to a Fourier integral over small rational arcs. For the integral the long factor supplies cancellation. For the difference we take a high matrix moment. At the initial position of each closed path, the short coordinate is a prime, so elementary residue counting applies to the long coordinate. The key issue is to carry the resulting probabilities through the moment without paying a separate approximation error at every edge.

### 2. Extracting a prime without changing the cofactor

Fix $0<\epsilon<1/4$. Use the primes $\mathcal L=(x^\epsilon,x^{1/4}]\cap\mathbb P$ and write $S=\sum_{\ell\in\mathcal L}1/\ell$, $U(n)=\sum_{\ell\in\mathcal L}\mathbf1_{\ell\mid n}$. Thus $S\to\log(1/(4\epsilon))$ for fixed $\epsilon$. Eventually each $\ell$ is coprime to every $d$.

For each $d$, sum over $x<dr-H\le2x$. For a squarefree product $j$ of at most two primes in $\mathcal L$, including $j=1$, the number with $j\mid dr-H$ is $x/(dj)+O(1)$. Expansion of the square gives

$$
\sum_r (U(dr-H)-S)^2
=\frac{x}{d}\sum_{\ell\in\mathcal L}\left(\frac1\ell-\frac1{\ell^2}\right)
 +O_\epsilon(x^{1/2}).
\tag{2}
$$

The diagonal uses $1/\ell$, even for numbers divisible by $\ell^2$. Sum (2) over $d$ and apply Cauchy–Schwarz on the pairs $(d,r)$. Replacing $1$ by $U(dr-H)/S$ in (1) costs at most $xV/\sqrt S+o_\epsilon(x)$. Since $\lambda(\ell m)=-\lambda(m)$ even when $\ell\mid m$, the replacement gives $-1/S$ times

$$
\sum_{\substack{d\in\mathcal D,\ \ell\in\mathcal L,\ m,r\ge1\\
              x<m\ell\le2x,\ m\ell+H=dr}}
       \xi(d)\gamma(r)\lambda(m).
\tag{3}
$$

We will prove (3) is $o_\epsilon(x)$ with $K$ **independent of** $\epsilon$. Taking the upper limit first in $x$, then letting $\epsilon\downarrow0$, proves (1).

Split $m,\ell$ into dyadic intervals $(M,2M],(N,2N]$, then into at most $O(L)$ subintervals each of relative length at most $1/L$. Keep rectangles wholly within the product range, cutting the prime interval at its own endpoints. The omitted pairs lie within $O(x/L)$ of $x$ or $2x$ in product. Each such integer has $O_\epsilon(1)$ choices of $\ell$, and for each $d$ there are $O(x/(Ld)+1)$ admissible products there. The total loss is $O_\epsilon(x/L)$. Split $d$ further into $[Y,2Y)$ for dyadic $Y$. There are $O(L^5)$ boxes in all, and on relevant boxes

$$
X=MN\asymp x,\quad M\gg x^{3/4},\quad
 x^\epsilon/2\le N\le x^{1/4},\quad f/2\le Y\le\exp(KL^{1/4}).
\tag{4}
$$

Write $\alpha_m=\lambda(m)$ on the chosen subinterval, $\beta_n=1$ on its chosen primes, and zero elsewhere. Put $\mathcal D_Y=\mathcal D\cap[Y,2Y)$. We need the following estimate, with slack in its exponent.

**Box estimate.**

$$
\mathcal Q=\sum_{r\ge1}\left|
 \sum_{\substack{a\in\mathcal D_Y\\mn+H=ar}}
     \xi(a)\alpha_m\beta_n\right|^2
\ll_\epsilon XY L^{-24}.
\tag{5}
$$

Indeed $O(X/Y)$ cofactors occur, so the contribution per box is $O_\epsilon(XL^{-12})$. Sections 3–8 prove (5).

### 3. The determinant comparison

Use $(a,m,n)$ for the first factor of the square and $(b,l,s)$ for the conjugated one. Write

$$
t=bmn-als,\qquad
c=\xi(a)\overline{\xi(b)}\alpha_m\overline{\alpha_l}\beta_n\overline{\beta_s}.
$$

All sums with this coefficient have $a,b\in\mathcal D_Y$ and the indicated dyadic supports. For $(a,b)=1$, equality of the positive integral cofactors is equivalent to $t=H(a-b)$. Indeed $b(mn+H)=a(ls+H)$ forces both divisibilities. For $(a,b)>1$ this equivalence need not hold. The number of those pairs is $O(Y^2\sum_{p>f}p^{-2})\ll Y^2/f$, counting multiples in the interval. For fixed $a,b,r$ each product has $O_\epsilon(1)$ possible prime factors in the support of $\beta$. Hence these pairs cost $O_\epsilon(XY/f)$ in (5).

Let $e(u)=\exp(2\pi i u)$, $A=36$, and let $\psi$ be real, even, smooth, compactly supported and one on $[-2,2]$. On $\mathbb R/\mathbb Z$ take

$$
\mathfrak M=\bigcup_{\substack{q\le L^A\\(j,q)=1}}
 \{\theta:\|\theta-j/q\|\le 2L^A/Y\},\qquad
\mathfrak M_H=\{\theta:-H\theta\in\mathfrak M\}.
$$

Use distance to the nearest integer in these sets. Put

$$
C_H(t;a,b)=\psi(-t/(HY))
 \int_{\mathfrak M_H} e\big(\theta(t-H(a-b))\big)\,d\theta,\qquad
\Delta_H(t;a,b)=\mathbf1_{t=H(a-b)}-C_H(t;a,b).
\tag{6}
$$

The integral vanishes unless $H\mid t$ by translation through $1/H$. At $t=-Hj$ it equals $\int_{\mathfrak M}e(\theta(j-b+a))\,d\theta$. Thus the scaled difference is independent of $H$. We have $|C_H|\ll L^{3A}/Y$ and $|t|\ll_H Y$ on its support. For fixed $a,b$ each $mn$ permits $O_H(1)$ values of $ls$ there. Again using prime support gives $\sum_{m,n,l,s}|c C_H|\ll_\epsilon XL^{3A}/Y$. Consequently

$$
\mathcal Q=\sum c C_H(t;a,b)
  +\sum_{(a,b)=1}c\Delta_H(t;a,b)
  +O_\epsilon(XY L^{3A}/f).
\tag{7}
$$

In particular the **sum of absolute values** for the second term is $O_\epsilon(XY L^{3A})$, using the cofactor count for its equality part. This will permit changes of normalization.

### 4. Major arcs

We show the first sum in (7) is $O_{\epsilon,D}(XYL^{-D})$ for every fixed $D$. The long coefficient is unrestricted at small primes, so we include the reduction of nonunit residue classes.

#### 4.1 A mean square for the three factors

Use the normalized sums

$$
B(u)=Y^{-1}\sum_{b\in\mathcal D_Y}z_b b^{iu},\quad
M_1(u)=M^{-1}\sum_{m\in I}\lambda(m)\mathbf1_{m\equiv c_0\bmod q}m^{iu},\quad
N_1(u)=N^{-1}\sum_{N<n\le2N}z_n n^{iu}
$$

with independent coefficient sequences in the first and third sums, $|z_b|,|z_n|\le1$, $I\subset(M,2M]$ an interval, $q\le H L^A$. For each fixed $D,E>0$ we claim

$$
\int_{|u|\le XL^E}|B(u)M_1(u)N_1(u)|^2\,du
\ll_{\epsilon,D,E} L^{-D}.
\tag{8}
$$

First, $\sup_{|u|\le x^2}|M_1(u)|\ll_D L^{-D}$. Put $g=(c_0,q)$ and write $m=gk$. Complete multiplicativity removes $g$, and $k$ is in a unit class modulo $q/g$, also when that modulus is one. Expand in characters with total absolute coefficient mass one. Use $\lambda(k)=\sum_{j^2d=k}\mu(d)$, verified on prime powers. The tail $j>L^{D+2}$ costs $O(L^{-D-2})$ after normalization, by counting multiples of $j^2$. For smaller $j$ the $d$ scale $U=M/(gj^2)$ exceeds $x^{2/3}$ eventually. Apply [MSTT, Lemma 3.9(ii)](https://arxiv.org/pdf/2204.03754#page=50) with ambient parameter $U^4$, exponent $1/4$, and saving exponent larger than $A+D+5$. Partial summation removes $d^{-1/2}$ at cost $O(\sqrt U)$, leaving a bound $\ll U L^{-D-1}$ on the interval. Sum with $\sum_j j^{-2}\ll1$. This proves the assertion, including nonunit $c_0$.

For a polynomial $\sum_{k\le Z}c_k k^{iu}$ its integrated square over $[-T,T]$ is $\ll(T+Z\log(2Z))\sum|c_k|^2$. Expand, use $|\log(k/l)|^{-1}\le Z/|k-l|$ off the diagonal and $2|c_k c_l|\le |c_k|^2+|c_l|^2$. Applied to $M_1 N_1$ this costs $O(L^{E+4})$ for $T=XL^E$. Indeed the coefficients are bounded by $\tau(k)/X$ and $\sum_{k\le4X}\tau(k)^2\ll X L^3$ by $\tau^2\le\tau_4$ and three harmonic sums. Thus (8) follows on $|B|\le L^{-D_1}$ for $2D_1>D+E+5$.

There are $x^{o(1)}$ unit intervals with integer endpoints meeting the complementary set in $[-T,T]$. To see this, raise $B$ to $j=\lfloor\log(4T)/\log(2Y)\rfloor$. A product of $j$ of the $b$'s has at most $(Kj)!$ ordered representations, by assigning its $Kj$ prime factors. Hence the squared coefficient sum of $B^j$ is at most $(Kj)!(2/Y)^j$. For any differentiable $P$ on a unit interval, $\sup|P|^2\le\int(|P|^2+2|PP'|)$. Apply this with $P=B^j$ and the preceding integrated bound to $P,P'$ on $[-T-1,T+1]$. Differentiation costs at most $\log(4T)$ on coefficients. The number of intervals is

$$
\ll T L^3 L^{2jD_1}(Kj)!(2/Y)^j=x^{o(1)}
$$

in the sense of an upper bound, since $\log Y+j\log L=o(L)$ by (4).

On these intervals $\sum_I\sup_I|N_1|^2\ll_\epsilon L$. Choose maximizing points, separating them by at least one within each of three classes of left endpoints modulo three. The normalized Gram matrix of evaluations has entries $N^{-1}\sum_{N<n\le2N}n^{iu}$ at differences of the points. For $1\le|u|\le N^{1/2}$ comparison with the integral gives $O(1/|u|+N^{-1/2})$. At larger differences up to $2T+2$, [MSTT, Lemma 3.9(i)](https://arxiv.org/pdf/2204.03754#page=50) with ambient parameter $x^3$, exponent $\epsilon/4$, threshold $N^{1/2}$ and partial summation give $O_\epsilon(x^{-c_\epsilon})$ for some $c_\epsilon>0$. Each absolute row sum is $O_\epsilon(L)$ by separation and the $x^{o(1)}$ count. The operator norm bound and $\sum|z_n|^2/N\ll1$ prove the claim. Now $B\ll1$ and the arbitrary saving for $M_1$ prove (8).

#### 4.2 From the integral to (8)

The arcs are disjoint eventually. Write each lifted arc as $\theta=j/q+\omega/Y$, now with $q\le HL^A$ and $|\omega|\le2L^A$. There are $O_H(L^{2A})$ arcs. Fix the six residues of $a,b,m,n,l,s$ modulo $q$, at cost $\le q^6$, so the rational phase is constant. Absorb $e(-\omega H(a-b)/Y)$ into the two product coefficients. Set $w=bmn/(YX)$, $w'=als/(YX)$. Both lie in $[1,8]$. The remaining kernel is

$$
\psi(-X(w-w')/H)e(\omega X(w-w')).
$$

In variables $z=\log w'$, $v=X\log(w/w')$ multiply by smooth cutoffs in $w,w'$ supported in $[1/2,16]$ and one on $[1,8]$. The resulting function $G(z,v)$ has fixed compact support since $X(w-w')=Xe^z(e^{v/X}-1)$ is bounded on the support. Each derivative of total order $j$ is $O_j(L^{Aj})$. With constants absorbed into its Fourier transform, inversion gives

$$
G(z,v)=\frac1X\iint \widehat G(y,u/X)\,w^{iu}(w')^{i(y-u)}\,dy\,du,\quad
|\widehat G(y,t)|\ll_j
 (1+|y|/L^A)^{-j}(1+|t|/L^A)^{-j}.
$$

For fixed $y$, the two normalized endpoint sums at $u,y-u$ are each of the type in (8). On $|y|\le L^{A+2}$, $|u|\le XL^{A+2}$ both arguments have absolute value at most $XL^{A+3}$. Apply Cauchy–Schwarz in $u$ and (8) with $E=A+3$ to gain an arbitrary negative power of $L$. The unnormalized prefactor is $(YX)^2/(XY)=XY$, including $d\theta=d\omega/Y$ and $1/X$ from inversion. All remaining losses are fixed powers of $L$.

For completeness, truncation in $u$ cannot be justified by a pointwise bound alone at this normalization. On **any** interval of length $U\ge X$ the integrated square of either normalized endpoint is $\ll (U/X+L)L^3$, by $B\ll1$ and the bound for $M_1N_1$, which is invariant under translating the integration interval and changing coefficient phases. Thus on $|u|\le X$ and successive dyadic shells of radii $2^k X$ the absolute product integral is $\ll (2^k+L)L^3$ uniformly in $y$. Summing against the displayed decay, and integrating the $y$ factor, gives an arbitrary log saving outside the truncation by increasing $j$. This proves the asserted major arc bound.

### 5. A matrix for the remaining term

Write $J=\lfloor L^{1/16}\rfloor$, $R=\lceil L^{3/8}\rceil$. For each coprime pair $a,b$ insert $J$ extra distinct primes per band avoiding $ab$. Write $D$ for their product, with the primes unordered in each band. Then

$$
\sum_{(D,ab)=1}\frac{1}{D}\prod_i\frac{J!}{V_i^J}
=1+O_K(J^2/f).
\tag{9}
$$

Indeed this is the probability that independent draws in each band with probabilities $1/(pV_i)$ avoid collisions and the two forbidden entries. By (7) the cost of insertion is negligible to every fixed log power. Split $D$ into $[d_0,2d_0)$ for dyadic $d_0$. There are $O_K(L)$ scales and $\log(d_0Y)\ll_K L^{5/16}$.

For now use unimodular prime weights $\sigma_p$. This suffices for the coprime sum since each $\xi_p$ is the expectation of an independent random sign times a fixed phase, so $\mathbb E\,\sigma(a)\overline{\sigma(b)}=\xi(a)\overline{\xi(b)}$ for $(a,b)=1$. There is no such replacement on the diagonal.

Put $U_0=d_0YM$. A state is $(P,G)$ with $P$ a primitive integer column in $[U_0,16U_0]\times[N,2N]$ and $G=(G_i)$ a list of **sets**, each containing $J+1$ primes from band $i$ dividing $P_1$. We identify $G$ with the union where convenient and write $g(G)=\prod_{p\in G}p$. Two lists are joined when they have exactly $J$ common entries per band. For a row $(P,G)$ and column $(P',G')$, let

$$
D=g(G\cap G'),\qquad b=g(G\setminus G'),\qquad a=g(G'\setminus G).
$$

Use zero entries unless the lists are joined, $d_0\le D<2d_0$ and $a,b\in[Y,2Y)$. The matrix and vector are

$$
\begin{aligned}
\mathcal K_{P,G;P',G'}&=\frac{d_0}{D}\frac{\Delta_H(\det(P,P')/D;a,b)}{V(J+1)^K},\\
F(P,G)&=\overline{\sigma(g(G))}\,\alpha_{P_1/g(G)}\overline{\beta_{P_2}},\qquad
C_*=\prod_i\frac{(J+1)!}{V_i^{J+1}} .
\end{aligned}
\tag{10}
$$

The edge determinant is divisible by $D$ since both first coordinates are. The matrix $\mathcal K$ is real symmetric by evenness of $\psi$ and symmetry of the arcs. Direct counting gives

$$
|F|\le1,\qquad C_*\|F\|_2^2\ll U_0N,
\tag{11}
$$

since $\sum_G1/g(G)\le 1/C_*$ and there are at most $16U_0/g(G)$ possible first coordinates for each $G$.

To check (10), use $P=(Dbm,s)^t$, $P'=(Dal,n)^t$. The determinant divided by $D$ is $t$, the endpoints are in the stated box, and $F(P,G)\overline{F(P',G')}$ gives $c$ with $\sigma$ in place of $\xi$. On the support of $\Delta_H$, $|t|\ll_H Y<N$ eventually. If $t\ne0$, a common prime of $Dbm$ and $s$ must be $s$ itself, so it divides $bm$ because $s\nmid D$. It would then divide $t$, a contradiction. The other endpoint is primitive by the same argument. At $t=0$ only the comparison term occurs. Since $(a,b)=1$, $mn=aj$, $ls=bj$ for $O(X/Y)$ possible $j$, with $O_\epsilon(1)$ factorizations apiece. Its entire absolute contribution, whether included or omitted, is $O_\epsilon(XL^{3A})$ after (9). Thus the second term in (7), up to errors smaller than $XYL^{-D'}$ for every fixed $D'$, is the expectation of

$$
\sum_{d_0}\frac{V^2}{d_0}\, C_*\, F^*\mathcal K F .
\tag{12}
$$

Conversely a joined pair with nonzero endpoint weights determines $D,a,b$ from the lists, $m,l$ by division of the first coordinates, and $s,n$ from the second coordinates. This gives exactly one term for each choice in (9), even if a prime in a list also divides the quotient. The symmetry permits interchange of the two endpoints. The scalar follows from $C_*/(V(J+1)^K)=V^{-2}\prod_i J! V_i^{-J}$. No restriction on the other prime factors of $m$ is needed. It remains to prove
$C_*|F^*\mathcal K F|\ll_\epsilon U_0N L^{-30}$ uniformly in $d_0$.

### 6. Root coordinates and a finite counting lemma

For primitive $P=(u,v)^t$ in the box choose $0\le c<u$ and $d$ with $ud-vc=1$. The ratio used at that state is $r_P=-Hc/u\bmod1$. A list $G$ and a ratio $r$ pass the following tests. An omission $D$ means the product after dropping one entry from each $G_i$.

1. For every omission in $[d_0,2d_0)$, $\|jDr\|>Y^{-0.7}$ for integers $1\le j\le Y^{0.2}$.
2. For each nonempty $I\subset\{1,\ldots,K\}$ put $i_*=\max I$. Choose one prime per band outside $I$ with probabilities $1/(pV_i)$ and call their product $T$. Except for choices of total probability at most $e^{-w_{i_*}/4}$, require
$$
\|(DZ-D'Z')Tr\|\ge100e^{-w_{i_*}}
\quad\text{whenever }DZ\ne D'Z'.
\tag{13}
$$
Here $D,D'$ range over all omissions, and $Z,Z'$ over products of one arbitrary band prime per index in $I\setminus\{i_*\}$. Empty products equal one.

Call a state good if both tests pass. For fixed lists the measure of failing ratios on the circle is $\ll_K f^{-1/3}$. The first failure costs at most $2(J+1)^K Y^{-1/2}$. For the second, $\log\#\{DZ\}\le K\log(J+1)+8w_{i_*}/63\le w_{i_*}/6$ eventually. For each fixed $T$ use a union bound over pairs and preservation of measure under multiplication by a nonzero integer. The mean exceptional probability is at most $200e^{-2w_{i_*}/3}$. Markov's inequality and summation over the fixed subsets give the result. Denote the compression of $\mathcal K$ to good states, extended by zero, by $\mathcal A$.

#### 6.1 Coordinates along a path

Fix a root $P=(u,v)^t$ and put
$$
B=\begin{pmatrix}u&c\\v&d\end{pmatrix}
 \begin{pmatrix}1&0\\0&-H\end{pmatrix},
\quad r=c/u,\quad \tau(z)=z_1-Hr z_2 .
$$
Then $Be_1=P$, $Bz=(u\tau(z),v\tau(z)-Hz_2/u)^t$, and $\det B=-H$. Every position reached by a nonzero edge from the root has the unique form $Bz$ with $z$ primitive and $(z_1,H)=1$. Indeed in the unimodular basis given by the first matrix the root is $e_1$, and all edge determinants are divisible by $H$. If one endpoint has coordinates $(z_1,-Hz_2)$ with $(z_1,H)=1$, the second coordinate of the next is zero modulo $H$. Primitivity gives the induction and the converse criterion for $Bz$ to be primitive.

For $\det(z,w)=1$ the ratio at $Bz$ is $\tau(w)/\tau(z)\bmod1$. This follows because $Bw$ and $-H$ times an integral complement of $Bz$ have the same determinant against $Bz$, so their difference is an integer multiple of $Bz$. The relative determinant variable is $j=\det(z,z')/D$. Since $(D,H)=1$, we need $D\mid\det(z,z')$. In these coordinates (6) becomes

$$
\Psi(j;a,b)=\psi(j/Y)
 \left(\mathbf1_{j=b-a}-\int_{\mathfrak M}e(\theta(j-b+a))\,d\theta\right).
\tag{14}
$$

Finally $p\mid(Bz)_1$ exactly when $[z]_p$, the projective line of $z$ modulo $p$, equals $\ker(u,-Hc)\bmod p$. The row is nonzero since $(u,c)=1$ and $p\nmid H$. A prime occurring several times on a path must use the same line each time.

For paths of length at most $2R$, we have $|z|\ll_H R d_0Y$ in the maximum norm. In fact $1/16\le\tau(z)\le16$, the ratio of any two such $\tau$ values in the box is between $1/16$ and $16$, and
$$
\frac{z'_2}{\tau(z')}-\frac{z_2}{\tau(z)}
=\frac{\det(z,z')}{\tau(z)\tau(z')}.
\tag{15}
$$
Each step costs $O_H(d_0Y)$ in this coordinate. For any fixed $z$, the number of $z'$ of a given determinant $k$ in the box is at most $16$, since $z'=kw+hz$ and $h+k\tau(w)/\tau(z)\in[1/16,16]$.

#### 6.2 Count at a fixed prime root

Only $v$ prime in $(N,2N]$ can contribute to $F$. Fix such a $v$. Let $S_0$ be a squarefree product of band primes with $S_0=x^{o(1)}$. For $p\mid S_0$ prescribe a line $\ell_p$. Define the probability on the $p+1$ lines by
$$
\pi_p(\ell)=
\begin{cases}
1/p,&\ell=[e_1]_p,\\
(p-1)/p^2,&\text{otherwise}.
\end{cases}
\tag{16}
$$

**Counting lemma.** For intervals $I_1\subset[1,16]$, $I_2\subset[0,1]$, the count of coprime roots with $u/U_0\in I_1$, $c/u\in I_2$ and the prescribed lines is
$$
U_0 |I_1||I_2|\prod_{p\mid S_0}\pi_p(\ell_p)
 +O\big(U_0 S_0/v+v S_0+1\big).
\tag{17}
$$

**Proof.** As $v$ is prime and $u>1$, $d$ is the inverse of $u$ in $[1,v-1]$ modulo $v$, and $c/u=d/v-1/(uv)$. Changing from $c/u$ to $d/v$ affects at most a bounded number of $d$ near the endpoints, each costing $O(U_0/v+1)$. For each remaining $d$ and $u\bmod S_0$, the two congruences on $u$ specify one class modulo $vS_0$. Counting it introduces total error $O(v S_0)$. Distributing the allowed $d$ among classes modulo $S_0$ incurs $O(U_0 S_0/v)$, since each class has $v|I_2|/S_0+O(1)$ representatives and at most $S_0$ choices of $u\bmod S_0$.

It remains to take $u,d$ independently uniform modulo each $p$, with $c=(ud-1)/v\bmod p$. For $u=0$ the kernel is $[e_1]_p$. For $u\ne0$, $c/u=(d-u^{-1})/v$ is uniform, giving the other $p$ lines equally. The Chinese remainder theorem gives (16) and independence. $\square$

The error divided by $U_0$ is $O_\epsilon(x^{-\epsilon+o(1)}+x^{-1/2+o(1)})$ by (4). This is the reason for keeping a small prime at the root. Interior vertices need no primality assumption. Using $1/(p+1)$ at these roots would already give an incorrect main term for the test $p\mid u$.

#### 6.3 Transfer of paths

Take real $s_0\in[1,16]$, $r\in[0,1]$, set $u=U_0s_0$ and retain the formula for $Bz$ in §6.1 with these real parameters. Use the finite set $\mathcal Z$ of primitive $z$ with $(z_1,H)=1$, $Bz$ in the box, and $|z|\le C_H' R d_0Y$ for a sufficiently large fixed constant as in (15). In particular $e_1\in\mathcal Z$. For each band prime draw an independent random line $\omega_p$ with law (16). A relative state $(z,G)$ is present if $\omega_p=[z]_p$ for every $p\in G$. Define $A_\omega$ by (10) on the relative states with the following changes.

- Use (14) and zero unless $D\mid\det(z,z')$. Test goodness at $\tau(w)/\tau(z)$ as in §6.1.
- Set a row and column to zero if its state is absent or fails a test.

Let $\delta_{z,G}$ denote the coordinate vector and write $\mathbf1_{z,G}$ for the indicator of presence. Define
$$
\mathcal M_R(s_0,r;v)= C_*\sum_G \mathbb E
 \left\| A_\omega^R(\mathbf1_{e_1,G}\delta_{e_1,G})\right\|^2 .
$$
The following estimate suffices for the arithmetic trace, with some $c_\epsilon>0$.

$$
\begin{aligned}
&C_*\sum_{(P,G):\,P_2=v}
 (\mathcal A^{2R})_{P,G;P,G}\\
&\qquad= U_0\int_1^{16}\int_0^1\mathcal M_R(s_0,r;v)\,dr\,ds_0
 +O_\epsilon(U_0 x^{-c_\epsilon}).
\end{aligned}
\tag{18}
$$

**Justification of the error.** Expand the diagonal as closed paths starting and ending at $(e_1,G)$. Fix all relative positions and lists. An inconsistent line requirement contributes zero to both counts. Otherwise the union of the lists prescribes one line per prime. Even counting each list anew, the logarithm of their prime product is $O_K(R(J+1)L^{1/4})=O_K(L^{11/16})$. The number of paths and the sum of their absolute coefficient bounds, including $C_*$, are $x^{o(1)}$. Indeed each vertex has $O((R d_0Y)^2)$ possible positions and at most $\exp(O_K((J+1)L^{1/4}))$ lists. The kernel factors before testing are bounded by $O_K(1)$, and $\log C_*\ll_K J\log(J+1)$.

For a fixed path its remaining conditions depend on $(s_0,r)$ only through the box and the tests. The first coordinate bounds give boundary graphs $r$ as a function of $s_0$ with bounded derivative for $z_2\ne0$, by $s_0\tau(z)\in[1,16]$. For the second coordinate solve $v\tau(z)-Hz_2/(U_0s_0)\in[N,2N]$ in the same way. For $z_2=0$ the conditions are constant or vertical. On the relevant range of $\tau(z)$ the derivative of $\tau(w)/\tau(z)$ in $r$ is $-H/\tau(z)^2$. Every test is determined by $x^{o(1)}$ inequalities with integer multipliers of size $x^{o(1)}$, including the choices counted in the exceptional weight. Thus all test boundaries together add only $x^{o(1)}$ horizontal lines.

Use a grid of mesh $\asymp x^{-\epsilon/5}$ in the two variables, with disjoint half-open cells and outer endpoints included as appropriate. The cells meeting these boundaries have area $x^{-\epsilon/5+o(1)}$. Apply (17) to every cell, bounding the boundary cells from above with it. The total normalized discrepancy from the rectangle errors is $x^{2\epsilon/5-\epsilon+o(1)}$. This proves (18), for example with $c_\epsilon=\epsilon/10$ after summing the paths. The same argument holds for a single edge with absolute kernel values and a failing test at the root. It uses the equality and comparison pieces separately, each supported on $|\det(z,z')|\ll_H d_0Y$.

In particular,
$$
 C_*|F^*(\mathcal K-\mathcal A)F|
 \ll_\epsilon U_0 N (L^{3A} f^{-1/3}+x^{-c_\epsilon}).
\tag{19}
$$
To see this, orient a removed edge from a failing endpoint and use $|F|\le1$ at both, retaining primality at the root. In the model the root has probability $\prod_{p\in G}1/p$ of presence, and $C_*\sum_G 1/g(G)\le1$. Given the root, the omission is averaged with $(J+1)^{-K}$. New primes contribute at most $\prod_i 1/(a_i V_i)$, where $a_i$ is the new prime in band $i$. Shared lines agree by divisibility of the determinant. For fixed choices, (15) bounds the number of positions by $16$ in the equality part and $O(Y)$ in the integral part, the latter with weight $O(L^{3A}/Y)$. Finally $-Hr\bmod1$ is uniform and the failure measure was bounded at the start of §6. Sum over at most $2N$ choices of $v$. This gives (19).

### 7. Estimating the random matrix moment

We prove uniformly in the real parameters and the prime $v$ that
$$
\mathcal M_R(s_0,r;v)\le L^{-60R}.
\tag{20}
$$

The same upper bound works for any independent line probabilities $\pi_p(\ell)>0$ bounded by $1/p$. The explicit law (16) is used in (18). We give the details since replacing the measure in a high moment by an approximate density, term by term, could lose more than the desired saving.

#### 7.1 Orthogonal decomposition

Use the Hilbert space of vector-valued functions of the lines, with squared norm $\mathbb E\sum_{z,G}|h_{z,G}|^2$, supported entrywise on present states. Multiplication by the random matrix acts on it. At state $(z,G)$ first factor off the unit vector
$$
\mathbf1_{z,G}\Big/\sqrt{\prod_{p\in G}\pi_p([z]_p)}.
$$
What remains is a function of the primes outside $G$. In each such variable split into the constant and its orthogonal complement, the mean-zero functions. Expanding this finite orthogonal product gives components indexed by sets $E$ disjoint from $G$, the variables on which the component has mean zero. Represent a component by its values at line tuples $\ell=(\ell_p)_{p\in E}$ multiplied by $\prod_{p\in E}\sqrt{\pi_p(\ell_p)}$. This is an isometry into ordinary counting $\ell^2$ with indices $(z,G,E,\ell)$.

Consider the pairing from the column $(z',G',E',\ell')$ to the row $(z,G,E,\ell)$. Write $a_i\in G'_i\setminus G_i$ and $b_i\in G_i\setminus G'_i$ for the unique differences. Let $I$ be the indices with $b_i\in E'$ and $S$ those with $a_i\in E$. For these patterns the matrix of the pairing on the isometric images has entry
$$
\frac{d_0\Psi(j;a,b)}{D V(J+1)^K}
 \prod_{i\notin I}\sqrt{\pi_{b_i}([z]_{b_i})}
 \prod_{i\notin S}\sqrt{\pi_{a_i}([z']_{a_i})}
\tag{21}
$$
with all edge restrictions, including both tests, and the following compatibility rules.
$$
\begin{gathered}
 E'\setminus\{b_i:i\in I\}=E\setminus\{a_i:i\in S\},\qquad
 \ell=\ell'\ \text{on this common set},\\
 \ell'_{b_i}=[z]_{b_i}\ (i\in I),\qquad
 \ell_{a_i}=[z']_{a_i}\ (i\in S).
\end{gathered}
$$
Indeed a shared active prime pairs equal normalized indicators, since $D\mid\det(z,z')$. For a prime active at just one endpoint, pairing the normalized indicator with a constant gives the square root of its probability. Pairing it with a mean-zero component reads the weighted coordinate at that line. Variables active at neither endpoint pair orthogonally unless their mean-zero sets agree there. This proves (21) as a bilinear form. Bounding the matrix on the entire coordinate space is valid by compression to the isometric images.

A step increases $|E|$ by at most $K$. A vector starting with $E=\varnothing$ stays within $|E|\le B_0=KR$ for $R$ steps. We bound the norm of a single step compressed to that range by $L^{-30}$. Let $\mathbf A$ act by $(\mathbf A h)(\omega)=A_\omega h(\omega)$ and let $\Pi$ project onto the indicated components in the space of functions of the lines. Then $(\Pi\mathbf A\Pi)^j$ and $\mathbf A^j$ agree on each of the initial vectors in (18) for $j\le R$ by induction. The projection acts on functions of the random lines, so the norm estimate is for the expectation in (20). Thus a compressed norm bound of $L^{-30}$ gives (20), since the sum of initial squared norms multiplied by $C_*$ is at most $C_*\sum_G1/g(G)\le1$.

#### 7.2 A lattice estimate used in both cases

Fix a good $z_*$ with an allowed omission $D$. Restrict positions $z$ to the same lines as $z_*$ at primes dividing $D$ and to $|z_2/\tau(z)-(z_*)_2/\tau(z_*)|\ll d_0Y$. Choose $w_*$ with $\det(z_*,w_*)=1$. By (15), $z=h z_*+k D w_*$ with $|k|\ll Y$ and $|h+k\alpha|\le16$, where $\alpha=D\tau(w_*)/\tau(z_*)$. The lattice of points $(k/Y,h+k\alpha)$ has area $1/Y$ per fundamental domain. Its shortest nonzero length $\rho$ is $\gg Y^{-0.8}$ by the first test, since a shorter vector would have $|k|\le Y^{0.2}$ and $|h+k\alpha|\le Y^{-0.7}$. Also $\rho\ll Y^{-1/2}$ by the pigeonhole principle applied to multiples of $\alpha$ up to $\lceil\sqrt Y\rceil$.

A shortest vector is primitive in that lattice. Complete it to a basis and subtract a multiple of the first vector so the projection of the second on the first has length at most $\rho/2$. Its perpendicular length is $1/(Y\rho)$. Resolving points of the bounded region in this basis gives integral coordinates in a box
$$
\mathcal R=\{(k_1,k_2): |k_1|\le U,\ |k_2|\le W\},\qquad
U\asymp1/\rho,\quad W\asymp Y\rho,\quad
UW\asymp Y,\quad Y^{0.1}\le U,W\le Y^{0.9}.
\tag{22}
$$
After choosing orientation the map back to $z$ is an integer matrix of determinant $D$. In particular the determinant divided by $D$ becomes the ordinary determinant in the box. A prescribed line at any $p\nmid D$ imposes a nonzero linear congruence on the two integer coordinates, with at most $O(Y/p+Y^{0.9})$ solutions, by solving for a coordinate with nonzero coefficient.

#### 7.3 No mean-zero variable changes sides

For $S=I=\varnothing$, the component $E,\ell$ is unchanged. Avoiding its primes is a coordinate restriction. Order the lists temporarily and reserve the last entry of each for deletion, preserving the other $J$ entries in order. Lift functions isometrically by dividing by $\sqrt{((J+1)!)^K}$ on each ordering. A joined pair admits $(J!)^K$ compatible orderings. Thus compressing the ordered matrix **without** the factor $(J+1)^{-K}$ gives (21). It suffices to bound a block with the shared entries fixed.

First allow $a_i=b_i$ in this block, retaining divisibility by $D$ and the other restrictions. This change has norm $\ll_K(1+L^{3A})/f$. Indeed the square root factors are at most $1/\sqrt{ab}$. Apply the weighted row and column sum test with weight $b^{-1/2}$ at $(z,b)$ and $a^{-1/2}$ at $(z',a)$. The row sum averages $a$ with mass $1/(aV)$, and a repeated prime costs $\ll_K1/f$. There are at most $16$ positions per determinant and $O(Y)$ possible determinants after division by $D$ in the comparison part. The column bound is identical.

Partition $z_2/\tau(z)$ into intervals of length $d_0Y$. By (15) each interval interacts with boundedly many others, in either direction. For a fixed pair of intervals, partition further by the lines of the shared primes. Only equal line tuples interact. Choose a good position in the nonzero block and use (22) for both intervals, enlarging constants for their bounded separation. These decompositions cost a bounded factor in the norm by Cauchy–Schwarz over interacting intervals.

In coordinates $(k,b)$ and $(l,a)$, the two products of square roots in (21), each multiplied by $\sqrt Y$, are bounded endpoint multipliers because $a,b\ge Y$. All other restrictions now act at individual endpoints. The remaining matrix, apart from bounded constants and coordinate compressions, is on $\mathcal R\times\mathbb Z$ with entries
$$
\frac1Y\psi(\det(k,l)/Y)
  \int_{\mathbb T\setminus\mathfrak M}
      e\big(\theta(\det(k,l)-b+a)\big)\,d\theta .
\tag{23}
$$
Uniqueness of factorization makes the integer labels $a,b$ injective for the fixed shared lists. Fourier transformation in this integer coordinate bounds the norm by the supremum over $\theta\notin\mathfrak M$ of the norm of the matrix $Y^{-1}\psi(\det(k,l)/Y)e(\theta\det(k,l))$ on $\mathcal R$.

Expand $\psi$ by Fourier inversion. Frequencies $|v|>L^A/2$ contribute less than any log power by smoothness and $|\mathcal R|\ll Y$. For $\zeta=\theta+v/Y$ at remaining frequencies, Dirichlet approximation gives a reduced fraction $c/d$ with $d\le D_1=\lceil Y/L^A\rceil$ and $|\zeta-c/d|\le1/(d D_1)$. We must have $d>L^A$, or $\theta$ would be in $\mathfrak M$. Exchanging the two column coordinates factors the exponential matrix into a tensor of $(e(\zeta hk))_{|h|\le U,|k|\le W}$ and its adjoint. By taking its Gram matrix, the squared norm of this rectangular factor is bounded by
$$
\ll\sum_{|h|\le2U}\min(2W+1,\|h\zeta\|^{-1})
 \ll (U/d+1)(W+d\log(2d)).
$$
For the last bound split into intervals of length at most $d/2$ where the fractional parts are separated by $1/(2d)$, using the approximation. After division by $Y$, (22) gives
$$
\ll d^{-1}+Y^{-0.1}\log(2Y)+d\log(2d)/Y
\ll_K L^{-35}.
\tag{24}
$$
Here $\log Y\ll_K L^{1/4}$. The integrated absolute Fourier transform is bounded. This proves the desired bound for the unchanged component.

#### 7.4 At least one mean-zero variable changes sides

Suppose $(S,I)\ne(\varnothing,\varnothing)$. Use the weighted Schur bound for (21) with
$$
\mathfrak g(z,G,E,\ell)=\prod_{p\in G\cup E}p^{-1/2}.
$$
For a fixed column take the absolute sum over rows weighted by $\mathfrak g(\text{row})/\mathfrak g(\text{column})$. Inserting $\pi_p\le1/p$ in (21) shows this is bounded by a sum with the following factors.

- Average the omission of $a_i$ from the column lists with weight $(J+1)^{-K}$.
- For $i\notin I$ use weight $1/(b_iV_i)$. For $i\in I$ choose $b_i$ from $E'$ in its band with weight $1/V_i$.
- Sum over $z$ with the remaining factor $|(d_0/D)\Psi|$ and all compatibility conditions. These choices determine the row.

Indeed only $b_i$ for $i\notin I$ are added to the union of active and mean-zero primes, and only $a_i$ for $i\notin S$ are lost. The reverse sum has the same description with $I,S$ interchanged and the endpoints reversed. Transposition preserves the absolute kernel. Bound the equality and integral parts separately.

For the equality part the fixed-column bound is $O_K(1)$ if $I=\varnothing$ by the determinant count. Otherwise fix the column, the choices outside $I$ with product $T$, and $p_*=b_{i_*}$ for $i_*=\max I$. There are at most $B_0$ choices for $p_*$. Write $P_0=g(G')$ for the column list product and $Z=\prod_{i\in I\setminus\{i_*\}}b_i$. We have
$$
k=\det(z',z)=P_0-Dp_*ZT\equiv P_0\not\equiv0\pmod{p_*}.
$$
The last inequality follows from $E'\cap G'=\varnothing$. Write $z=kw'+hz'$ with $\det(z',w')=1$. The specified line at $p_*$ is impossible or fixes $h\equiv h_*\bmod p_*$ independently of $D,Z$. With $r'=\tau(w')/\tau(z')$, the interval for $h+kr'$ gives
$$
\left\|DZTr'-\frac{P_0r'+h_*}{p_*}\right\|\le16/p_* .
$$
If $T$ is outside the exception in (13), at most one value of $DZ$ is possible, since $32/p_*<100e^{-w_{i_*}}$. The factors of $D$ are in $G'$ and those of $Z$ in $E'$, so this fixes the omission and every other constrained prime. At most $16$ positions remain. On the exceptional choices use the crude $B_0^K$ bound for constrained prime choices and average all omissions. Thus the bound for $I\ne\varnothing$ is
$$
\ll_K \delta_0:=B_0(J+1)^{-K}+B_0^K f^{-1/4}.
\tag{25}
$$

For the integral part the bound is $O_K(L^{3A})$ if $I=\varnothing$. Otherwise fix all prime choices and use (22) with $z_*=z'$ and the specified line at $p_*\nmid D$. There are $O(Y/f+Y^{0.9})$ positions, each weighted by $O(L^{3A}/Y)$ before the prime factors. This gives $O_K(B_0^K L^{3A}(f^{-1}+Y^{-0.1}))$.

The geometric mean of the two directional bounds controls the norm of each part, by weighted Cauchy–Schwarz. At least one direction has a nonempty constraint. The sum of the two norms is therefore
$$
\ll_K \sqrt{\delta_0}+ B_0^K L^{3A}(f^{-1/2}+Y^{-0.05}).
$$
Since $B_0\ll_K L^{3/8}$ and $(J+1)^K\ge L^{64}$, this is $O_K(L^{-31})$. There are at most $4^K$ patterns, fixed independently of $x$. Together with (24) this gives a norm at most $L^{-30}$ eventually, proving (20).

### 8. From the trace back to the square

Let $\mathcal S$ consist of states whose second coordinate is a prime in $(N,2N]$. Equations (18) and (20), summed over those primes, yield
$$
C_*\sum_{\nu\in\mathcal S}(\mathcal A^{2R})_{\nu\nu}
 \ll_\epsilon U_0 N L^{-60R}.
\tag{26}
$$
Indeed $R\log L=o(L)$ allows the power error to be absorbed. We have no bound of this form for an arbitrary root with an unrestricted second coordinate, and do not need one.

For a fixed row the support of $\mathcal A^{2R}$ has size at most
$$
D_R\ll_H (1+R d_0Y)(C L)^{K(J+1)}
$$
for an absolute constant $C$. Each step changes the slope $P_2/P_1$ by $O_H(d_0Y/U_0^2)$, so the determinant against the initial position is $O_H(R d_0Y)$ at the end. For each such integer there are at most $16$ final positions by primitivity of the initial position and the range of first coordinates. Each final first coordinate is below $x^2$ eventually and has at most $C L$ distinct prime divisors. In particular $\log D_R=o(R)$ by (4) and the choice of $J,R$.

Put $B_1=\mathcal A^{2R}$, a positive semidefinite matrix. The elementary inequality $|(B_1)_{ij}|\le ((B_1)_{ii}+(B_1)_{jj})/2$ and support of $F$ in $\mathcal S$ give
$$
C_* F^* B_1 F\le C_* D_R\sum_{\nu\in\mathcal S}(B_1)_{\nu\nu}.
$$
Applying Hölder's inequality to the spectral measure of the real symmetric $\mathcal A$ now gives
$$
C_*|F^*\mathcal A F|
\le (C_*\|F\|_2^2)^{1-1/(2R)}
    (C_*F^*B_1F)^{1/(2R)}
\ll_\epsilon U_0N L^{-30}.
\tag{27}
$$
This argument uses only a partial trace. In particular it does not require that $\mathcal A$ preserve prime second coordinates.

By (19) the same estimate holds for $\mathcal K$. In (12), $U_0 N/d_0=YX$ and there are $O_K(L)$ values of $d_0$. Thus the second term of (7) is $O_\epsilon(XY L^{-29})$. Section 4 bounds the first to arbitrary log power, and (7) gives (5). The argument of §2 proves (1). $\square$

### 9. Return to discrete Iota

Fix $p<q$ in an outer block of Paper 10, and let $Q=pq$, $b=ph$, $H=h(q-p)$. For a selected $T$ and vector $\mathbf v$ set $\xi_\ell=\mathbf1_{\ell\equiv v_i\bmod Q}$ in band $i$. In (1) choose $\gamma(r)$ to vanish off $r\equiv(b+H)v_*^{-1}\bmod Q$ and to be the sign of the inner sum on that class, with value zero when the sum vanishes. Only $v_*$ is inverted. The left side of the corresponding weighted sum in absolute value is precisely $\mathcal E_{T,\mathbf v}$.

Consequently the estimate derived here gives
$$
0\le \frac1{xF}\sum_T\sum_{\mathbf v}\mathcal E_{T,\mathbf v}
\le \varphi(Q)^K\sup_{T,\mathbf v}\frac{\mathcal E_{T,\mathbf v}}x=o(1),
\tag{28}
$$
where $F=\binom BK$ again denotes the number of choices of bands. This is (W). In fact for each fixed $\alpha>0$ the set counted in [Paper 10, Proposition 5](Paper10_Excluding_Prime_Block_Concentration.md#6-what-recurrence-of-23c-would-force-without-the-external-input) is empty for all sufficiently large $x$ at this $K$. The proposition requires positive density for **every** fixed $K$ under recurrence. One fixed $K$ suffices for the contradiction.

By that proposition, for every $h\ge1$ and $\eta>0$ the good-block mass $\Gamma_h(N,\eta)$ tends to infinity. [Paper 9, §8.2](Paper9_Triple_Packing_and_Ordinary_Chowla.md#82-selecting-blocks-at-the-observed-cutoff) then gives the claimed consequence of the argument
$$
\iota_d(c_h)=\lim_{N\to\infty}\frac1N
 \sum_{n\le N}\lambda(n)\lambda(n+h)=0.
$$
The limits here concern every cutoff. No step uses a bound uniform in an outer pair moving with the cutoff. This is a qualitative argument for ordinary **two-point Liouville** correlations. It gives neither a rate after $\epsilon\downarrow0$ nor a higher-order assertion.

#### 9.1 A direct check of the implication

There is a second route from (1) to the same limit which makes explicit that a logarithmic correlation theorem is unnecessary. Take $H=h$, $\xi_p=1$ and $\gamma(r)=\lambda(r)$. Sum over all $T$. For this paragraph let $W_0(m)$ count the products from all these sets dividing $m$, and put $V_0=\sum_T\prod_{i\in T}V_i\asymp_K F$ using the original band indices. Since $\lambda(dr)=(-1)^K\lambda(r)$, (1) gives
$$
\left|\sum_{x<n\le2x}\lambda(n)\lambda(n+h) W_0(n+h)\right|
  =o(xF).
\tag{29}
$$
The uniformity in $T$ permits this sum, and the sign $(-1)^K$ is common to all its terms. [Paper 10, §4.1–4.2](Paper10_Excluding_Prime_Block_Concentration.md#4-divisor-variance-and-the-proof-of-exclusion) with $Q=1$ gives
$$
\sum_{x<n\le2x}(W_0(n+h)-V_0)^2
 \ll_K x F^2/B + x^{o(1)}.
$$
Indeed disjoint choices of bands give zero covariance in the main term, at most $K^2F^2/B$ ordered pairs of choices intersect, and the rounding error is at most $(D_{\rm all}+V_0)^2$ by Paper 10, (8), where $D_{\rm all}\le\exp(KL^{1/4})$ counts all the products. Cauchy–Schwarz in (29) now gives
$$
\frac1x\left|\sum_{x<n\le2x}\lambda(n)\lambda(n+h)\right|
\le o(1)+O_K(B^{-1/2}+x^{-1/2+o(1)})=o(1).
$$
For any $\rho>0$ choose $x_0$ so the dyadic sum is at most $\rho x$ in absolute value whenever $x\ge x_0$. Sum over $x=N/2,N/4,\ldots$ down to this threshold. The absolute total is at most $\rho N+2x_0$. This proves the ordinary limit directly from the proposed estimate and the elementary variance calculation. Both routes need the same analytic step in §§2–8.

### 10. Checks and scope of review

Run from the project root.

~~~sh
python3 -B Chowla-Iota/verify_paper11.py
lean +leanprover/lean4:v4.35.0 Chowla-Iota/Paper11Trace.lean
~~~

The [finite checker](verify_paper11.py) uses small disjoint sets of primes. It checks the prime extraction with multiplicities, the restriction on common factors in (7), the list normalization, the relative-coordinate identities, the line distribution, incomplete intervals in (17) and the component pairing in (21). It also computes a fourth moment in two ways, by integrating a finite random matrix and by summing coherent closed paths. Both give $8/75$ with the specified toy data. These tests do not establish the asymptotic estimates.

[Paper11Trace.lean](Paper11Trace.lean) proves a rational version of the restricted trace inequality between (26) and (27). For a family of rational vectors $u_i$, if the nonzero entries of their Gram matrix lie on a symmetric graph of degree at most $D$ including loops, it proves $\sum_{i,j}\langle u_i,u_j\rangle\le D\sum_i\|u_i\|^2$. The endpoint list and the coordinate list are independent. In §8 the analogous vectors are $F_i\mathcal A^R e_i$ for $i\in\mathcal S$, with **all** states as coordinates and complex vectors viewed as real vectors by taking real and imaginary parts. The real inequality is proved directly in §8. This standalone file does not check the actual matrix entries, the degree estimate, (18), (20), or the passage to limits.

The separate [ChowlaLean package](ChowlaLean/README.md) checks a conditional implication for the real specialization in §9.1, with $K=1024$ and $\xi(d)=1$. Its [main theorem](ChowlaLean/Chowla/Analysis/ArcKernel.lean) requires [two estimates](ChowlaLean/Chowla/Main/ComparisonEstimate.lean) on the same explicit comparison kernel. They bound the major term and the coprime discrepancy in (7). The package proves the shared-factor error bound, the reduction through the box estimate and prime extraction, and the final passage to the ordinary two-point limit. It uses a fixed logarithmic mesh for each error tolerance and defines the real kernel by a sum of cosine integrals. The two analytic estimates remain unproved in Lean. Run `./check.sh` from `Chowla-Iota/ChowlaLean/` to build, test and inspect the hypotheses.

For independent review the sensitive transitions are (17)–(18), which use the prime restriction only at the initial position, (21), which uses an orthogonal decomposition for a biased product measure, and (26)–(27), which must return from a restricted trace to a pairing. The fixed exponent choices can be checked separately.

| Quantity | Bound or exponent |
|---|---|
| Number of boxes in §2 | $O(L^5)$ |
| $\log(d_0Y)$ | $O_K(L^{5/16})=o(R)$ |
| Logarithm of the absolute path count bound | $O_K(L^{11/16})=o(L)$ |
| $B_0(J+1)^{-K}$ | $O_K(L^{3/8-64})$ |
| One-step norm for large $x$ | $\le L^{-30}$ |
| Saving after the $d_0$ sum | $L^{-29}$ in units $XY$ |
| Cost of extraction after division by $x$ | $\le V/\sqrt S+o_\epsilon(1)$ |

The numerical size of $K$ is chosen for slack. The proof is intended as a separate derivation of the input needed by this series, with the determinant method explicitly attributed above. The finite checks and the Lean file in Paper 10 do not certify this analytic proof.
