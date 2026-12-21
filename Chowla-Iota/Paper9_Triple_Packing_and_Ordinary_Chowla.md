# Triple packing and ordinary two-point Chowla

## Paper 9 — Sharp ladder bounds and a one-sided criterion for discrete Iota

**Working paper.** All shifts are positive integers. The ordinary two-point Chowla assertion remains unproved by the arguments here. We make no claim of priority.

### Abstract

For the Liouville function we seek an ordinary average of zero for each fixed two-point correlation. We first determine exactly how far one family of multiplicative identities can take this approach. Every formal constant product of affine correlations has sign $+1$. The triples $(n,2n,2n+h)$ have the same asymptotic packing density for disjoint and fractional packings. We compute that density as a function of $v_2(h)$. For $v_2(h)=3$, a second affine family improves the optimal ladder weight by $N/5040+O(h)$.

We then use the prime-divisor argument of Paper 1 and Tao's logarithmic two-point theorem to control the **square of the ordinary running average** on every expanding logarithmic window. This gives simultaneous cancellation along a common subsequence for fixed affine pairs. It also reduces ordinary Chowla to a one-sided inequality between adjacent intervals, or to cancellation on one fixed logarithmic shell. An equivalent target for all shifts counts monochromatic three-term progressions. We identify the pointwise estimate still needed and give a sign sequence showing why the mean-square result alone falls short.

## 1. The target and the two parts of the proof

Let $\lambda(n)=(-1)^{\Omega(n)}$, with prime factors counted with multiplicity. For fixed $h\ge1$ define

$$
c_h(n)=\lambda(n)\lambda(n+h),\qquad
T_h(N)=\sum_{n=1}^N c_h(n),\qquad C_h(N)=T_h(N)/N.
$$

Write $P_h(N)$ for the number of positive signs among these $N$ terms. Then $T_h(N)=2P_h(N)-N$. In the notation of [Paper 1](Paper1_Discrete_Iota_and_Chowla.md), the goal is

$$
\boxed{\iota_d(c_h)=\lim_{N\to\infty}C_h(N)=0\quad\text{for every fixed } h\ge1.}
\tag{1}
$$

Sections 2–5 apply to any completely multiplicative $f:\mathbb N\to\{-1,1\}$ in place of $\lambda$. They give one-sided bounds, including finite errors. The constant function $f=1$ satisfies all these identities and has $C_h(N)=1$. Consequently a proof of (1) needs more information.

Sections 6–9 use the prime signs of $\lambda$ and the same external logarithmic theorem as Paper 1, §16.1. They do not assume an ordinary correlation theorem. Their purpose is to separate two questions. How often can a large ordinary average occur? Can it occur at arbitrarily large isolated scales?

## 2. The sign of a formal affine identity

Use the formal reduction in [Paper 4, §2](Paper4_Triple_Shapes_and_Subset_Uniformity.md). For each of finitely many bases $A_i(n)=a_i n+b_i$, with $a_i$ a positive integer and $b_i$ integral, take both $A_i$ and $A_i+h$. Restrict evaluation to integers where every argument is positive. Write the resulting forms as

$$
L_j=d_j F_j,\qquad d_j=\gcd(\operatorname{lc}(L_j),L_j(0))>0,
$$

where $\operatorname{lc}$ denotes leading coefficient and $F_j$ is primitive. A product is *formally constant* when each distinct $F_j$ occurs an even number of times.

**Theorem 1 (sign obstruction).** Every formally constant product $\prod_i c_h(A_i(n))$ equals $+1$. This includes any number of bases and any restriction to an arithmetic progression after a common affine reparametrization.

**Proof.** Each base contributes its slope twice before extraction. Comparing leading coefficients gives

$$
\prod_j d_j=\frac{(\prod_i a_i)^2}{\prod_j \operatorname{lc}(F_j)}.
$$

The denominator is a square by the even multiplicities. The positive integer on the left has even valuation at every prime, so it is a square. Thus $f(\prod_j d_j)=1$. The primitive factors cancel in pairs as well. $\square$

The proposed four-term product of $-1$ in [Paper 6, §3](Paper6_Capacity_Dominance_and_Egyptian_Family.md) and [Paper 8, §5](Paper8_Egyptian_Necessity_Uniform_Classification.md) is therefore impossible under these rules. The proof makes no assertion about identities obtained by other arithmetic arguments.

For clarity, summing the three normalized equalities in Paper 8, §3, with each left side minus its right side, gives

$$
(i-n)h/\alpha+(k-j)h/\beta+(m-l)h/\gamma=0.
$$

The latter two differences have the opposite signs to the printed formula. The resulting reciprocal-slope condition survives since the three coefficients still belong to $\{-1,1\}$. A necessary slope condition does not establish a packing optimum over unions of families.

## 3. The exact asymptotic capacity of the ladder

For $2n+h\le N$ put $L_n=\{n,2n,2n+h\}$. Complete multiplicativity gives

$$
c_h(2n)c_h(2n+h)=f(2n)f(2n+2h)=c_h(n).
$$

Every such triple has product $+1$ and therefore contains at least one positive sign. More generally, assign a nonnegative weight $w_E$ to each admissible product-$+1$ triple $E$ of distinct indices in $[1,N]$. A fractional packing has loads $\ell_m=\sum_{E\ni m}w_E\le1$. If $W=\sum_E w_E$, then

$$
W\le\sum_{m:c_h(m)=1}\ell_m\le P_h(N),\qquad T_h(N)\ge 2W-N.
\tag{2}
$$

This is the weighting rule in [Paper 2, §4](Paper2_Even_Shift_Triples_and_Barriers.md). Denote the maximum number of disjoint **ladder** triples by $K_h(N)$ and their maximum fractional weight by $K_h^*(N)$. Write

$$
t=v_2(h),\quad d=2^t,\quad u=h/d,\quad L(N)=1+\lfloor\log_4 N\rfloor.
$$

**Theorem 2 (ladder capacity).** Define

$$
D_t=\begin{cases}
\displaystyle\frac15+\frac{1}{5\cdot4^t},&t\text{ odd},\\[4pt]
\displaystyle\frac15+\frac{2}{15\cdot4^t},&t\text{ even},
\end{cases}
\qquad
B_t(N)=\begin{cases}
2u,&t\text{ odd},\\
(u+1)L(N),&t\text{ even}.
\end{cases}
$$

For every $N,h\ge1$,

$$
\boxed{D_tN-\frac{d+h+B_t(N)}2
\ \le K_h(N)\le K_h^*(N)\le D_tN+\frac d2.}
\tag{3}
$$

In particular both packing densities tend to $D_t$ for fixed $h$. Optimality refers to (2) restricted to the ladder family.

### 3.1 Upper bound by weights on indices

Partition $[1,N]$ into levels $S_i=\{m:\min(v_2(m),t)=i\}$, $0\le i\le t$. The last level contains every multiple of $d$. Put

$$
z_i=\frac{1-(-1/2)^i}{3},\qquad
y_i=z_i\ (i<t),\qquad y_t=\max(z_t,1/3).
$$

Give each index of $S_i$ price $y_i$. These prices lie in $[0,1/2]$. For $i<t$ both children of a parent in $S_i$ belong to $S_{i+1}$, including when $i=t-1$ because we truncate the valuation. All three indices stay in $S_t$ for a parent there. Since $z_i+2z_{i+1}=1$ and $3y_t\ge1$, every triple has price at least one. Summing against feasible weights gives

$$
W\le \sum_{i=0}^t y_i\sum_{m\in S_i}\ell_m
\le Y_h(N):=\sum_{i=0}^t y_i|S_i|.
$$

The prices are periodic with period $d$. Their mean is

$$
\sum_{i=0}^{t-1}\frac{z_i}{2^{i+1}}+\frac{y_t}{2^t}
=\frac15-\frac15(-1/4)^t+\frac{y_t-z_t}{2^t}=D_t.
$$

Indeed $\sum_{i<t}(-1/4)^i=4(1-(-1/4)^t)/5$. The final incomplete period gives $|Y_h(N)-ND_t|\le d/2$.

### 3.2 Construction at the top level

Put $M=\lfloor N/d\rfloor$. We construct disjoint triples of price exactly one. The two cases avoid the only transition that can have price strictly above one.

**Odd $t$.** Use every eligible parent in $S_{t-1}$. Such parents are $(d/2)r$ with $r$ odd. Their children are $dr$ and $d(r+u)$. In units of $d$ the two children have opposite parity. Different parents yield disjoint pairs, and no parent belongs to $S_t$. Each odd $r\le M-u$ is covered as a first child and each even $r$ with $u<r\le M$ as a second child. At most $2u$ indices of $S_t$ remain unused. Here $y_t=z_t$.

**Even $t$, including zero.** Use only triples internal to $S_t$ at this step. Divide by $d$, obtaining the odd shift $u$ on $[1,M]$. For a current cutoff $m\ge u+2$, take $k=\lfloor(m-u)/2\rfloor$, $j=\lfloor k/2\rfloor$, use every parent in $(j,k]$, then restart at cutoff $j$. The children exceed $k$ and have opposite parity. The unused count outside the new prefix is $m-j-3(k-j)\le u+1$, by writing $m-u=2k+s$ and $k=2j+e$ with $s,e\in\{0,1\}$. Stop when at most $u+1$ indices remain. Each new cutoff is at most one quarter of its predecessor, giving at most $L(N)$ stages including a nonempty terminal prefix. Multiplying by $d$ gives the claimed $B_t(N)$ bound. Each selected triple costs $3y_t=1$. No parent in $S_{t-1}$ has been taken in this case.

### 3.3 Descending through the remaining levels

For $i=t-1,t-2,\ldots,1$, process the unused vertices of $S_i$. In each residue class modulo $h$, split them into maximal runs with step $h$. Pair consecutive entries from the start of each run. Each pair $(x,x+h)$ gives the ladder triple with parent $x/2\in S_{i-1}$. This lower level has not been touched yet. Different pairs have distinct parents, the triples cost one, and at most one vertex is left per run.

Here is the boundary count. For $i<t$, the full level $S_i$ occupies at most $b_i=h/2^{i+1}$ residue classes modulo $h$, each a single run. At the first descent the top construction has deleted at most one initial segment per class of $S_{t-1}$. At subsequent descents each run processed one level above has deleted at most one run here, since first entries of selected pairs advance by $2h$ and their parents by $h$. Deleting a run increases the number of remaining runs by at most one. Thus if $R_i$ counts runs before pairing,

$$
R_{t-1}\le b_{t-1},\qquad R_i\le b_i+R_{i+1},\qquad
R_i\le\sum_{j=i}^{t-1} b_j\le h/2^i
$$

whenever the respective levels exist. Hence $\sum_{1\le i<t}R_i<h$. There is no descent for $t=0,1$. For $t>0$ the unused vertices of $S_0$ cost zero. For $t=0$ the top construction already accounts for every loss.

The chosen triples each cost one, and the unused price is at most $(h+B_t(N))/2$. Subtract this from $Y_h(N)\ge ND_t-d/2$ to finish (3). $\square$

### 3.4 Correlation bounds

Combining (2) and (3) gives $T_h(N)\ge (2D_t-1)N-d-h-B_t(N)$. In particular $\liminf C_h(N)\ge-3/5$ for every fixed shift. For small $t$ the bound is stronger.

| $t$ | $D_t$ | Lower bound for $\liminf C_h(N)$ from ladders |
|---:|---:|---:|
| 0 | $1/3$ | $-1/3$ |
| 1 | $1/4$ | $-1/2$ |
| 2 | $5/24$ | $-7/12$ |
| 3 | $13/64$ | $-19/32$ |
| 4 | $77/384$ | $-115/192$ |
| 5 | $205/1024$ | $-307/512$ |

These are bounds on correlation obtained from an optimal packing. We have not proved they are sharp correlation bounds.

## 4. Mixing two families when $v_2(h)=3$

**Theorem 3 (mixed fractional packing).** Let $h=8u$ with $u$ odd. For $N\ge7h$ a fractional packing of two affine families has weight

$$
W\ge\left(\frac{13}{64}+\frac1{5040}\right)N-h-2.
\tag{4}
$$

In particular,

$$
\boxed{\liminf_{N\to\infty}C_h(N)\ge -\frac{19}{32}+\frac1{2520}
=-\frac{5981}{10080}.}
$$

The improvement is over every fractional packing of the ladder alone. We do not claim an improvement for disjoint mixed packings or optimality over all families.

### 4.1 A second family

Take the integers $m$ satisfying

$$
m\equiv u\pmod {10},\qquad \frac{N}{21}<m\le\frac{5N-7h}{84}.
$$

Define

$$
x=7m,\qquad y=12m,\qquad z=\frac{7(12m+h)}5.
$$

The congruence makes $m$ odd and $5\mid 12m+h$. Also $5(z+h)=12(7m+h)$. Thus

$$
x(x+h)y(y+h)z(z+h)=\left(\frac{84m(7m+h)(12m+h)}5\right)^2.
$$

This integer square proves $c_h(x)c_h(y)c_h(z)=1$. After writing $m=u+10k$, the slopes are $(70,120,168)$ and $1/70=1/120+1/168$. For $h=8,m=1$ the identity uses $(7,12,28)$.

Let $E$ denote the number of these triples. Direct counting gives

$$
\left|E-\left(\frac{N}{840}-\frac{h}{120}\right)\right|\le1.
\tag{5}
$$

Here $N/3<x\le 5N/12$, with $x$ odd. Both $y$ and $z$ are $4\bmod 8$ and belong to the disjoint intervals

$$
I_y=(4N/7,5N/7-h],\qquad I_z=((4N+7h)/5,N],
$$

respectively. These are subintervals of $(N/2,N]$ under $N\ge7h$. Each of $x,y,z$ is injective in $m$. Give each new triple weight $1/3$.

### 4.2 Initial ladder weights and a local replacement

Start with every eligible odd parent at weight $1/2$ and every eligible parent $4\bmod8$ at weight one. All other ladder weights start at zero. Write $W_0$ for the ladder weight at this stage. Counting parents up to $(N-h)/2$ gives

$$
\left|W_0-\frac{3(N-h)}{16}\right|\le\frac32.
$$

Each odd parent uses an odd index and two children $2\bmod4$, each of which occurs at most twice as a child. The parents $4\bmod8$ have disjoint children divisible by eight, by §3.2. The $x$ indices can accept weight $1/3$ in addition to at most $1/2$. The indices in

$$
S=\{Y:N/2<Y\le N,\quad Y\equiv4\pmod8\}
$$

are unused by the initial ladders. Only the new $y,z$ indices have loads there so far.

For $Y,Y+h,Y+2h,Y+3h\in S$, write $a=Y/4$. The following change uses a parameter $0\le g(Y)\le1/2$.

| Triple | Change in weight |
|---|---:|
| $L_a$ | $-g(Y)$ |
| $L_{2a}$ | $+g(Y)$ |
| $L_{2a+h}$ | $+g(Y)$ |

The parent $a$ is odd, at most $N/4$, and eligible because $2a+h\le N$. Each such parent is reduced at most once. Its load decreases, and the changes cancel exactly at $2a$ and $2a+h$. Each of the four displayed positions of $S$ gains $g(Y)$. The net increase in total weight is $g(Y)$. These statements add linearly even when new ladders share a parent. It remains to keep the summed load on $S$ at most one.

### 4.3 Periodic weights on the upper half

Split $(N/2,N]$ at the three internal endpoints of $I_y,I_z$ into four consecutive half-open intervals. In each interval, separate $S$ into chains of step $h$. There are at most $u$ chains per interval, since exactly $u$ residue classes modulo $8u$ are $4\bmod8$. Allow a replacement only if all four positions belong to the same chain in the same interval.

On a chain in $I_y$ the new indices are exactly the positions satisfying $Y\equiv12u\pmod{120}$. In $I_z$ they satisfy $Y\equiv28u\pmod{168}$. These descriptions follow by substituting $m=u+10k$ into $y,z$ and inverting the interval endpoints. Along the full arithmetic progression of a chain each congruence either has no solution or selects one residue of the chain coordinate modulo

$$
L_y=15/\gcd(15,u)\qquad\text{or}\qquad L_z=21/\gcd(21,u),
$$

respectively. Both periods are odd. Call selected positions *marked*. Exactly $2E$ positions are marked in $S$.

For chains without a solvable congruence use constant $g=1/4$. Otherwise place coordinate $0$ at any solution on the full progression. For integer position $j$ choose the following periodic $g_j$ with period $L$.

| Period | Residues modulo $L$ | Value there | Value elsewhere |
|---|---|---:|---:|
| $L=4k+3$ | $4i$ for $0\le i\le k$ | $0$ | $1/3$ |
| $L=4k+1$ | $1+4i$ for $0\le i<k$ | $1/2$ | $1/6$ |

These weights satisfy

$$
g_j+g_{j-1}+g_{j-2}+g_{j-3}
=1-\tfrac13\mathbf1_{j\equiv0\pmod L}.
\tag{6}
$$

For $L=4k+3$, successive zeros are spaced by four except for one gap of three across the period boundary. A four-position window sees one zero, or two when it ends at residue zero. For $L=4k+1$, $k\ge1$, successive high values are four apart except for a gap of five. Only the window ending at zero misses them all. For $L=1$ the weight is constantly $1/6$, giving $2/3$. This also explains why the shortened periods need no coprimality assumption on $u$.

Restrict the starts to those with all four positions inside their finite chain. Deleting starts can only lower the load. By (6) the load, including the $1/3$ at a marked index, is at most one. At every position except possibly the first and last three in each chain, equality holds.

### 4.4 Counting the gain

Put $G=\sum_Y g(Y)$ over allowed starts. Summing the replacement loads and losing at most six units on each of at most $4u$ chains gives

$$
|S|-2E/3-3h\le4G\le |S|-2E/3.
$$

The new total is $W=W_0+E/3+G$. Since $\big||S|-N/16\big|\le1$, we obtain

$$
\begin{aligned}
W&\ge \frac{3(N-h)}{16}-\frac32+\frac{N}{64}-\frac14
       +\frac16\left(\frac{N}{840}-\frac h{120}-1\right)-\frac{3h}{4}\\
 &\ge \left(\frac{13}{64}+\frac1{5040}\right)N-h-2.
\end{aligned}
$$

The upper estimates give $W=(13/64+1/5040)N+O(h)$ as well. This proves (4) and its correlation consequence by (2). $\square$

For $h=8$ and $N=2\,016\,000$, the construction has $E=2400$ and $W=409896$. Since $8\mid N$, the price of all indices for the ladder is exactly $13N/64=409500$. The improvement comes from using the two families together. A bound on the number of triples from a single progression, such as the bound in Paper 6, §2, does not control this operation.

## 5. What packing leaves to prove

Even an ideal fractional packing of triples has $3W=\sum_m\ell_m\le N$. Consequently (2) alone cannot certify a lower bound above $-N/3$. It also ignores the difference between one and three positive signs in a triple. For a triple with product $+1$,

$$
\mathbf1_{\text{all three positive}}=\frac{1+c_h(x)+c_h(y)+c_h(z)}4.
$$

This surplus has a direct interpretation at shift $2h$. On the ladder $(n,2n,2n+2h)$ the three correlations at shift $2h$ are $c_{2h}(n),c_h(n),c_h(n+h)$. Thus the surplus event is precisely

$$
\lambda(n)=\lambda(n+h)=\lambda(n+2h).
$$

Section 9 will return to this event. First we need an estimate that detects large ordinary averages of either sign without cancellation between different cutoffs.

## 6. Mean-square control of the ordinary average

### 6.1 External input and order of limits

For a bounded sequence $b_N$ and real $1\le U<V$ write

$$
\mathcal L_{U,V}b=\frac1{\log(V/U)}\sum_{U<N\le V}\frac{b_N}{N}.
$$

All limits below with $V/U\to\infty$ run over **every** such sequence of endpoints. The lower endpoint may stay bounded. We have $\mathcal L_{U,V}1=1+O(1/\log(V/U))$.

**Logarithmic input (Tao).** For fixed positive integers $a,c$ and nonnegative integers $b,d$ with $ad-bc\ne0$,

$$
\mathcal L_{U,V}\big(\lambda(aN+b)\lambda(cN+d)\big)\longrightarrow0
\qquad(V/U\to\infty).
\tag{7}
$$

This is [Terence Tao, *The logarithmically averaged Chowla and Elliott conjectures for two-point correlations*, Theorem 1.2](https://arxiv.org/pdf/1509.05422#page=2), also stated in Paper 1, §16.1. Use $x=V$ and $\omega(x)=V/U$. To see the sequential quantifier, a failing sequence would have a subsequence with strictly increasing $V$. Prescribe $\omega$ there and use $\omega(x)=x$ elsewhere. This satisfies the theorem's hypotheses. We never take $\omega=2$ in (7).

**Theorem 4 (mean square of an ordinary affine average).** With the same fixed parameters, let

$$
a_n'=\lambda(an+b)\lambda(cn+d),\qquad
A(N)=\frac1N\sum_{n\le N}a_n'.
$$

Then

$$
\boxed{\mathcal L_{U,V}|A|^2\longrightarrow0\qquad(V/U\to\infty).}
\tag{8}
$$

In particular, (8) holds for $C_h(N)$ and for $R_{p,q,h}(N)/N$ of [Paper 3](Paper3_Affine_Correlations_and_Progression_Reduction.md) for every fixed distinct pair $p,q$ and $h>0$. Squaring before averaging over cutoffs is essential here.

### 6.2 A transfer identity

Let $S(t)=\sum_{1\le n\le t}v_n$ with $|v_n|\le1$. For an integer $q\ge1$,

$$
\sum_{U<N\le V}\frac{S(N/q)}{N^2}
=\frac1q\sum_{U/q<n\le V/q}\frac{v_n}{n}+O(1).
\tag{9}
$$

Indeed $S(t/q)$ is constant on each $[N,N+1)$, and $|S(N/q)|\le N$. Replacing $1/N^2$ by $\int_N^{N+1}t^{-2}\,dt$ costs at most $1/N^2$ per term. The two endpoint pieces cost $O(1)$. The resulting integral equals the displayed main term plus $S(U/q)/U-S(V/q)/V$, by summing the jumps at $qn$. This proves (9). For fixed $q$ and a sequence satisfying (7), divide by $\log(V/U)$ to obtain a zero limit. If $U/q<1$, moving it to 1 changes the sum by at most one term and the logarithmic width by at most $\log q$.

### 6.3 Aligning the first affine factor

Fix a finite, nonempty set $\mathcal P$ of primes $p>b$ coprime to $a$, all in the same residue class modulo $a$. Write $k=|\mathcal P|$ and $\sigma=\sum_{p\in\mathcal P}1/p$. We can arrange arbitrarily large $\sigma$ in a single such class. Removing finitely many primes preserves divergence of the prime reciprocal sum (Paper 1, §21.3), and there are finitely many classes. For $a=1$ use the unique class.

Define $D(n)=\sum_{p\in\mathcal P}\mathbf1_{p\mid an+b}$. Each divisibility condition picks one residue modulo $p$, and each pair picks one modulo $pq$. Their counts differ from $N/p,N/(pq)$ by at most one. Thus

$$
\begin{aligned}
\sum_{n\le N}D(n)&\ge N\sigma-k,\\
\sum_{n\le N}D(n)^2&\le N\left(\sigma+\sigma^2-\sum_p p^{-2}\right)+k^2,\\
\sum_{n\le N}(D(n)-\sigma)^2&\le N\sigma+k^2+2k\sigma.
\end{aligned}
\tag{10}
$$

Here and below prime sums in this proof are over $\mathcal P$. Cauchy–Schwarz with $|a_n'|=1$ shows that $J_N=\sum_{n\le N}D(n)a_n'$ satisfies

$$
\left|A(N)-\frac{J_N}{N\sigma}\right|^2
\le\frac1{\sigma}+\frac{k^2+2k\sigma}{N\sigma^2}.
\tag{11}
$$

Choose $1\le r\le a$ with $pr\equiv b\pmod a$ for every $p\in\mathcal P$. This is where the common residue class matters. Then $s_p=(pr-b)/a$ is an integer with $1\le s_p\le p$. All positive solutions to $p\mid an+b$ are exactly $n=pj+s_p$ for $j\ge0$. In that parametrization

$$
an+b=p(aj+r),\qquad cn+d=cpj+cs_p+d=:F_p(j).
$$

Consequently, with the cutoffs kept inside the sum,

$$
J_N=-\sum_{j=0}^{N-1}\lambda(aj+r)U_j(N),\qquad
U_j(N)=\sum_{p:\,pj+s_p\le N}\lambda(F_p(j)).
\tag{12}
$$

Complete multiplicativity and $\lambda(p)=-1$ give the common minus sign. There are at most $N$ rows. Put $G_N=N^{-1}\sum_{j=0}^{N-1}U_j(N)^2$. Then $J_N^2/N^2\le G_N$.

### 6.4 The signed off-diagonal terms

The diagonal of $G_N$ is $N^{-1}\sum_{n\le N}D(n)=\sigma+O(k/N)$. For $p<q$ the row intersection includes $1\le j\le\lfloor N/q\rfloor-1$ and excludes $j>\lfloor N/q\rfloor$. Replacing the actual rows by $1\le j\le N/q$ costs at most two terms, including $j=0$. Therefore

$$
G_N=\sigma+\frac2N\sum_{p<q}\sum_{1\le j\le N/q}
\lambda(F_p(j))\lambda(F_q(j))+O(k^2/N).
\tag{13}
$$

For these fixed pairs the determinant is

$$
cp(cs_q+d)-cq(cs_p+d)=\frac{c(p-q)(ad-bc)}a\ne0.
$$

Both offsets are nonnegative. Apply (7) and (9) to each pair **before** increasing the finite set. The error in (13) has logarithmic mean tending to zero since $\sum N^{-2}<\infty$. We obtain $\mathcal L_{U,V}G\to\sigma$. Absolute values inside the pair sum would invalidate this step.

Finally $(x+y)^2\le2x^2+2y^2$, (11) and (12) give

$$
|A(N)|^2\le \frac{2}{\sigma}
+\frac{2(k^2+2k\sigma)}{N\sigma^2}+\frac{2G_N}{\sigma^2}.
$$

Taking the limit superior as $V/U\to\infty$ with $\mathcal P$ fixed gives at most $4/\sigma$. Now let $\sigma\to\infty$ using the class chosen in §6.3. Nonnegativity proves (8). $\square$

### 6.5 Simultaneous cancellation and the block criterion

For finitely many fixed affine pairs indexed by $i$ and any $\epsilon>0$,

$$
\mathcal L_{U,V}\mathbf1_{\max_i |A_i(N)|>\epsilon}
\le \epsilon^{-2}\sum_i\mathcal L_{U,V}|A_i|^2\longrightarrow0.
\tag{14}
$$

Thus there are arbitrarily large common good cutoffs. Enumerating the countably many admissible integer quadruples, one may choose an increasing $N_j$ good to tolerance $1/j$ for the first $j$ pairs. For each fixed pair, $A_i(N_j)\to0$. This proves the joint-subsequence assertion of [Paper 5, §3](Paper5_Affine_Estimates_and_Triple_Extensions.md). Merely nesting individual zero subsequences there was unjustified. Individual subsequences can be disjoint.

There is a further consequence for Paper 1, §28.3. For fixed $q$, (8) and Cauchy–Schwarz give $\mathcal L_{U,V}|A|\to0$. Grouping $N$ by $m=\lfloor N/q\rfloor\ge1$, the harmonic mass of each group is at most $1/m$. Hence also $\mathcal L_{U,V}|A(\lfloor N/q\rfloor)|\to0$, with $A(0)=0$ and at most two boundary groups of bounded mass. For $j\ge1$ define

$$
a_j=2^j,\qquad \mathcal Q_j=\{p\text{ prime}:a_j\le p<2a_j,\ p\nmid h\},\qquad k_j=|\mathcal Q_j|.
$$

For every **fixed** block with $k_j>0$ it follows that

$$
\mathcal L_{U,V} e_j^{\rm full}\longrightarrow0,\qquad
e_j^{\rm full}(N)=\frac{2a_j}{Nk_j^2}
\sum_{p<q\in\mathcal Q_j}|R_{p,q,h}(N/q)|.
\tag{15}
$$

Indeed each normalized summand $|R_{p,q,h}(N/q)|/N$ is bounded by $|A(\lfloor N/q\rfloor)|/q$ for its pair. Equation (15) gives no bound on $\limsup_N e_j^{\rm full}(N)$ and no uniform rate over growing blocks.

## 7. From sparse exceptional scales to one-sided drift

The next lemma concerns the entire running-average history. For real $x>0$ define $A(x)=x^{-1}\sum_{n\le x}a_n'$ with $|a_n'|\le1$, allowing an arbitrary real sequence in this section. Use the real denominator also between integers.

**Lemma 5 (one-sided drift).** Suppose (8) holds on every expanding logarithmic window. For any one fixed $\rho>1$,

$$
A(N)\to0
\quad\Longleftrightarrow\quad
\limsup_{N\to\infty}\big(A(\rho N)-A(N)\big)\le0.
\tag{16}
$$

**Proof.** The forward implication follows by rounding real cutoffs. For the converse put $f(t)=A(e^t)$ for $t\ge0$ and $\tau=\log\rho$. For $v\ge s\ge0$,

$$
|f(v)-f(s)|\le2(1-e^{s-v})+e^{-v}\le 2(v-s)+e^{-s}.
\tag{17}
$$

Indeed there are at most $e^v-e^s+1$ new terms, and the change of the denominator costs at most $1-e^{s-v}$. In particular replacing $e^t$ by $\lfloor e^t\rfloor$ in both arguments of the drift costs $O_\rho(e^{-t})$. Thus $f(t+\tau)\le f(t)+o(1)$ in the sense of a uniform upper error on tails.

By (8),

$$
\frac1{B-A_0}\int_{A_0}^B |f(t)|^2\,dt\longrightarrow0
\qquad (0\le A_0<B,\ B-A_0\to\infty).
\tag{18}
$$

To check this, on $[N,N+1)$ the difference between $A(x)$ and $A(N)$ is at most $1/N$. The integral against $dx/x$ of the square differs from $|A(N)|^2/N$ by $O(1/N^2)$ per full interval. The two boundary pieces cost $O(1)$ in total.

If convergence fails, choose $0<\epsilon\le1$ such that either $f(t)\ge\epsilon$ arbitrarily late or $f(t)\le-\epsilon$ arbitrarily late. For each $J\ge1$ choose a threshold beyond which every forward increment over $\tau$ is at most $\epsilon/(2J)$ and $e^{-t}\le\epsilon/8$. Choose such an exceptional $t$ at least $J\tau$ past the threshold. A positive peak gives $f(t-j\tau)\ge\epsilon/2$ for $0\le j<J$ by propagating backwards. A negative peak gives $f(t+j\tau)\le-\epsilon/2$ by propagating forwards.

Put $\delta=\min(\tau/2,\epsilon/16)$. On the interval of length $\delta$ to the right of each of these $J$ points, (17) gives $|f|\ge\epsilon/4$. These disjoint intervals fit inside a window of length $J\tau$. Its mean square is at least $\delta\epsilon^2/(16\tau)$, contradicting (18) as $J\to\infty$. $\square$

The use of windows with arbitrary starting points is necessary in this proof. A mean-square statement only for $U=1$ would not justify (18).

### 7.1 A single fixed shell for Liouville

**Theorem 6.** For fixed $h\ge1$ the following statements are equivalent.

1. $C_h(N)\to0$.
2. $\displaystyle\limsup_{N\to\infty}\frac{T_h(2N)-2T_h(N)}{N}\le0$.
3. For one prescribed $\rho>1$, for example $\rho=2$,
   $\displaystyle W_\rho(X):=\sum_{X/\rho<n\le X}c_h(n)/n\to0$ through all integer $X$.

**Proof.** Theorem 4 applies with $(a,b,c,d)=(1,0,1,h)$. Lemma 5 at ratio 2 proves the equivalence of 1 and 2. If 1 holds, summation by parts gives

$$
W_\rho(x)=C_h(x)-C_h(x/\rho)+\int_{x/\rho}^x C_h(t)\frac{dt}{t}=o(1).
$$

Conversely, moving an integer endpoint to any real $x$ within one unit changes $W_\rho$ by $O_\rho(1/x)$ for large $x$. Put $H(x)=\sum_{n\le x}c_h(n)/n$ and take empty sums to be zero. Integrating its step function gives the exact identities

$$
C_h(x)=H(x)-\frac1x\int_0^x H(t)\,dt,\qquad
C_h(x)-C_h(x/\rho)=W_\rho(x)-\frac1x\int_0^x W_\rho(t)\,dt.
$$

Under 3 both terms in the last expression tend to zero. Apply Lemma 5 at ratio $\rho$. $\square$

Paper 1, Proposition 4, gives bounded sign sequences with cancellation on a prescribed shell and on expanding windows, yet oscillating ordinary means. Those sequences cannot satisfy (8), by Lemma 5 and the displayed identities. The extra input here is the prime-divisor proof of (8) for Liouville.

### 7.2 Sparse peaks despite mean-square cancellation

Let $M_j=2^{j^2}$ for $j\ge1$. Take $a_n'=1$ on each $(M_j,2M_j]$ and $a_n'=(-1)^n$ elsewhere. Then $A(M_j)\to0$ and $A(2M_j)\to1/2$. Indeed the earlier modified intervals have total length $O(M_{j-1})=o(M_j)$ and the background has bounded partial sums.

Nevertheless (8) holds. For $M_j\le N<M_{j+1}$ we have $|A(N)|\le C M_j/N$ for an absolute $C$, by summing the preceding lengths. The contribution $\sum |A(N)|^2/N$ on any part of one such range is $O(1)$ by the convergent tail of $\sum N^{-3}$. A logarithmic window of length $L$ meets $O(1+\sqrt{L})$ ranges because their endpoints in the log coordinate are $j^2\log 2$. Dividing by $L$ proves (8). This example violates condition 2 of Theorem 6. It models the remaining logical gap and makes no multiplicativity claim.

## 8. An arithmetic estimate that would close the drift

Write $D_h(N)=T_h(2N)-2T_h(N)$, the second interval's signed sum minus the first's. Theorem 6 requires only the upper bound $D_h(N)\le o(N)$, meaning that its positive part is $o(N)$. For finite $\mathcal P$ as in Paper 1, §21, put

$$
\psi_N(n)=\mathbf1_{N<n\le2N}-\mathbf1_{1\le n\le N},\qquad
B^\Delta_{\mathcal P,h}(N)=\sum_{p\in\mathcal P}\sum_{m\le2N/p}
\psi_N(pm)\lambda(m)\lambda(pm+h).
$$

Counting multiples over $[1,2N]$ as in Paper 1, Lemma 1, gives variance at most $2N\sigma+2k\sigma$ for the divisor count. The coefficient $\psi_N$ has modulus one on that support. Cauchy–Schwarz and $\lambda(pm)=-\lambda(m)$ therefore give

$$
\left|\frac{D_h(N)}N+\frac{B^\Delta_{\mathcal P,h}(N)}{N\sigma}\right|
\le 2\sqrt{\frac{1+k/N}{\sigma}}.
\tag{19}
$$

For $\mathcal P=\{p\le N^{1/4}:p\nmid h\}$ the error vanishes. Hence the precise missing prime estimate equivalent to (1) at this $h$ is

$$
\boxed{\liminf_{N\to\infty}\frac{B^\Delta_{\mathcal P,h}(N)}{N\sigma}\ge0.}
\tag{20}
$$

This sign direction follows from the minus sign in the divisor identity. Taking absolute values at this stage loses that direction.

### 8.1 A sufficient signed estimate in fixed prime blocks

There is a separate way to estimate the drift through prime pairs. In a full fixed dyadic block $\mathcal Q_j$ from Paper 1, §28.3, define

$$
H_{p,q}(N)=\sum_{m\le 2N/q}\psi_N(pm)\psi_N(qm)
\lambda(pm+h)\lambda(qm+h),\qquad p<q.
$$

Here $q<2p$, so the weight is negative exactly on $N/q<m\le N/p$ inside this support. In the raw-cutoff notation $R_{p,q,h}(x)=\sum_{m\le x}\lambda(pm+h)\lambda(qm+h)$,

$$
H_{p,q}(N)=R_{p,q,h}(2N/q)-2R_{p,q,h}(N/p)+2R_{p,q,h}(N/q).
\tag{21}
$$

For $k_j>0$ put

$$
s_j(N)=\frac{a_j}{Nk_j^2}\left[\sum_{p<q\in\mathcal Q_j}H_{p,q}(N)\right]_+,
\qquad [x]_+=\max(x,0),
$$

and set $s_j=0$ for an empty block. The positive part is taken **after summing the pairs**. We have $0\le s_j\le1$.

**Proposition 7.** Write $\sigma_j=\sum_{p\in\mathcal Q_j}1/p$ and $\sigma^{(J)}=\sum_{j\le J}\sigma_j$. A sufficient condition for (1) at fixed $h$ is

$$
\liminf_{J\to\infty}\limsup_{N\to\infty}
\frac{1}{\sigma^{(J)}}\sum_{j\le J}\sigma_j s_j(N)=0.
\tag{22}
$$

**Proof.** Use $\mathcal P=\bigcup_{j\le J}\mathcal Q_j$ with $\sigma=\sigma^{(J)}>0$ in (19). For the part $B_j^\Delta$ of $B^\Delta$ in one block, Cauchy–Schwarz on $m\le2N/a_j$ gives

$$
|B_j^\Delta|^2\le \frac{2N}{a_j}
\left(\sum_{p\in\mathcal Q_j}\lfloor 2N/p\rfloor+2\sum_{p<q\in\mathcal Q_j} H_{p,q}(N)\right).
$$

The diagonal is at most $2Nk_j/a_j$. Thus $|B_j^\Delta|/N\le 2\sqrt{k_j}/a_j+2k_j\sqrt{s_j}/a_j$. Sum over blocks using $k_j\le a_j$, $k_j/a_j\le2\sigma_j$ and $\sum_{j\ge1}2^{-j/2}=1+\sqrt2$. Weighted Cauchy–Schwarz yields

$$
\frac{|D_h(N)|}{N}\le2\sqrt{\frac{1+k/N}{\sigma}}
+\frac{2(1+\sqrt2)}{\sigma}
+4\sqrt{\frac1\sigma\sum_{j\le J}\sigma_j s_j(N)}.
\tag{23}
$$

Take the limit superior in $N$ first, then a sequence of $J$ realizing the limit inferior in (22). The mass $\sigma^{(J)}$ diverges. Theorem 6 concludes the proof. $\square$

For each fixed $j$, (21) and the argument for (15) give $\mathcal L_{U,V}s_j\to0$. The gap in (22) is the ordinary limit superior at exceptional cutoffs. The proof of Proposition 7 bounds both signs of $D_h$ and so gives a sufficient route, without asserting that (22) is necessary.

### 8.2 Selecting blocks at the observed cutoff

**Follow-up.** [Paper 10](Paper10_Excluding_Prime_Block_Concentration.md) rules out recurrence of (23c) using an additional cofactor estimate from Hughes's Theorem 12. It identifies a weaker averaged hypothesis (W) for that step. The arguments within Paper 9 alone stop at the necessary pattern below.

**Corollary 7.1.** For $\eta>0$ write

$$
\Gamma_h(N,\eta)=\sum_{\substack{j\ge1,\ 2^{j+1}\le N\\s_j(N)\le\eta}}\sigma_j.
$$

If $\Gamma_h(N,\eta)\to\infty$ for every fixed $\eta>0$, then $C_h(N)\to0$. The blocks counted by $\Gamma_h$ may carry a vanishing fraction of the total reciprocal mass.

**Proof.** The finite estimate (23) holds with any nonempty union of whole blocks of positive mass in place of the prefix. The divisor variance holds separately for every finite prime set. Thus choosing the blocks after observing their sums costs no additional error. Take the blocks defining $\Gamma=\Gamma_h(N,\eta)>0$. Their primes are at most $N$, so $k/N\le1$. Equation (23) becomes

$$
\frac{|D_h(N)|}{N}\le 2\sqrt{2/\Gamma}+\frac{2(1+\sqrt2)}{\Gamma}+4\sqrt\eta.
\tag{23a}
$$

Let $N\to\infty$ for fixed $\eta$, then let $\eta\downarrow0$. Apply Theorem 6. $\square$

In particular (22) implies this hypothesis. Given $\eta>0$ and any mass $R>0$, choose a fixed $J$ in (22) with $\sigma^{(J)}>2R$ and limit superior below $\eta/2$. Eventually less than half the mass in this prefix can have $s_j(N)>\eta$. The rest contributes more than $R$ to $\Gamma_h$.

**What is proved about $\Gamma_h$.** For each fixed $R,\eta>0$,

$$
\mathcal L_{U,V}\mathbf1_{\Gamma_h(N,\eta)\le R}\longrightarrow0.
\tag{23b}
$$

Indeed, take a fixed prefix with $\sigma^{(J)}>R$. Once the prefix is eligible, every failure requires at least one of its blocks to have $s_j(N)>\eta$. Its indicator is bounded by $\eta^{-1}\sum_{j\le J}s_j(N)$. The finite initial cutoffs have bounded harmonic mass, and each fixed summand has vanishing logarithmic mean. This proves (23b). Replacing this exceptional-set conclusion by eventual exclusion of every failure would be an additional arithmetic theorem.

**Necessary pattern if Chowla fails.** Theorem 6 would give a $\delta\in(0,1]$ and arbitrarily large $N$ with $D_h(N)\ge\delta N$. For every integer $N\le M\le(1+\delta/8)N$,

$$
D_h(M)\ge D_h(N)-4(M-N)\ge\delta M/4.
$$

The first inequality just counts the new terms at the two cutoffs. On this entire interval one must have

$$
\boxed{\Gamma_h\big(M,(\delta/32)^2\big)<4096/\delta^2.}
\tag{23c}
$$

Otherwise the first two terms of (23a) together are smaller than $\delta/8$, and the last is $\delta/8$, a contradiction. Thus a failure would require positive signed pair sums above a fixed normalized threshold in all eligible blocks except for bounded reciprocal mass, throughout a fixed-ratio interval. The interval may move. Equation (23b) does not exclude such intervals.

## 9. A one-sided counting target for all shifts

Let $M_h(N)$ count the integers $1\le n\le N$ for which $\lambda(n)=\lambda(n+h)=\lambda(n+2h)$. The last two arguments may exceed $N$. Put $Q_h(N)=4M_h(N)/N-1$. By §5,

$$
\begin{aligned}
4M_h(N)-N
 &= T_{2h}(N)+T_h(N)+T_h(N+h)-T_h(h),\\
Q_h(N)&=2C_h(N)+C_{2h}(N)+r_h(N),\qquad |r_h(N)|\le2h/N.
\end{aligned}
\tag{24}
$$

The error bound follows by subtracting $T_h(N)$ from $T_h(N+h)$ and bounding both length-$h$ sums. Each $Q_h$ is itself the running average of a sequence in $\{-1,3\}$. Equation (24), Theorem 4 and the square-sum inequality give $\mathcal L_{U,V}|Q_h|^2\to0$ for each fixed $h$.

**Theorem 8.** The following family statements are equivalent.

1. Ordinary two-point Chowla holds for every fixed $h\ge1$.
2. $M_h(N)/N\to1/4$ for every fixed $h\ge1$.
3. For every fixed $h\ge1$,
   $$
   \boxed{\limsup_{N\to\infty}\frac{M_h(2N)-2M_h(N)}{N}\le0.}
   \tag{25}
   $$

**Proof.** Equation (24) gives 1 implies 2. Condition 2 implies 3 directly. For the reverse step, apply Lemma 5 to $Q_h/3$ at ratio 2. The drift of this normalized average is $2(M_h(2N)-2M_h(N))/(3N)$, so 3 implies 2.

To recover 1 from 2, fix $h$ and a positive integer $J$. Iterate (24) to obtain

$$
C_h(N)=\frac12\sum_{j=0}^{J-1}(-1/2)^j Q_{2^jh}(N)
+(-1/2)^J C_{2^Jh}(N)+E_{h,J}(N),\qquad
|E_{h,J}(N)|\le Jh/N.
\tag{26}
$$

For this fixed $J$, condition 2 applies at each of the finitely many shifts. Hence $\limsup_N|C_h(N)|\le2^{-J}$. Now send $J$ to infinity. This proves 1 without any uniformity assumption on a growing shift. $\square$

Condition (25) compares the count of monochromatic starts in $(N,2N]$ with that in $[1,N]$. For one specified $h$, it is sufficient to prove (25) at all of $h,2h,4h,\ldots$. A single count at $h$ alone controls a combination of two correlations. This is why (26) needs its order of limits.

## 10. Verification and research status

Run the two standard-library checks from the project directory.

~~~sh
python3 -B Chowla-Iota/verify_arithmetic_step.py
python3 -B Chowla-Iota/verify_paper9.py
~~~

The [Paper 9 verifier](verify_paper9.py) uses integer or rational arithmetic. It checks the content argument on finite families, disjointness, the dual prices, the mixed loads in twelfths, and the finite identities behind the logarithmic and drift arguments. The checks can detect errors in the constructions. They do not prove limiting statements.

| Result | Input | What it establishes |
|---|---|---|
| Theorem 1 | Formal content extraction | Rules out every formal constant negative product in this model |
| Theorems 2–3 | Complete multiplicativity, sign values | Optimal ladder density and a larger fractional weight for $v_2(h)=3$ |
| Theorem 4 | Prime averaging and (7) | Mean-square cancellation on expanding logarithmic windows for each fixed affine pair |
| Lemma 5 and Theorem 6 | Mean square and a one-sided increment | One fixed shell or a one-sided interval comparison suffices |
| Proposition 7 and Corollary 7.1 | Finite Cauchy–Schwarz estimates and Theorem 6 | Signed block tests, including selection at each cutoff |
| Theorem 8 | Theorem 4 and the exact surplus identity | Equivalent one-sided counting problem for the family of shifts |

**Remaining problem.** Prove (20) for every fixed shift, or (25) for every fixed shift. Neither is assumed in the packing or mean-square results. For the prime route, it suffices to rule out the simultaneous concentration in (23c) at arbitrarily large scales, for each fixed $h$ and $\delta$. For the counting route, an upper bound on the excess of monochromatic starts in the second interval would suffice. Improving a packing density alone cannot supply either estimate.
