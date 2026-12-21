# Excluding simultaneous prime-block concentration

## Paper 10 — A cofactor criterion for ordinary two-point Chowla

**Scope and dependency.** This paper addresses [Paper 9, §8.2, equation (23c)](Paper9_Triple_Packing_and_Ordinary_Chowla.md#82-selecting-blocks-at-the-observed-cutoff). We prove an implication from a stated estimate on sums over products of primes. The first estimate in [Scott D. Hughes, *Two-point Chowla and multiplicative functions at shifted primes*, Theorem 12, p. 5](https://arxiv.org/pdf/2612.15815v1#page=5) supplies that input. We use it as an external result from a preprint. Its proof is not reproduced or independently certified here. Hughes also states stronger ordinary correlation results. We do not invoke those results, and we claim no independent resolution or priority for Chowla.

### Abstract

Fix a positive shift $h$. An obstruction in Paper 9 would require almost all the reciprocal prime mass at certain cutoffs to lie in blocks with large positive signed pair sums. We show that the mass of blocks with small pair sums instead tends to infinity at **every** cutoff, assuming a cofactor estimate stated in §3. The proof uses the progression identity of Paper 3 and an extension of the divisor variance argument of Paper 1 to products of primes from separated bands. The variance argument needs only a qualitative estimate averaged over the choices of bands. A second proof gives an explicit logarithmic saving for each fixed block using a bounded normalization on the cofactor. The finite-block argument does not require a rate uniform in a growing shift or modulus.

## 1. Statement and the quantifier that matters

For $\lambda(n)=(-1)^{\Omega(n)}$ write

$$
T_h(N)=\sum_{n\le N}\lambda(n)\lambda(n+h),\qquad
C_h(N)=T_h(N)/N,\qquad D_h(N)=T_h(2N)-2T_h(N).
$$

Let $a_j=2^j$ for $j\ge1$. Write $\mathcal Q_j$ for the primes in $[a_j,2a_j)$ that do not divide $h$, $k_j=|\mathcal Q_j|$ and $\sigma_j=\sum_{p\in\mathcal Q_j}1/p$. These **outer blocks** stay fixed when estimating a pair. Define

$$
\begin{aligned}
R_{p,q,h}(X)&=\sum_{1\le m\le X}\lambda(pm+h)\lambda(qm+h),\\
\psi_N(n)&=\mathbf1_{N<n\le 2N}-\mathbf1_{1\le n\le N},\\
H_{p,q}(N)&=\sum_{m\le 2N/q}\psi_N(pm)\psi_N(qm)
                   \lambda(pm+h)\lambda(qm+h),\\
s_j(N)&=\frac{a_j}{Nk_j^2}
      \left[\sum_{\substack{p,q\in\mathcal Q_j\\p<q}}H_{p,q}(N)\right]_+,\\
\Gamma_h(N,\eta)&=\sum_{\substack{j\ge1,\ 2^{j+1}\le N\\s_j(N)\le\eta}}\sigma_j.
\end{aligned}
\tag{1}
$$

Here $[x]_+=\max(x,0)$, empty blocks have score zero, and sums at real cutoffs use integer indices.

**Theorem 1.** Under the cofactor hypothesis (W) of §3 for the specified fixed pairs, for each $h\ge1$ and each $\eta>0$,

$$
\boxed{\forall R>0\quad \exists N_0(h,\eta,R)\quad
       \forall N\ge N_0(h,\eta,R),\quad \Gamma_h(N,\eta)>R.}
\tag{2}
$$

In particular, for every $0<\delta\le1$, setting $\eta=(\delta/32)^2$ and $R=4096/\delta^2$ rules out the strict upper bound in (23c) even at one sufficiently large $M$. This excludes every interval of the kind required there. It follows that $\iota_d(c_h)=\lim_N C_h(N)=0$.

**What changes relative to Paper 9.** That paper proves that cutoffs with $\Gamma_h(N,\eta)\le R$ have vanishing relative harmonic mass on expanding logarithmic windows. This leaves room for isolated intervals of bounded logarithmic width. We will bound the pair sums on each fixed block for all large cutoffs. Only the latter conclusion supplies the final universal quantifier in (2). All estimates are qualitative in the choice of $N_0$.

## 2. A finite set of outer blocks suffices

**Lemma 2.** Suppose $R_{p,q,h}(X)=o(X)$ for each fixed pair of distinct primes $p<q$ lying in the same $\mathcal Q_j$, $j\ge2$. Then (2) holds.

**Proof.** Since $p<q<2p$, the product of the two signs in $H_{p,q}$ is negative precisely for $N/q<m\le N/p$ inside its support. Hence, exactly,

$$
H_{p,q}(N)=R_{p,q,h}(2N/q)-2R_{p,q,h}(N/p)+2R_{p,q,h}(N/q).
\tag{3}
$$

For each fixed pair this is $o(N)$. For fixed $j$, finitely many pairs imply $s_j(N)\to0$. Given $R$, take a **fixed** $J\ge2$ with $\sum_{j=2}^J\sigma_j>R$. Such $J$ exists by divergence of the sum of prime reciprocals, since only finitely many primes have been excluded. For each $2\le j\le J$ choose $N_j$ so $s_j(N)\le\eta$ for all $N\ge N_j$. Then

$$
N_0=\max(2^{J+1},N_2,\ldots,N_J)
$$

works in (2). No estimate for $j>J$ is used. $\square$

The omission of $j=1$ makes every pair in this proof odd. In particular the only shifts needed in the cofactor estimate below are positive even multiples of $h$.

### 2.1 Fixed progression and boundary terms

Fix one pair in Lemma 2. Use the notation

$$
Q=pq,\qquad b=ph,\qquad H=h(q-p)>0.
$$

Here $H$ is a shift, distinct from the signed sum $H_{p,q}(N)$. For $n=Qm+b$ we have $n=p(qm+h)$ and $n+H=q(pm+h)$. Since $\lambda(p)\lambda(q)=1$, [Paper 3, Lemma P](Paper3_Affine_Correlations_and_Progression_Reduction.md) gives

$$
R_{p,q,h}(2Y)-R_{p,q,h}(Y)
=\sum_{\substack{QY+b<n\le2QY+b\\n\equiv b\pmod Q}}
 \lambda(n)\lambda(n+H).
\tag{4}
$$

Define the dyadic progression sum

$$
S(x)=\sum_{\substack{x<n\le2x\\n\equiv b\pmod Q}}\lambda(n)\lambda(n+H).
$$

For $x=QY$, the difference between (4) and $S(x)$ is at most $2(1+b/Q)$ in absolute value. Each changed endpoint interval has length $b$ and contains at most $1+b/Q$ integers in the class. We never replace this progression by an unrestricted correlation. In particular $b$ need not be invertible modulo $Q$.

If $S(x)=o(x)$ for this fixed triple $(Q,b,H)$, the difference in (4) is $o(Y)$. For any $\epsilon>0$, sum the bound $\epsilon Y$ at $Y=X/2,X/4,\ldots$ as long as $Y\ge Y_0(\epsilon,p,q,h)$. Their sum is at most $\epsilon X$, and the omitted prefix costs at most $2Y_0$. Thus $R_{p,q,h}(X)=o(X)$ at every cutoff. It remains to prove the estimate for $S$.

## 3. Isolating the external arithmetic input

### 3.1 The inner prime bands

Put $L=\log x$ and take $x$ sufficiently large. The following parameters specialize [Hughes, §2, p. 7](https://arxiv.org/pdf/2612.15815v1#page=7). These **inner bands** move with $x$, unlike the fixed outer blocks of §1.

$$
c=8,\qquad \vartheta=\tfrac14,\qquad\kappa=\tfrac1{12},\qquad
w_1=L^{1/12},\qquad w_{i+1}=64w_i,\qquad
\mathcal P_i=\{\ell\text{ prime}:e^{w_i}<\ell\le e^{8w_i}\}.
$$

Use the largest $B$ with $8w_B\le L^{1/4}$. The bands are disjoint, and §7 below proves

$$
B=\frac{\log L}{6\log64}+O(1),\qquad
V_i=\sum_{\ell\in\mathcal P_i}\frac1\ell=\log8+O(1/w_i),\qquad
\sum_{i=1}^B V_i=\frac{\log L}{12}+O(1).
\tag{5}
$$

Fix a positive integer $K$ independent of $x$. Let $\mathcal T$ consist of all $K$-subsets of $\{1,\ldots,B\}$. For $T\in\mathcal T$, let $A_T$ consist of all products of exactly one prime from each $\mathcal P_i$, $i\in T$. Write $F=|\mathcal T|=\binom BK$. The empty initial range $B<K$ is irrelevant to a limit with $K$ fixed.

Eventually all band primes exceed $Q$. For a vector $\mathbf v=(v_i)_{i\in T}$ of units modulo $Q$, define

$$
A_T(\mathbf v)=
\left\{\prod_{i\in T}\ell_i:\ell_i\in\mathcal P_i,\ 
                     \ell_i\equiv v_i\pmod Q\right\},\qquad
v_*=\prod_{i\in T}v_i\bmod Q.
$$

Each $d\in A_T$ belongs to exactly one such part. If $dr=n+H$ with $d\in A_T(\mathbf v)$, then $n\equiv b\bmod Q$ exactly when $r\equiv(b+H)v_*^{-1}\bmod Q$. Only the product $v_*$ is inverted. Define the nonnegative quantity

$$
\mathcal E_{T,\mathbf v}(x)=
 \sum_{\substack{r\ge1\\r\equiv(b+H)v_*^{-1}\pmod Q}}
 \left|\sum_{\substack{d\in A_T(\mathbf v)\\ x<dr-H\le2x}}\lambda(dr-H)\right|.
\tag{6}
$$

The sum over $r$ is finite since $dr\le2x+H$.

**Example.** The outer pair $(p,q)=(5,7)$ at $h=1$ gives $Q=35$, $b=5$, $H=2$. Thus $n=35m+5$ and $n+2=35m+7$. If the chosen product $d$ is $2\bmod35$, then $r\equiv7\cdot18\equiv21\bmod35$. This cofactor is not invertible. Nevertheless $dr-2\equiv5\bmod35$, exactly the progression needed in (4). Discarding nonunit cofactors would lose this entire part of the sum.

### 3.2 A qualitative hypothesis and its source

For every fixed $(Q,b,H)$ arising in §2.1, it suffices that some fixed $K\ge1$ satisfy

$$
\boxed{\mathcal A(x):=\frac1{xF}\sum_{T\in\mathcal T}\sum_{\mathbf v}
                    \mathcal E_{T,\mathbf v}(x)\longrightarrow0.}
\tag{W}
$$

This asks for an average over $T$. Individual sets of bands may be exceptional. The inner sum has a single Liouville factor on shifted products. The absolute value comes **after** summing over $d$ and **before** summing over cofactors $r$.

**Source check.** We use only the first inequality of [Hughes, Theorem 12](https://arxiv.org/pdf/2612.15815v1#page=5), with the function class specified in [his Theorem 1](https://arxiv.org/pdf/2612.15815v1#page=1). Here is the complete substitution.

| Parameter or restriction | Choice and check |
|---|---|
| Bands | $c=8\ge2$, $0<\vartheta=1/4<1/2$, $0<\kappa=1/12<\min(1/4,1/6)$, standard start and ratio $8c$ |
| Saving and number of bands | Take $A=1$. Use the resulting fixed $K=K_0$, independent of $x,T,\mathbf v$. |
| Shift | $\nu=H$ is a fixed nonzero integer. The source uses $dr-\nu$ in $(x,2x]$. |
| Function | $g=\lambda$ is multiplicative, bounded by one, and equals $-1$ at every prime, including all primes above $\exp(L^{1-\kappa})$. |
| Prime coefficients | For $\ell\in\mathcal P_i$ with $i\in T$ take $\xi(\ell)=\mathbf1_{\ell\equiv v_i\bmod Q}$. Set other prime coefficients to one. Their product on $A_T$ is exactly $\mathbf1_{A_T(\mathbf v)}$. |
| Auxiliary sieve level | If needed for the joint statement, take $w=L^{B_0}$ for the source's fixed exponent $B_0$. Eventually $w\le\exp(L^{1-\kappa})$. It does not enter the first sum. |
| Restriction on $r$ | Dropping the restriction increases the sum of absolute values. No character expansion or inverse of $r$ is required. |

The cited estimate thus gives $\mathcal E_{T,\mathbf v}(x)\ll_H x/L$ uniformly in $T$ and $\mathbf v$ for the fixed parameters. There are at most $Q^K$ vectors per $T$. In particular,

$$
\mathcal A(x)\ll_{Q,H,K}1/L.
\tag{7}
$$

This proves (W) **using the cited estimate**. The dependence on $Q,H$ is harmless only because §2 fixes the outer pair first. The proof that follows makes the precise cost of dispensing with this estimate visible.

## 4. Divisor variance and the proof of exclusion

The argument here extends the divisor count in [Paper 1, §21](Paper1_Discrete_Iota_and_Chowla.md) to squarefree products. Sharing a band is the only possible source of a common prime. This controls the replacement error even when (W) has no rate.

### 4.1 A finite inequality

Put $\mathcal D=\bigcup_T A_T$, $D=|\mathcal D|$, and

$$
W(m)=\sum_{d\in\mathcal D}\mathbf1_{d\mid m},\qquad
V=\sum_{d\in\mathcal D}\frac1d=\sum_T\prod_{i\in T}V_i,\qquad
I=\{n:x<n\le2x,\ n\equiv b\pmod Q\},\qquad P=|I|.
$$

The union is disjoint by unique factorization. Suppose every $d$ is coprime to $Q$ and $V>0$. Define

$$
\mathcal C=\sum_{d,e\in\mathcal D}\frac{\gcd(d,e)-1}{de},
\qquad
\mathcal V=\sum_{n\in I}(W(n+H)-V)^2.
$$

**Lemma 3.** For any finite system of disjoint bands as above,

$$
\begin{aligned}
\mathcal V&\le (x/Q)\mathcal C+(D+V)^2,\\
V|S(x)|&\le \sum_{T,\mathbf v}\mathcal E_{T,\mathbf v}(x)
                       +\sqrt{P\mathcal V}.
\end{aligned}
\tag{8}
$$

**Proof.** The conditions $d\mid n+H$ and $n\equiv b\bmod Q$ determine one class modulo $Qd$. Two simultaneous divisors replace $d$ by $\operatorname{lcm}(d,e)$. Each count differs from its interval length divided by its modulus by at most one. Thus

$$
\begin{aligned}
|P-x/Q|&\le1,\\
\left|\sum_{n\in I}W(n+H)-(x/Q)V\right|&\le D,\\
\left|\sum_{n\in I}W(n+H)^2-(x/Q)(V^2+\mathcal C)\right|&\le D^2.
\end{aligned}
$$

Here $1/\operatorname{lcm}(d,e)=\gcd(d,e)/(de)$. Expanding the square gives the first inequality of (8), including the rounding cost $D^2+2VD+V^2$.

For the second, let $S_W=\sum_{n\in I}\lambda(n)\lambda(n+H)W(n+H)$. Cauchy–Schwarz gives $|VS(x)-S_W|\le\sqrt{P\mathcal V}$. Write $n+H=dr$. Complete multiplicativity gives $\lambda(dr)=(-1)^K\lambda(r)$ even if $d$ and $r$ share a prime. The exact expansion is

$$
S_W=(-1)^K\sum_{T,\mathbf v}
   \sum_{\substack{r\ge1\\r\equiv(b+H)v_*^{-1}\pmod Q}}\lambda(r)
   \sum_{\substack{d\in A_T(\mathbf v)\\x<dr-H\le2x}}\lambda(dr-H).
\tag{9}
$$

Taking absolute values at the cofactor level proves (8). $\square$

### 4.2 Counting overlaps

By (5) choose fixed $0<m_0<M_0$ so $m_0\le V_i\le M_0$ for all bands once $x$ is large. Then

$$
m_0^K F\le V\le M_0^K F,\qquad D\le \exp(K L^{1/4})=x^{o(1)}.
$$

The bound on $D$ counts distinct positive integers up to the largest possible product. For $T,U\in\mathcal T$ with $T\cap U=\varnothing$, every corresponding pair $d,e$ is coprime and contributes zero to $\mathcal C$. Otherwise

$$
\sum_{d\in A_T,\ e\in A_U}\frac{1}{\operatorname{lcm}(d,e)}
\le\prod_{i\in T\triangle U} V_i
    \prod_{i\in T\cap U}(V_i^2+V_i).
\tag{10}
$$

For a common band the exact factor is $V_i^2-\sum_{\ell\in\mathcal P_i}\ell^{-2}+V_i$. Distinct primes give the first two terms, equal primes the last. Independence of the **choices in the finite product** gives (10), with no probabilistic independence assumption on divisibility.

For each fixed $T$, at most $K\binom{B-1}{K-1}=FK^2/B$ choices of $U$ meet $T$, by the union bound. With $C_0=\max(1,M_0,M_0^2+M_0)$ this gives

$$
0\le\mathcal C\le C_0^{2K}F^2 K^2/B,\qquad
\mathcal C/V^2\ll_K 1/B.
$$

Consequently (8), with $P\le x/Q+1$, gives the transfer estimate

$$
\boxed{\frac{|S(x)|}{x}\le
\frac{F}{V}\mathcal A(x)
+O_{Q,K}\!\left(B^{-1/2}+x^{-1/2+o(1)}\right).}
\tag{11}
$$

All terms except $\mathcal A$ have been controlled by counting. Equivalently, if $|S(x)|\ge\epsilon x$ at arbitrarily large cutoffs, then along those cutoffs $\mathcal A(x)\ge m_0^K\epsilon/2$ eventually. This is a concrete obstruction for a proof that aims to replace the external input.

### 4.3 Consequences at every cutoff

Under (W), (11) gives $S(x)=o(x)$. Section 2.1 then gives $R_{p,q,h}(X)=o(X)$ for the fixed pair. Lemma 2 proves (2) and excludes (23c). This argument used no uniform estimate over different outer blocks.

For completeness we derive the ordinary discrete-Iota limit without a logarithmic-to-ordinary inference. Fix $J$ and let $\mathcal P=\bigcup_{2\le j\le J}\mathcal Q_j$ have positive reciprocal mass $\sigma$, with $k=|\mathcal P|$. Write $A(n)=\sum_{p\in\mathcal P}\mathbf1_{p\mid n}$. Counting multiples and pairs gives

$$
\sum_{n\le N}(A(n)-\sigma)^2\le N\sigma+2k\sigma.
$$

Indeed $\sum A\ge N\sigma-k$ and $\sum A^2\le N(\sigma+\sigma^2)$. By Cauchy–Schwarz and $\lambda(pm)=-\lambda(m)$,

$$
|C_h(N)|\le\sqrt{\frac{1+2k/N}{\sigma}}
+\frac{1}{N\sigma}\sum_{j=2}^J
\left|\sum_{m\le N/a_j}\lambda(m)
            \sum_{\substack{p\in\mathcal Q_j\\pm\le N}}\lambda(pm+h)\right|.
\tag{12}
$$

For a fixed $j$, the square of the absolute sum is at most

$$
\frac{N}{a_j}
\left(\sum_{p\in\mathcal Q_j}\lfloor N/p\rfloor
        +2\sum_{\substack{p,q\in\mathcal Q_j\\p<q}}R_{p,q,h}(N/q)\right)
\le \frac{N^2 k_j}{a_j^2}+o_j(N^2).
$$

Here $h$ is fixed. The cross terms only use pairs already treated by (11). Taking $N\to\infty$ in (12) with $J$ fixed, and using $k_j\le a_j$, gives

$$
\limsup_{N\to\infty}|C_h(N)|
\le \sigma^{-1/2}+\frac{1}{\sigma}\sum_{j=2}^J\frac{\sqrt{k_j}}{a_j}
\le \sigma^{-1/2}+\frac{1+\sqrt2}{\sigma}.
$$

Now $J\to\infty$ implies $\sigma\to\infty$. This proves the ordinary-limit assertion of Theorem 1. $\square$

In particular the prime-block exclusion and the ordinary limit both follow from the cofactor estimate without using either the ordinary affine correlation conclusion of Hughes or the logarithmic theorem used in Paper 9. The finite calculations through (11) do not prove (W) on their own.

## 5. A rate for each fixed block

The variance term in (11) contributes an additive error of order at most $1/\sqrt{\log\log x}$. When the stronger estimate (7) is available we can improve the rate by sharing each integer's weight among all its admissible divisors. The idea of extracting one prime from each of several occupied bands comes from [Hughes, §2, Lemma 14](https://arxiv.org/pdf/2612.15815v1#page=7). Here we use all $K$-subsets symmetrically.

### 5.1 A bounded normalization

Let $\omega_i(m)$ count the **distinct** prime divisors of $m$ in $\mathcal P_i$. Write $\omega(m)$ for this vector, $\mathbf1_T$ for the indicator vector of $T$, and define

$$
e_K(z)=\sum_{U\in\mathcal T}\prod_{i\in U}z_i.
$$

Then $W(m)=e_K(\omega(m))$. For a cofactor $r$ define

$$
\gamma_T(r)=\frac{1}{e_K(\omega(r)+\mathbf1_T)},\qquad
Z(m)=\sum_{T\in\mathcal T}\sum_{\substack{d\in A_T\\d\mid m}}\gamma_T(m/d).
\tag{13}
$$

The denominator is at least one by the term $U=T$. For $m=dr$ with $d\in A_T$, coordinatewise $\omega(m)\le\omega(r)+\mathbf1_T$, with equality if $(d,r)=1$. Monotonicity of $e_K$ on nonnegative vectors gives $\gamma_T(r)\le1/W(m)$ for every summand. Consequently

* $0\le Z(m)\le1$ for every $m$, including when $W(m)=0$.
* If $m$ meets at least $K$ bands and no band prime divides $m$ twice, then $Z(m)=1$.

Crucially $\gamma_T(r)$ is independent of the particular primes chosen for $d$. Dividing by $W(dr)$ inside the inner sum of (6) without this separation would not justify an application of the cofactor estimate. Substituting $Z$ for $W$ in (9) inserts only $\gamma_T(r)$ next to $\lambda(r)$. Since it is bounded by one,

$$
|S(x)|\le xF\mathcal A(x)+E_{\rm sq}(x)+E_{\rm few}(x),
\tag{14}
$$

where the two counts run over **all** integers $m\in(x+H,2x+H]$ with a squared band prime, or with fewer than $K$ occupied bands, respectively. Enlarging the set here only bounds errors by positive counts.

### 5.2 The exceptional counts

Put $z=\exp(L^{1/12})$ and $Y=\exp(L^{1/4})$. Then

$$
E_{\rm sq}(x)\le\sum_{z<\ell\le Y,\ \ell\ {\rm prime}}(x/\ell^2+1)
\le x/\lfloor z\rfloor+Y.
\tag{15}
$$

If fewer than $K$ bands are occupied, they lie inside some $(K-1)$-subset $U$ of the bands. Fix $U$ and let $\mathcal B$ be all band primes outside $U$. By (5),

$$
s=\sum_{\ell\in\mathcal B}1/\ell=(\log L)/12+O_K(1).
$$

Here is an elementary upper sieve with its rounding error. Let $r_0=2\lceil10\log L\rceil$. For an integer having $v$ distinct factors in $\mathcal B$,

$$
\mathbf1_{v=0}\le \sum_{j=0}^{r_0}(-1)^j\binom vj.
$$

For $v>0$ the sum is $\binom{v-1}{r_0}$ by Pascal's identity. Counting multiples in the translated interval and comparing the truncated main term with the full product gives

$$
\#\{m:\ell\nmid m\text{ for all }\ell\in\mathcal B,\ x+H<m\le2x+H\}
\le x\prod_{\ell\in\mathcal B}(1-1/\ell)
+x\sum_{j>r_0}\frac{s^j}{j!}
+(r_0+1)Y^{r_0}.
\tag{16}
$$

Indeed the elementary symmetric sum of degree $j$ in the reciprocals is at most $s^j/j!$, and each rounding error is at most one per subset. The product is at most $e^{-s}\ll_K L^{-1/12}$. Eventually $s\le\log L$. The tail is at most $2(e/20)^{r_0+1}\le L^{-10}$ using $j!\ge(j/e)^j$ and a geometric bound on successive terms. Finally $(r_0+1)Y^{r_0}=x^{o(1)}$ since $L^{1/4}\log L=o(L)$. Summing over $U$ yields

$$
E_{\rm few}(x)\ll_K x(\log L)^{K-1} L^{-1/12}.
\tag{17}
$$

### 5.3 Quantitative conclusion

**Proposition 4.** Assuming (7), for each fixed pair in §2 and each fixed outer block $j\ge2$ we have, for sufficiently large arguments,

$$
\begin{aligned}
R_{p,q,h}(X)&\ll_{p,q,h,K} X\,b_K(X),\\
s_j(N)&\ll_{j,h,K} b_K(N),\qquad
b_K(X)=\frac{(\log\log X)^{K-1}}{(\log X)^{1/12}}.
\end{aligned}
\tag{18}
$$

**Proof.** In (14) the first term is $O_{Q,H,K}(x(\log L)^K/L)$, smaller than (17) eventually. Equations (15)–(17) give $S(x)\ll_{Q,H,K}x b_K(x)$. Use (4), summing dyadic differences with $Y\ge\sqrt X$ first. On this range $\log(QY)\asymp_Q\log X$ for $Y\le X$ and the total of the lengths $Y$ is at most $X$. The total endpoint cost is $O_{p,q,h}(\log X)$ and the omitted prefix contributes at most $2\sqrt X$. Equation (3) then gives the score estimate since the block is fixed. $\square$

Here $K$ is the common choice supplied by the external estimate. Equation (18) gives no effective cutoff for (2) and makes no assertion with an implied constant independent of $j$. As a separate check, applying (14)–(17) at $Q=1$, $b=0$, $H=h$ with unrestricted cofactors gives $|T_h(N)|\ll_{h,K}N b_K(N)$ by the same dyadic summation. For $Q=1$ omit the residue conditions and use one trivial part per $T$. This last application uses the cofactor estimate at shift $h$ itself. The proof of (2) uses only the shifts listed in §2.

## 6. What recurrence of (23c) would force without the external input

The following converse obstruction uses neither Hughes's theorem nor a logarithmic correlation theorem. It describes the consequences of the **occurrence** of (23c) on an unbounded sequence. Its contrapositive gives a target for a proof internal to the project.

**Proposition 5.** Suppose there are fixed $h,\eta,R>0$ with $h$ integral and arbitrarily large $N$ with $\Gamma_h(N,\eta)\le R$. Then there are arbitrarily far out **fixed** outer blocks, each containing a fixed pair $p<q$ with the following property. For any chosen fixed $K\ge1$ there are constants $\alpha,\beta>0$ and arbitrarily large $x$ such that

$$
\#\left\{T\in\mathcal T:\sum_{\mathbf v}\mathcal E_{T,\mathbf v}(x)\ge\alpha x\right\}
\ \ge\ \beta F.
\tag{19}
$$

The constants may depend on the pair, $\eta$ and $K$.

**Proof.** Start at any $j_0\ge2$. Choose a finite $J$ with $\sum_{j=j_0}^J\sigma_j>R$. At all sufficiently large exceptional cutoffs at least one block in this range satisfies $s_j(N)>\eta$. By finite pigeonholing fix a single such $j$ along an unbounded subsequence. In particular $k_j\ge2$. Some pair in that block satisfies

$$
H_{p,q}(N)>\frac{\eta N k_j^2}{a_j\binom{k_j}{2}}
\ge\frac{2\eta N}{a_j}.
$$

Again fix the pair along an unbounded subsequence. The sum of absolute coefficients in (3) is five. One of the three cutoffs $X$ in (3) therefore has $|R_{p,q,h}(X)|>2\eta N/(5a_j)\ge\eta X/5$, since $X\le2N/a_j$. These cutoffs grow without bound.

There must be arbitrarily large $Y$ with $|R_{p,q,h}(2Y)-R_{p,q,h}(Y)|>\eta Y/10$. Otherwise dyadic summation as in §2.1 would give $\limsup_X |R_{p,q,h}(X)|/X\le\eta/10$. Equation (4) now gives $|S(x)|\ge\eta x/(20Q)$ at arbitrarily large $x=QY$ after absorbing the fixed endpoint error. By (11),

$$
\mathcal A(x)\ge c_*:=m_0^K\eta/(40Q)
$$

on those sufficiently large cutoffs. To prevent a small exceptional set of $T$ from carrying this mean, use the pointwise bound

$$
\sum_{\mathbf v}\mathcal E_{T,\mathbf v}(x)
\le \sum_{d\in A_T}\left(\frac{x}{Qd}+1\right)
\le x M_0^K/Q+\exp(KL^{1/4}).
\tag{20}
$$

Each $d$ appears in one part, and its allowed cofactors occupy one class modulo $Q$. The last bound is at most $C_*x$ eventually, where $C_*=M_0^K/Q+1$. If a fraction $f$ of the choices reach $c_*x/2$, then $c_*\le c_*/2+fC_*$. This proves (19) with $\alpha=c_*/2$ and $\beta=c_*/(2C_*)$. $\square$

Consequently it suffices for the fraction in (19) to tend to zero for every fixed $\alpha>0$, for one fixed $K$ per pair. By (20) this is equivalent to (W). One may also discard a collection of outer blocks of finite total reciprocal mass, since every remaining tail still has divergent mass. The proposition does not allow a different outer pair to be chosen at each cutoff without first passing to a fixed finite range.

**Follow-up.** [Paper 11, §9](Paper11_Prime_Extraction_and_the_Cofactor_Estimate.md#9-return-to-discrete-iota) gives a proposed derivation of (W) for fixed $K=1024$ without invoking the cofactor theorem. It adapts the determinant method and counts roots with a prime second coordinate. That draft is separate from the external-input proof here.

### 6.1 A control for the arithmetic step

Complete multiplicativity and bounded signs alone cannot imply the required cofactor estimate. As a diagnostic replace the Liouville factor inside (6) by the constant function $+1$ and keep the same divisors and progression. All signs inside the absolute values are then positive. The normalized quantity is exactly

$$
\frac1{xF}\sum_{n\in I}W(n+H)=\frac{V}{QF}+O\left(\frac{D}{xF}\right).
$$

Its limit inferior is at least $m_0^K/Q>0$. This control concerns (6) alone. In (9) the constant function would of course also change the factor $(-1)^K$. The variance calculation is insensitive to the replacement. It cannot serve as the missing cancellation argument.

## 7. Elementary prime estimates used in the transfer

We prove (5) to isolate the outside dependence. For integers $m\ge1$, each prime in $(m,2m]$ divides $\binom{2m}{m}\le4^m$. Summing the resulting bounds for $m=1,2,4,\ldots$ up to the next power of two gives $\theta(y)=\sum_{\ell\le y,\ \ell\ {\rm prime}}\log\ell=O(y)$. Thus

$$
\sum_{\ell^k\le y,\ k\ge1}\log\ell
=\sum_{1\le k\le\log_2 y}\theta(y^{1/k})
=O(y+\sqrt y\log y)=O(y),
$$

where $\ell$ ranges over primes. Counting the prime factors of $\lfloor y\rfloor!$ with multiplicity gives

$$
\log(\lfloor y\rfloor!)=
 y\sum_{\ell^k\le y,\ k\ge1}\frac{\log\ell}{\ell^k}+O(y).
$$

Integral comparison gives $\log(\lfloor y\rfloor!)=y\log y+O(y)$. The terms with $k\ge2$ in the reciprocal sum are bounded by $\sum_{n\ge2}\log(n)/(n(n-1))<\infty$. Hence $A(y)=\sum_{\ell\le y}(\log\ell)/\ell=\log y+O(1)$. Partial summation on $2\le z<y$ gives

$$
\sum_{z<\ell\le y}\frac1\ell
=\frac{A(y)}{\log y}-\frac{A(z)}{\log z}
 +\int_z^y\frac{A(t)}{t\log^2 t}\,dt
=\log\frac{\log y}{\log z}+O(1/\log z).
$$

This proves divergence and $V_i=\log8+O(1/w_i)$. Since $w_i=64^{i-1}L^{1/12}$, the maximum condition defining $B$ gives $B=(\log L)/(6\log64)+O(1)$. The errors sum to $O(L^{-1/12})$ and $\log8/\log64=1/2$. This proves (5).

## 8. Verification and dependency record

Run from the project root.

~~~sh
python3 -B Chowla-Iota/verify_arithmetic_step.py
python3 -B Chowla-Iota/verify_paper9.py
python3 -B Chowla-Iota/verify_paper10.py
lean +leanprover/lean4:v4.35.0 Chowla-Iota/Paper10Cutoff.lean
~~~

The [Python checks](verify_paper10.py) compare direct enumeration with the cofactor expansion, including nonunit cofactors, repeated prime factors and incomplete endpoint intervals. They also check the overlap product, the upper sieve, and the signed block energy by an independent row-square sum. Small disjoint sets of primes test these finite identities. They do not model the asymptotic band sizes in (5) or test (W).

The [Lean file](Paper10Cutoff.lean) proves the finite-prefix **quantifier step** in Lemma 2 and its consequence for bad intervals. It assumes nonnegative rational weights, divergent prefix masses, and eventual smallness at each fixed index for the chosen threshold. Index $i$ represents block $j=i+2$. The finite sum up to index $N-1$ includes every eligible block in this range, and the omitted $j=1$ adds nonnegative mass. Actual scores and weights are rational. For real $\eta,R>0$ take rational $0<\eta'<\eta$ and $R'>R$ and use monotonicity. This file does not formalize the analytic inputs.

The [source preprint](https://arxiv.org/abs/2612.15815v1) is dated 9 December 2026. Its [companion repository](https://github.com/scottdhughes/chowla-shifted-primes-lean) lists a separate formal version of Theorem 12 with four literature hypotheses. We checked the printed statement and its applicability in §3.2. We did not replay that external development.

| Claim | Dependency |
|---|---|
| Equations (8)–(11) and Proposition 5 | Finite counts, complete multiplicativity and the elementary estimates in §7 |
| Exclusion (2) and the limit of $C_h$ | The preceding transfer plus (W) at fixed pairs |
| Equation (7), hence (W) | First estimate of Hughes's Theorem 12 with the substitutions in §3.2 |
| Fixed-block rate (18) | Equation (7) and the normalization and sieve in §5 |

**Conclusion.** With the cited cofactor theorem, (23c) cannot recur at arbitrarily large cutoffs and the ordinary discrete-Iota value is zero for each fixed positive shift. The independent research question is narrower. Can one rule out (19) for the restricted residue vectors and shifts in this paper without importing the cofactor theorem? The counting and verification steps above do not settle that question.
