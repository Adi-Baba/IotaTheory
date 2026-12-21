# Discrete Iota and the Two-Point Liouville Correlation

## Paper 1 — Definitions, Exact Identities, and Theoretical Reductions

**Subject:** Discrete Iota averages and the two-point Liouville correlation

**Status:** Working paper — theoretical foundations and independent arithmetic estimates; no proof of Chowla's conjecture is claimed

---

## Abstract

This paper defines a discrete version of the Iota average and applies it to the two-point correlation of the Liouville function. For a fixed positive integer shift $h$, set

$$
c_h(n)=\lambda(n)\lambda(n+h),
\qquad
C_h(N)=\frac1N\sum_{n=1}^{N}c_h(n),
$$

where $\lambda(n)=(-1)^{\Omega(n)}$ and $\Omega(n)$ counts prime factors with multiplicity.

The discrete Iota value is

$$
\iota_d(c_h)=\lim_{N\to\infty}C_h(N),
$$

when the limit exists. The two-point Chowla assertion for shift $h$ is that this limit exists and equals zero.

We establish exact elementary properties of these averages, including a one-step recurrence and a shrinking-increment bound. The latter implies that the cluster set of $C_h(N)$ is an interval. We give equivalent formulations in terms of parity balance and Liouville values on a quadratic polynomial. We apply Tao's logarithmically averaged two-point theorem to establish the logarithmic discrete-Iota value for each fixed positive shift, and deduce that zero belongs to the ordinary cluster set. We prove that ordinary Chowla cancellation is equivalent to cancellation on just two fixed-ratio logarithmic shells whose logarithmic widths have irrational ratio; widths $\log 2$ and $\log 3$ suffice. An explicit sign-sequence counterexample shows why one width, or two commensurate widths, need not suffice, even alongside expanding-window cancellation. We also examine the standard one-point consequence of the Riemann Hypothesis and show why direct partial summation does not yield the required two-point estimate. The ordinary Chowla limit remains unproved here.

The independent arithmetic development in Sections 20–21 proves an elementary lower bound $\liminf C_1(N)\geq-1/3$, gives a sharp counterexample for the restricted hypotheses used there, and derives a prime-divisor averaging identity with an explicit vanishing replacement error. The remaining bilinear cancellation estimate is stated separately and is not assumed in any unconditional conclusion.

Section 22 audits the missing input: for every fixed prime cutoff it constructs a completely multiplicative comparison function matching Liouville at all primes below that cutoff, with polylogarithmic one-point sums but nonzero ordinary two-point correlation. An explicit affine correlation for the base comparison function also shows why the off-diagonal terms in Section 21 cannot be discarded using one-point estimates alone.

Sections 28–29 extend the independent development. A Cauchy–Schwarz argument applied separately within dyadic prime blocks gives a finite correlation bound requiring only within-block affine correlations, with no polynomial loss from counting all prime pairs. The required within-block cancellation remains unproved. Separately, a disjoint-triple packing proves $\liminf C_h(N)\geq-1/3$ for every fixed odd positive shift, with an explicit finite-cutoff error. These are improvements to this paper's reductions and one-sided estimates; no claim of literature novelty or proof of ordinary Chowla is made.

**Keywords:** discrete Iota, Liouville function, Chowla correlation, Cesàro average, cluster set, parity balance, quadratic polynomial.

---

## 1. Purpose and scope

The purpose of this paper is to formalize the discrete-Iota formulation of the two-point Chowla assertion and develop independently checkable steps toward its proof.

**Literature-status note (9 December 2026).** The repository hosting the September 2026 manuscript [“Ordinary two-point correlations of multiplicative functions”](https://github.com/openai/math/blob/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf) reports an ordinary Liouville correlation bound with a power-of-logarithm saving in its [formalization scope document](https://raw.githubusercontent.com/openai/math/main/lean/docs/007.md). We have checked that reported scope, but have not audited the manuscript's proof or verified its formalization. We do not use that claimed result as a premise here. Accordingly, “unproved here” describes this paper's dependency chain, not a claim that no proof has been announced elsewhere.

The order of work is:

1. define the arithmetic sequence and its finite averages;
2. prove identities that follow directly from the definitions;
3. state the target precisely;
4. derive exact theoretical reformulations;
5. isolate the estimate that a proof must establish.

---

## 2. Arithmetic definitions

### 2.1 Prime-factor counting

For an integer $n\geq2$, write its prime factorization as

$$
n=p_1^{\alpha_1}\cdots p_r^{\alpha_r}.
$$

Define the number of prime factors counted with multiplicity by

$$
\Omega(n)=\alpha_1+\cdots+\alpha_r,
\qquad
\Omega(1)=0.
$$

### 2.2 Liouville function

The Liouville function is

$$
\lambda(n)=(-1)^{\Omega(n)},\qquad n\geq1.
$$

Therefore

$$
\lambda(n)\in\{-1,+1\},
\qquad
\lambda(mn)=\lambda(m)\lambda(n)
$$

for all positive integers $m,n$.

### 2.3 Fixed-shift correlation sequence

Fix an integer $h\geq1$. Define

$$
c_h(n)=\lambda(n)\lambda(n+h),\qquad n\geq1.
$$

Since each Liouville value is either $1$ or $-1$,

$$
c_h(n)\in\{-1,+1\}.
$$

The finite correlation sum and its normalized average are

$$
T_h(N)=\sum_{n=1}^{N}c_h(n),
\qquad
C_h(N)=\frac{T_h(N)}{N}.
$$

In particular,

$$
-1\leq C_h(N)\leq1.
$$

### 2.4 Discrete Iota value

When the following limit exists as a finite real number, define

$$
\boxed{
\iota_d(c_h)=\lim_{N\to\infty}C_h(N)
=
\lim_{N\to\infty}\frac1N\sum_{n=1}^{N}\lambda(n)\lambda(n+h).
}
$$

The subscript $d$ marks the discrete averaging domain.

The definition itself does not assert that the limit exists.

---

## 3. Exact identities for finite averages

### 3.1 One-step recurrence

From

$$
T_h(N+1)=T_h(N)+c_h(N+1),
$$

we obtain

$$
C_h(N+1)
=
\frac{N C_h(N)+c_h(N+1)}{N+1}.
$$

Equivalently,

$$
\boxed{
C_h(N+1)-C_h(N)
=
\frac{c_h(N+1)-C_h(N)}{N+1}.
}
$$

This identity is exact.

### 3.2 Increment bound

Using $|c_h(N+1)|=1$ and $|C_h(N)|\leq1$,

$$
|C_h(N+1)-C_h(N)|
\leq\frac{2}{N+1}.
$$

Consequently,

$$
\lim_{N\to\infty}\bigl(C_h(N+1)-C_h(N)\bigr)=0.
$$

This says that successive averages move by a decreasing amount. It does not say that the averages converge.

### 3.3 The zero-shift control

For $h=0$,

$$
c_0(n)=\lambda(n)^2=1.
$$

Hence

$$
C_0(N)=1
$$

for every $N$, so

$$
\iota_d(c_0)=1.
$$

This is why the two-point Chowla assertion concerns distinct shifts.

### 3.4 Changing a finite initial segment

Let $b\geq1$ be fixed, and define

$$
C_{h,b}(N)=\frac1N\sum_{n=b}^{N}c_h(n)
$$

for $N\geq b$. Since the omitted initial sum is finite,

$$
C_{h,b}(N)-C_h(N)
=
-\frac1N\sum_{n=1}^{b-1}c_h(n).
$$

Thus

$$
\lim_{N\to\infty}\bigl(C_{h,b}(N)-C_h(N)\bigr)=0.
$$

Changing or removing finitely many initial terms does not change a finite discrete-Iota value.

---

## 4. Cluster sets of discrete-Iota averages

### 4.1 Definition

The cluster set of $C_h(N)$ is

$$
\mathcal K_h=
\left\{
y\in\mathbb R:
\text{there exists }N_j\to\infty
\text{ such that }C_h(N_j)\to y
\right\}.
$$

Because $C_h(N)\in[-1,1]$, the set $\mathcal K_h$ is nonempty and compact.

### 4.2 Shrinking increments imply an interval cluster set

**Theorem 1.** If a bounded real sequence $(x_N)$ satisfies

$$
|x_{N+1}-x_N|\to0,
$$

then its cluster set is the closed interval

$$
[\liminf_{N\to\infty}x_N,\ \limsup_{N\to\infty}x_N].
$$

**Proof.** Write

$$
m=\liminf_{N\to\infty}x_N,
\qquad
M=\limsup_{N\to\infty}x_N.
$$

Every cluster value lies in $[m,M]$. The endpoints $m$ and $M$ are cluster values by the definitions of limit inferior and limit superior.

Now fix $y\in(m,M)$. There are arbitrarily large indices with $x_N<y$, and arbitrarily large indices with $x_N>y$. Choose, successively, arbitrarily late crossings between a value below $y$ and a value above $y$. At each crossing, some adjacent pair straddles $y$. The distance from one member of that pair to $y$ is at most the size of the adjacent increment. Since increments tend to zero, a subsequence of terms converges to $y$. Thus every $y\in[m,M]$ is a cluster value. Therefore the cluster set is exactly $[m,M]$. $\square$

### 4.3 Application to the Liouville correlations

The increment bound in Section 3.2 verifies the theorem's hypothesis for $C_h(N)$. Therefore

$$
\boxed{
\mathcal K_h=
\left[
\liminf_{N\to\infty}C_h(N),
\limsup_{N\to\infty}C_h(N)
\right].
}
$$

The interval-valued discrete Iota result can consequently be defined by

$$
\boldsymbol\iota_d(c_h)
=
\left[
\liminf_{N\to\infty}C_h(N),
\limsup_{N\to\infty}C_h(N)
\right].
$$

The single-valued discrete Iota exists precisely when this interval is a singleton.

---

## 5. The two-point Chowla target

For each fixed positive integer $h$, the two-point assertion is

$$
\boxed{
\lim_{N\to\infty}\frac1N
\sum_{n=1}^{N}\lambda(n)\lambda(n+h)=0.
}
$$

In discrete-Iota notation, this is

$$
\boxed{\iota_d(c_h)=0.}
$$

The full target is to establish this for every fixed $h\geq1$.

It contains two logically separate claims for each $h$:

1. $C_h(N)$ converges as $N\to\infty$;
2. its limit equals zero.

Showing only that the averages are frequently small, or that a subsequence tends to zero, would not establish the target.

---

## 6. What the definitions alone prove

From the definitions and exact identities above, we have proved:

- $C_h(N)\in[-1,1]$ for all $N$;
- the recurrence for $C_h(N+1)$;
- the increment bound $|C_h(N+1)-C_h(N)|\leq2/(N+1)$;
- the cluster set of $C_h(N)$ is the interval between its liminf and limsup;
- changing finitely many terms does not change a finite limit;
- the zero-shift average is identically $1$.

None of these results proves that the interval-valued cluster set is $\{0\}$.

In particular, boundedness and shrinking increments do not imply convergence. A bounded sequence can continue to move between distinct limiting values while its step sizes tend to zero.

---

## 7. Exact theoretical reformulations

### 7.1 Parity-balance formulation

For fixed $h\geq1$ and $N\geq1$, define

$$
P_h(N)=\#\{1\leq n\leq N:\Omega(n)+\Omega(n+h)\text{ is even}\},
$$

and

$$
Q_h(N)=\#\{1\leq n\leq N:\Omega(n)+\Omega(n+h)\text{ is odd}\}.
$$

Since

$$
\lambda(n)\lambda(n+h)
=
(-1)^{\Omega(n)+\Omega(n+h)},
$$

we have the exact identities

$$
P_h(N)+Q_h(N)=N,
\qquad
T_h(N)=P_h(N)-Q_h(N).
$$

Therefore

$$
C_h(N)=\frac{P_h(N)-Q_h(N)}{N}
=2\frac{P_h(N)}N-1
=1-2\frac{Q_h(N)}N.
$$

**Proposition 1.** For a fixed $h\geq1$, the two-point Chowla assertion is equivalent to

$$
\lim_{N\to\infty}\frac{P_h(N)}N
=
\lim_{N\to\infty}\frac{Q_h(N)}N
=\frac12.
$$

**Proof.** The exact identities above show that $C_h(N)\to0$ if and only if $P_h(N)/N\to1/2$. Since the two proportions sum to one, this is equivalent to both proportions tending to $1/2$. $\square$

This is a balance statement about the parity of the combined prime-factor count. It is an equivalent formulation, not an independent proof of cancellation.

### 7.2 Quadratic-polynomial formulation

Complete multiplicativity of $\lambda$ gives

$$
\lambda(n)\lambda(n+h)=\lambda(n(n+h)).
$$

Consequently,

$$
\boxed{
T_h(N)=\sum_{n=1}^{N}\lambda(n(n+h)).
}
$$

Thus, for each fixed $h\geq1$, the target is equivalently

$$
\sum_{n=1}^{N}\lambda(n(n+h))=o(N).
$$

This reformulation places the problem as cancellation of the Liouville function along the values of the quadratic polynomial $n(n+h)$. The polynomial has the factorization $n(n+h)$, but its values are not sampled as a consecutive interval of integers; the required cancellation does not follow from the definition of $\lambda$ alone.

### 7.3 Signed-sum and density formulations

The target for fixed $h$ is equivalent to each of the following:

$$
T_h(N)=o(N),
$$

$$
P_h(N)-Q_h(N)=o(N),
$$

$$
\frac{P_h(N)}N\longrightarrow\frac12,
\qquad
\frac{Q_h(N)}N\longrightarrow\frac12.
$$

The first is the signed-sum formulation; the last is the parity-density formulation. All are equivalent by exact finite identities.

---

## 8. Why the elementary bounds do not settle the limit

The correlation averages satisfy

$$
-1\leq C_h(N)\leq1,
\qquad
|C_h(N+1)-C_h(N)|\leq\frac2{N+1}.
$$

These facts imply compactness of the cluster set and identify it as an interval. They do not imply that the interval is a singleton.

To see why the shrinking-increment condition alone is insufficient, consider the auxiliary sequence

$$
x_N=\sin(\ln N).
$$

It is bounded, and the mean value theorem gives

$$
|x_{N+1}-x_N|
\leq\frac1N.
$$

Nevertheless, its cluster set is $[-1,1]$, so it does not converge. This sequence is not asserted to model the Liouville correlations; it only demonstrates that the elementary bound on successive averages cannot by itself prove convergence.

---

## 9. Proof target as an estimate

To prove the assertion for a fixed $h$, it is sufficient to prove

$$
\sum_{n=1}^{N}\lambda(n)\lambda(n+h)=o(N).
$$

Equivalently, for every $\varepsilon>0$, there must exist $N_0$ such that for every $N\geq N_0$,

$$
\left|
\sum_{n=1}^{N}\lambda(n)\lambda(n+h)
\right|
<\varepsilon N.
$$

This is a uniform-in-all-large-$N$ requirement.

A genuine attack must produce an unconditional estimate that improves on the trivial bound

$$
\left|
\sum_{n=1}^{N}\lambda(n)\lambda(n+h)
\right|
\leq N
$$

by a factor that tends to zero as $N\to\infty$, for each fixed $h$.

---

## 10. One-point cancellation does not imply two-point cancellation

A possible starting point is the one-point average of the Liouville function,

$$
\frac1N\sum_{n=1}^{N}\lambda(n).
$$

Even if this average tends to zero, that fact alone does not imply that the two-point correlations tend to zero.

**Proposition 2.** There are bounded sign sequences with zero single-term average but nonzero fixed-shift correlations.

**Proof.** Let $b_n=(-1)^n$. The partial sums of $b_n$ are bounded, so

$$
\lim_{N\to\infty}\frac1N\sum_{n=1}^{N}b_n=0.
$$

For every fixed integer $h\geq1$,

$$
b_nb_{n+h}=(-1)^h
$$

for every $n$. Therefore

$$
\frac1N\sum_{n=1}^{N}b_nb_{n+h}=(-1)^h,
$$

which is nonzero. $\square$

This example is not a model or claim about the Liouville function. It proves the logical point that cancellation of $\lambda(n)$ by itself cannot establish cancellation of $\lambda(n)\lambda(n+h)$. A proof of the two-point assertion must use additional structure specific to the Liouville function.

---

## 11. Does the Riemann Hypothesis supply the missing cancellation?

### 11.1 The one-point consequence of RH

Let

$$
L(x)=\sum_{n\leq x}\lambda(n),
$$

where the sum is over positive integers $n\leq\lfloor x\rfloor$.

The Dirichlet series of $\lambda$ is

$$
\sum_{n=1}^{\infty}\frac{\lambda(n)}{n^s}
=
\frac{\zeta(2s)}{\zeta(s)},
\qquad \operatorname{Re}(s)>1.
$$

A standard conditional consequence of the Riemann Hypothesis for $\zeta(s)$ is the one-point estimate

$$
L(x)=O_\varepsilon(x^{1/2+\varepsilon})
\qquad\text{for every }\varepsilon>0.
$$

This controls the signed sum of the individual Liouville values. The Chowla target, by contrast, concerns

$$
T_h(N)=\sum_{n\leq N}\lambda(n)\lambda(n+h),
$$

a correlation of values at two shifted arguments.

### 11.2 What direct summation by parts gives

Set $A(n)=\sum_{k\leq n}\lambda(k)$ and $b_n=\lambda(n+h)$. Abel summation gives the exact identity

$$
T_h(N)
=
A(N)b_N+
\sum_{n=1}^{N-1}A(n)(b_n-b_{n+1}).
$$

Since $b_n\in\{-1,1\}$, we have $|b_n-b_{n+1}|\leq2$. Substituting the RH one-point estimate therefore yields, for every $\varepsilon>0$,

$$
|T_h(N)|
\leq
O_\varepsilon(N^{1/2+\varepsilon})
+
2\sum_{n<N}O_\varepsilon(n^{1/2+\varepsilon})
=
O_\varepsilon(N^{3/2+\varepsilon}).
$$

This is weaker than the elementary bound $|T_h(N)|\leq N$. Thus this direct use of the RH one-point estimate supplies no useful saving for the two-point sum.

The obstruction is the variation of the shifted weight $b_n=\lambda(n+h)$. The one-point bound controls partial sums of $\lambda(n)$, but Abel summation also requires control of the weighted variation terms. The estimate $|b_n-b_{n+1}|\leq2$ does not provide that control.

### 11.3 Why one-point cancellation cannot be substituted for correlation cancellation

The auxiliary sequence $b_n=(-1)^n$ from Proposition 2 has bounded partial sums, which is stronger than an $O(N^{1/2+\varepsilon})$ bound. Nevertheless, for every fixed $h$,

$$
\frac1N\sum_{n=1}^{N}b_nb_{n+h}=(-1)^h.
$$

This does not say anything directly about the Liouville sequence. It shows that a strong estimate for the partial sums of a sign sequence, by itself, does not force its shifted self-correlations to vanish.

### 11.4 Polynomial formulation and its limitation

Complete multiplicativity also gives

$$
T_h(N)=\sum_{n\leq N}\lambda(n(n+h)).
$$

The RH estimate for $L(x)$ concerns sums over all integers in an initial interval, $\sum_{m\leq x}\lambda(m)$. The terms $m=n(n+h)$ form a sparse, structured set of quadratic values. A bound for the full initial-interval sum does not, without an additional argument, bound the sum over this polynomial sequence.

### 11.5 Precise conclusion

The RH one-point estimate does **not by itself provide a proof** of the fixed-shift Chowla assertion through the direct partial-summation or interval-sum arguments above.

This is not a proof that RH cannot imply Chowla. No logical non-implication is claimed here. The exact conclusion is narrower: the standard RH bound for $\sum_{n\leq x}\lambda(n)$ leaves the needed shifted-product estimate unproved. A successful RH-based proof would require an additional theorem controlling correlations or Liouville sums along the polynomial values $n(n+h)$.

---

## 12. Ordinary and logarithmic discrete-Iota averages

The ordinary target is a Cesàro average. A natural alternative is to weight terms by $1/n$. We now prove exactly how these two averaging procedures relate, and show that the implication cannot be reversed for arbitrary bounded sign sequences.

### 12.1 Definition of logarithmic average

For a sequence $a=(a_n)_{n\geq1}$, define the harmonic number

$$
H_N=\sum_{n=1}^{N}\frac1n
$$

and, when the limit exists, its logarithmic average

$$
\mathcal L(a)=
\lim_{N\to\infty}
\frac1{H_N}\sum_{n=1}^{N}\frac{a_n}{n}.
$$

Since $H_N\sim\log N$, this is averaging on a logarithmic scale.

For the fixed-shift Liouville correlation, this becomes

$$
\mathcal L_h=
\lim_{N\to\infty}
\frac1{H_N}\sum_{n=1}^{N}
\frac{\lambda(n)\lambda(n+h)}n,
$$

if the limit exists.

### 12.2 Ordinary convergence implies logarithmic convergence

**Theorem 2.** Suppose $a_n$ is bounded and

$$
\frac1N\sum_{n=1}^{N}a_n\longrightarrow L.
$$

Then

$$
\frac1{H_N}\sum_{n=1}^{N}\frac{a_n}{n}\longrightarrow L.
$$

**Proof.** Let $S(N)=\sum_{n=1}^{N}a_n$. Discrete summation by parts gives

$$
\sum_{n=1}^{N}\frac{a_n}{n}
=
\frac{S(N)}N+
\sum_{n=1}^{N-1}\frac{S(n)}{n(n+1)}.
$$

Write $S(n)=Ln+r(n)$, where $r(n)=o(n)$. Then

$$
\sum_{n=1}^{N}\frac{a_n}{n}
=
L+
\sum_{n=1}^{N-1}\frac{L}{n+1}
+
\frac{r(N)}N+
\sum_{n=1}^{N-1}\frac{r(n)}{n(n+1)}.
$$

The terms involving $L$ equal $L H_N$. Also, $r(N)/N\to0$. To handle the remaining sum, fix $\varepsilon>0$ and choose $n_0$ so that $|r(n)|\leq\varepsilon n$ for $n\geq n_0$. The finite sum through $n_0$ is $O(1)$, while the tail satisfies

$$
\left|
\sum_{n=n_0}^{N-1}\frac{r(n)}{n(n+1)}
\right|
\leq
\varepsilon\sum_{n=n_0}^{N-1}\frac1{n+1}
=O(\varepsilon H_N).
$$

After division by $H_N$, the finite contribution vanishes and the tail is at most a constant times $\varepsilon$. Since $\varepsilon$ is arbitrary, the normalized remainder tends to zero. Therefore the logarithmic average tends to $L$. $\square$

In particular, if the two-point Chowla limit exists and equals zero, then its logarithmic average also tends to zero.

### 12.3 The converse fails even for sign sequences

We give an exact counterexample to the converse implication.

For each integer $k\geq0$, define

$$
a_n=(-1)^k
\qquad\text{when}\qquad
2^k\leq n<2^{k+1}.
$$

Thus $a_n$ is constant on successive dyadic blocks, with alternating signs.

At the endpoints $N=2^K-1$, its ordinary partial sum is

$$
\sum_{n=1}^{2^K-1}a_n
=
\sum_{k=0}^{K-1}(-1)^k2^k
=
\frac{1-(-2)^K}{3}.
$$

Therefore

$$
\frac1{2^K-1}\sum_{n=1}^{2^K-1}a_n
\longrightarrow
\begin{cases}
-\frac13,&K\to\infty\text{ through even integers},\\[4pt]
\frac13,&K\to\infty\text{ through odd integers}.
\end{cases}
$$

The ordinary Cesàro average does not converge.

Now consider the logarithmically weighted numerator. The harmonic weight of the $k$th complete dyadic block is

$$
B_k=\sum_{n=2^k}^{2^{k+1}-1}\frac1n
=\log 2+O(2^{-k}).
$$

Hence the contribution of the first $K$ complete blocks is

$$
\sum_{k=0}^{K-1}(-1)^kB_k.
$$

The alternating sum of the constant terms $\log2$ is bounded, and the error terms have absolutely convergent total because $\sum_{k\geq0}2^{-k}<\infty$. A partial final block also has uniformly bounded harmonic weight. Thus

$$
\sum_{n=1}^{N}\frac{a_n}{n}=O(1).
$$

Since $H_N\to\infty$,

$$
\frac1{H_N}\sum_{n=1}^{N}\frac{a_n}{n}\longrightarrow0.
$$

We have therefore proved that a bounded sign sequence can have logarithmic average zero while its ordinary Cesàro average does not converge.

### 12.4 Consequence for the Chowla proof strategy

The preceding counterexample is not the Liouville correlation sequence. It proves that no general theorem about bounded sequences can upgrade zero logarithmic average to ordinary-Iota convergence without additional hypotheses.

Consequently, even if one establishes

$$
\mathcal L_h=0,
$$

this alone does not prove

$$
\iota_d(c_h)=0.
$$

An ordinary Chowla proof must supply extra information that prevents the scale-by-scale oscillation in the counterexample, or directly establish the uniform estimate

$$
\sum_{n=1}^{N}\lambda(n)\lambda(n+h)=o(N).
$$

The implication from ordinary to logarithmic averaging is rigorous; the reverse implication is false in general.

### 12.5 A logarithmic limit belongs to the ordinary cluster set

There is nevertheless a useful conclusion that requires no additional arithmetic hypothesis.

**Theorem 3.** Let $(a_n)$ be a bounded real sequence, let

$$
A(N)=\frac1N\sum_{n=1}^{N}a_n,
$$

and suppose its logarithmic average exists and equals $\ell$. Then

$$
\liminf_{N\to\infty}A(N)\leq\ell
\leq\limsup_{N\to\infty}A(N).
$$

Moreover, $\ell$ is a cluster value of $A(N)$.

**Proof.** The summation-by-parts identity in Section 12.2 gives

$$
\frac1{H_N}\sum_{n=1}^{N}\frac{a_n}{n}
=\frac1{H_N}\left(A(N)+\sum_{n=1}^{N-1}\frac{A(n)}{n+1}\right).
$$

All weights on the right are nonnegative, and their sum before division is

$$
1+\sum_{n=1}^{N-1}\frac1{n+1}=H_N.
$$

Put $m=\liminf A(N)$ and $M=\limsup A(N)$. For any $\varepsilon>0$, all sufficiently late $A(n)$ lie in $[m-\varepsilon,M+\varepsilon]$. The total normalized weight of any fixed initial segment tends to zero because $H_N\to\infty$. Taking the limit in the weighted average therefore gives

$$
m-\varepsilon\leq\ell\leq M+\varepsilon.
$$

Letting $\varepsilon\downarrow0$ proves the inequalities. If $|a_n|\leq B$, then $|A(N)|\leq B$ and

$$
|A(N+1)-A(N)|
=\frac{|a_{N+1}-A(N)|}{N+1}
\leq\frac{2B}{N+1}.
$$

Theorem 1 consequently identifies the cluster set with $[m,M]$, which contains $\ell$. $\square$

For the dyadic example in Section 12.3, the two displayed endpoint subsequences tend to $-1/3$ and $1/3$. Theorem 1 fills the interval between them, so zero is a cluster value although the ordinary average does not converge. This illustrates exactly the distinction in Theorem 3.

---

## 13. GCD decomposition and primitive correlations

The shift $h$ imposes a natural arithmetic partition according to $\gcd(n,h)$. We derive this partition exactly and determine whether it removes any of the cancellation difficulty.

### 13.1 Restricted correlation sums

For a positive integer $k$ and real $X\geq1$, define

$$
S_k(X)=\sum_{1\leq n\leq X}\lambda(n)\lambda(n+k),
$$

where sums with real upper bound are over integers $n\leq\lfloor X\rfloor$. Define the primitive, or coprime-restricted, sum

$$
R_k(X)=
\sum_{\substack{1\leq n\leq X\\ \gcd(n,k)=1}}
\lambda(n)\lambda(n+k).
$$

For integer $N$, this agrees with $S_k(N)=T_k(N)$.

### 13.2 Removing common divisors from one correlation term

Let $d=\gcd(n,h)$, write $n=dm$ and $h=dk$. Then $\gcd(m,k)=1$ and

$$
\lambda(n)\lambda(n+h)
=
\lambda(dm)\lambda(d(m+k))
=
\lambda(d)^2\lambda(m)\lambda(m+k)
=
\lambda(m)\lambda(m+k).
$$

The equality $\lambda(d)^2=1$ is essential here. Thus every term indexed by $n$ with $\gcd(n,h)=d$ becomes a primitive correlation term for the reduced shift $k=h/d$.

Partitioning all $n\leq N$ by $d=\gcd(n,h)$ gives the exact identity

$$
\boxed{
S_h(N)=\sum_{d\mid h}R_{h/d}\left(\frac Nd\right).
}
$$

The upper bound $N/d$ is interpreted with integer summation, equivalently by taking its floor.

### 13.3 Möbius inversion for the coprime restriction

The indicator of coprimality satisfies

$$
\mathbf 1_{\gcd(n,k)=1}
=
\sum_{\substack{q\mid k\\q\mid n}}\mu(q),
$$

where $\mu$ is the Möbius function. Hence

$$
R_k(X)
=
\sum_{q\mid k}\mu(q)
\sum_{\substack{n\leq X\\q\mid n}}
\lambda(n)\lambda(n+k).
$$

Write $n=qm$. Since $q\mid k$, complete multiplicativity gives

$$
\lambda(qm)\lambda(qm+k)
=
\lambda(qm)\lambda\left(q\left(m+\frac{k}{q}\right)\right)
=
\lambda\left(m+\frac{k}{q}\right)\lambda(m).
$$

Therefore

$$
\boxed{
R_k(X)=\sum_{q\mid k}\mu(q)
S_{k/q}\left(\frac Xq\right).
}
$$

Both boxed identities are exact finite identities.

### 13.4 The family-level equivalence

**Theorem 4.** The following two assertions are equivalent:

1. For every fixed positive integer $h$, $S_h(N)=o(N)$.
2. For every fixed positive integer $h$, $R_h(N)=o(N)$.

**Proof.**

Assume first that $S_k(N)=o(N)$ for every fixed $k$. By Möbius inversion,

$$
R_h(N)=\sum_{q\mid h}\mu(q)S_{h/q}(N/q).
$$

There are finitely many divisors $q$ of fixed $h$. For each such $q$, the hypothesis gives

$$
S_{h/q}(N/q)=o(N/q)=o(N).
$$

Thus $R_h(N)=o(N)$.

Conversely, assume $R_k(N)=o(N)$ for every fixed $k$. The gcd partition gives

$$
S_h(N)=\sum_{d\mid h}R_{h/d}(N/d).
$$

Again, the sum is finite, and every term is $o(N)$. Hence $S_h(N)=o(N)$. $\square$

### 13.5 What this reduction does and does not accomplish

The theorem gives an equivalent formulation of the full family of two-point assertions: one may work with all terms, or only with terms for which $\gcd(n,h)=1$.

It does not prove cancellation. For $h=1$, every positive integer is already coprime to $h$, so

$$
R_1(N)=S_1(N).
$$

Thus even the primitive formulation contains the base case unchanged. For general $h$, the reduction separates contributions from common divisors of $h$, but leaves the primitive correlation sum to be estimated.

This is a rigorous structural reduction, not a resolution of the conjecture. Any next proof step must establish cancellation for $R_h(N)$, or supply another estimate that implies it.

---

## 14. What one-point cancellation gives when averaging over shifts

Although a one-point estimate does not directly control one fixed correlation, it does control a signed average of correlations over a sufficiently long range of shifts.

### 14.1 Uniform one-point partial-sum bound

Define

$$
L(x)=\sum_{n\leq x}\lambda(n),
\qquad
M(X)=\max_{0\leq x\leq X}|L(x)|.
$$

For any integers $N,H\geq1$ and any $1\leq n\leq N$,

$$
\sum_{h=1}^{H}\lambda(n+h)=L(n+H)-L(n).
$$

Therefore

$$
\left|\sum_{h=1}^{H}\lambda(n+h)\right|
\leq 2M(N+H).
$$

### 14.2 Exact double-sum identity

Summing the correlation sums over shifts and interchanging finite sums gives

$$
\sum_{h=1}^{H}T_h(N)
=
\sum_{h=1}^{H}\sum_{n=1}^{N}
\lambda(n)\lambda(n+h)
=
\sum_{n=1}^{N}\lambda(n)
\sum_{h=1}^{H}\lambda(n+h).
$$

Since $|\lambda(n)|=1$, the triangle inequality and the preceding bound imply

$$
\boxed{
\left|\sum_{h=1}^{H}T_h(N)\right|
\leq 2N M(N+H).
}
$$

Dividing by $NH$ yields the normalized form

$$
\boxed{
\left|
\frac1H\sum_{h=1}^{H}C_h(N)
\right|
\leq\frac{2M(N+H)}H.
}
$$

This estimate is unconditional as an identity-plus-bound; its usefulness depends on an available upper bound for $M$.

### 14.3 Consequences of one-point cancellation

If

$$
M(X)=o(X),
$$

then taking $H=N$ gives

$$
\frac1N\sum_{h=1}^{N}C_h(N)\longrightarrow0.
$$

More generally, any choice $H=H(N)$ satisfying

$$
\frac{M(N+H(N))}{H(N)}\longrightarrow0
$$

forces the signed average of $C_h(N)$ over $1\leq h\leq H(N)$ to tend to zero.

The RH one-point estimate gives

$$
M(X)=O_\varepsilon(X^{1/2+\varepsilon}).
$$

Thus, for example, if $H=\lfloor N^\alpha\rfloor$ with fixed $\alpha>1/2$, choose $0<\varepsilon<\min\{\alpha-1/2,1/2\}$. If $\alpha\leq1$, then $N+H=O(N)$ and $M(N+H)/H=O_\varepsilon(N^{1/2+\varepsilon-\alpha})$. If $\alpha>1$, then $N+H=O(H)$ and $M(N+H)/H=O_\varepsilon(H^{-1/2+\varepsilon})$. In both cases,

$$
\frac{M(N+H)}H\longrightarrow0,
$$

and the signed average over those growing shifts tends to zero.

### 14.4 Why this still does not prove fixed-shift Chowla

The estimate controls

$$
\sum_{h=1}^{H}C_h(N),
$$

not

$$
\sum_{h=1}^{H}|C_h(N)|.
$$

Different shifts may contribute with opposite signs and cancel in the outer sum. Therefore a small signed average over a growing set of shifts does not imply that any specified fixed-shift average $C_h(N)$ tends to zero.

This gives a rigorous but limited role for one-point cancellation: it controls certain signed averages over many shifts. It does not supply the individual fixed-shift estimate required by the two-point Chowla assertion.

---

## 15. Dyadic interval criterion for fixed-shift cancellation

The target $T_h(N)=o(N)$ can be reformulated as uniform cancellation on every initial subinterval of each sufficiently large dyadic block. Unlike an average over shifts, this criterion concerns one fixed shift at a time.

### 15.1 Maximal dyadic-block sum

Fix $h\geq1$. For a positive integer $X$, define

$$
\mathcal M_h(X)
=
\max_{0\leq Y\leq X}
\left|
\sum_{X<n\leq X+Y}\lambda(n)\lambda(n+h)
\right|,
$$

where $Y$ ranges over integers and an empty sum is zero.

The quantity $\mathcal M_h(X)$ is the largest absolute partial sum of the correlation sequence on the block $(X,2X]$.

### 15.2 Equivalence theorem

**Theorem 5.** For each fixed $h\geq1$, the following are equivalent:

1. $T_h(N)=o(N)$ as $N\to\infty$ through positive integers.
2. $\mathcal M_h(2^k)=o(2^k)$ as $k\to\infty$.

**Proof.**

Assume first that $T_h(N)=o(N)$. Define

$$
\varepsilon_h(X)=\sup_{m\geq X}\frac{|T_h(m)|}{m}.
$$

Then $\varepsilon_h(X)\to0$. For $X=2^k$ and $0\leq Y\leq X$,

$$
\sum_{X<n\leq X+Y}\lambda(n)\lambda(n+h)
=T_h(X+Y)-T_h(X).
$$

For $X$ sufficiently large,

$$
\begin{aligned}
\left|T_h(X+Y)-T_h(X)\right|
&\leq |T_h(X+Y)|+|T_h(X)|\\
&\leq \varepsilon_h(X)(X+Y)+\varepsilon_h(X)X\\
&\leq 3\varepsilon_h(X)X.
\end{aligned}
$$

Taking the maximum over $Y$ shows

$$
\mathcal M_h(X)\leq3\varepsilon_h(X)X=o(X).
$$

Conversely, assume $\mathcal M_h(2^k)=o(2^k)$. Fix $\varepsilon>0$. There is $k_0$ such that

$$
\mathcal M_h(2^k)\leq\varepsilon 2^k
\qquad (k\geq k_0).
$$

For $N\geq2^{k_0}$, choose $K$ so that $2^K\leq N<2^{K+1}$. Decompose the sum into dyadic blocks and one final partial block:

$$
T_h(N)
=
T_h(2^{k_0})
+
\sum_{k=k_0}^{K-1}
\sum_{2^k<n\leq2^{k+1}}\lambda(n)\lambda(n+h)
+
\sum_{2^K<n\leq N}\lambda(n)\lambda(n+h).
$$

Each complete block is bounded in absolute value by $\mathcal M_h(2^k)$, and the final partial block by $\mathcal M_h(2^K)$. Hence

$$
|T_h(N)|
\leq
|T_h(2^{k_0})|
+
\varepsilon\sum_{k=k_0}^{K}2^k
\leq
|T_h(2^{k_0})|+2\varepsilon 2^K.
$$

Divide by $N\geq2^K$ and let $N\to\infty$. The fixed initial term vanishes after normalization, giving

$$
\limsup_{N\to\infty}\frac{|T_h(N)|}{N}\leq2\varepsilon.
$$

Since $\varepsilon>0$ is arbitrary, $T_h(N)=o(N)$. $\square$

### 15.3 Interpretation

For each fixed shift, proving Chowla is equivalent to proving that no partial segment inside a large dyadic block carries a non-negligible signed excess.

It is not enough to prove cancellation only on the complete blocks $(2^k,2^{k+1}]$. A large partial sum could occur inside a block and later cancel before its endpoint. The maximal quantity $\mathcal M_h(2^k)$ rules out this possibility.

This theorem supplies an exact proof target on multiplicative scales. It does not yet estimate $\mathcal M_h(X)$ for the Liouville correlation sequence.

---

## 16. The logarithmic discrete-Iota value is known

The logarithmic-average section above defined

$$
\mathcal L_h=
\lim_{N\to\infty}
\frac1{H_N}
\sum_{n=1}^{N}\frac{\lambda(n)\lambda(n+h)}n,
\qquad
H_N=\sum_{n=1}^{N}\frac1n,
$$

when the limit exists. For this logarithmically weighted version of the problem, a deep existing theorem does supply the limit.

### 16.1 Tao's logarithmically averaged two-point theorem

**Theorem 6 (Tao; nonnegative-offset specialization).** Let $a_1,a_2$ be positive integers and $b_1,b_2$ be nonnegative integers satisfying

$$
a_1b_2-a_2b_1\neq0,
$$

and let $\omega(x)$ satisfy $1\leq\omega(x)\leq x$ and $\omega(x)\to\infty$. Then

$$
\sum_{x/\omega(x)<n\leq x}
\frac{\lambda(a_1n+b_1)\lambda(a_2n+b_2)}n
=o(\log\omega(x)).
$$

This is the nonnegative-offset case of Theorem 1.2 in Terence Tao, “The logarithmically averaged Chowla and Elliott conjectures for two-point correlations,” *Forum of Mathematics, Pi* 4 (2016), DOI [10.1017/fmp.2016.6](https://doi.org/10.1017/fmp.2016.6); preprint [arXiv:1509.05422](https://arxiv.org/abs/1509.05422). This specialization ensures that every argument of $\lambda$ is positive under our definitions; it covers every application below.

### 16.2 Application to a fixed shift

Fix $h\geq1$ and choose

$$
a_1=a_2=1,\qquad b_1=0,\qquad b_2=h.
$$

The determinant condition is satisfied because

$$
a_1b_2-a_2b_1=h\neq0.
$$

Choose $\omega(x)=x$. The theorem then gives

$$
\sum_{1<n\leq x}
\frac{\lambda(n)\lambda(n+h)}n
=o(\log x).
$$

The omitted $n=1$ term is a fixed constant. Set $x=N$ for integer $N$. Since

$$
H_N\sim\log N,
$$

we conclude

$$
\boxed{
\lim_{N\to\infty}
\frac1{H_N}\sum_{n=1}^{N}
\frac{\lambda(n)\lambda(n+h)}n=0.
}
$$

Thus the logarithmic discrete-Iota value for the two-point Liouville correlation exists and equals zero for every fixed positive shift $h$.

Combining this result with Theorem 3 gives the additional unconditional conclusion

$$
\boxed{
0\in\mathcal K_h,
\qquad
\liminf_{N\to\infty}|C_h(N)|=0.
}
$$

In particular, for each fixed $h$ there is a sequence $N_j\to\infty$ with $C_h(N_j)\to0$. Also, if the ordinary limit exists, Theorem 2 forces it to equal zero. Thus the remaining ordinary-limit issue in this dependency chain is convergence, not identification of a possible limit.

### 16.3 What this theorem does not prove

The result proves a logarithmically weighted limit, not the ordinary discrete-Iota limit

$$
\lim_{N\to\infty}\frac1N
\sum_{n=1}^{N}\lambda(n)\lambda(n+h).
$$

Section 12.3 gives a bounded sign sequence with zero logarithmic average and nonconvergent ordinary Cesàro averages. Therefore no general summability argument converts Tao's logarithmic conclusion into the ordinary Chowla conclusion.

To complete the ordinary proof, one would need an additional property specific to the Liouville correlation that rules out such changes of mean across multiplicative scales. The known theorem gives an important rigorous result for the logarithmic Iota variant, but it does not close that gap.

---

## 17. Fixed-ratio logarithmic shells and ordinary Chowla

The logarithmic theorem in Section 16 uses a scale factor $\omega(x)\to\infty$. The ordinary Chowla assertion has an exact equivalent formulation in which the scale factor is fixed. We prove that equivalence here.

Let $(a_n)_{n\geq1}$ be any sequence with $|a_n|\leq1$, and define

$$
S(N)=\sum_{n=1}^{N}a_n.
$$

For fixed $\rho>1$ and integer $X\geq1$, define its weighted shell sum

$$
W_\rho(X)=
\sum_{X/\rho<n\leq X}\frac{a_n}{n},
$$

where sums are over positive integers in the indicated interval.

### 17.1 Ordinary cancellation implies fixed-ratio shell cancellation

**Theorem 7.** If $S(N)=o(N)$, then for every fixed $\rho>1$,

$$
W_\rho(X)\longrightarrow0
\qquad(X\to\infty).
$$

**Proof.** Let $X$ be an integer, put $m=\lfloor X/\rho\rfloor$, and apply discrete summation by parts:

$$
W_\rho(X)
=
\frac{S(X)}X-\frac{S(m)}{m+1}
+
\sum_{n=m+1}^{X-1}\frac{S(n)}{n(n+1)},
$$

Write $S(n)=o(n)$. The first two terms tend to zero. For the sum, given $\varepsilon>0$, choose $n_0$ so that $|S(n)|\leq\varepsilon n$ for $n\geq n_0$. For sufficiently large $X$, all indices in the shell exceed $n_0$, and

$$
\left|
\sum_{n=m+1}^{X-1}\frac{S(n)}{n(n+1)}
\right|
\leq
\varepsilon\sum_{n=m+1}^{X-1}\frac1{n+1}
=
\varepsilon\log\rho+o(1).
$$

Since $\varepsilon$ is arbitrary, $W_\rho(X)\to0$. $\square$

### 17.2 Fixed-ratio shell cancellation implies ordinary cancellation

**Theorem 8.** Suppose that for every fixed $\rho\in(1,2]$,

$$
W_\rho(X)\longrightarrow0
\qquad(X\to\infty).
$$

Then $S(N)=o(N)$.

**Proof.** Define the weighted partial sum within a dyadic block by

$$
B_X(t)=\sum_{X<n\leq t}\frac{a_n}{n},
\qquad X\leq t\leq2X,
$$

for integers $X,t$. We first show

$$
\sup_{X\leq t\leq2X}|B_X(t)|=o(1).
$$

For $t>X$, put $\rho=t/X\in(1,2]$. Then

$$
B_X(t)=W_\rho(t),
$$

because $t/\rho=X$. To make the convergence uniform over the varying ratio $\rho$, define

$$
F_x(\rho)=\sum_{x/\rho<n\leq x}\frac{a_n}{n},
\qquad 1\leq\rho\leq2,
$$

for integer $x\geq1$.

For $\rho,\sigma\in[1,2]$, the difference $F_x(\rho)-F_x(\sigma)$ is a sum over the interval between $x/\rho$ and $x/\sigma$. Since $|a_n|\leq1$, harmonic-sum comparison gives

$$
|F_x(\rho)-F_x(\sigma)|
\leq
|\log\rho-\log\sigma|+O(1/x),
$$

uniformly for $\rho,\sigma\in[1,2]$. Thus the family is uniformly equicontinuous up to a vanishing $O(1/x)$ error. By hypothesis, $F_x(\rho)\to0$ for every fixed $\rho>1$, and $F_x(1)=0$. A finite-net argument on the compact interval $[1,2]$ now yields

$$
\sup_{1\leq\rho\leq2}|F_x(\rho)|\longrightarrow0.
$$

This proves the asserted uniform bound on $B_X(t)$.

Apply summation by parts to $a_n=n(a_n/n)$ on the block $(X,t]$:

$$
\sum_{X<n\leq t}a_n
=
tB_X(t)-\sum_{n=X+1}^{t-1}B_X(n).
$$

Therefore

$$
\max_{X\leq t\leq2X}
\left|\sum_{X<n\leq t}a_n\right|
\leq
3X\sup_{X\leq t\leq2X}|B_X(t)|
=o(X).
$$

In particular, the maximal dyadic-block condition holds for $X=2^k$. The dyadic decomposition in the proof of Theorem 5 uses no arithmetic property of the summands, so the same proof with $a_n$ in place of $\lambda(n)\lambda(n+h)$ gives $S(N)=o(N)$. $\square$

### 17.3 Equivalence for the Chowla correlation

Apply Theorems 7 and 8 to

$$
a_n=\lambda(n)\lambda(n+h),
$$

which satisfies $|a_n|=1$. For every fixed $h\geq1$, the ordinary two-point Chowla assertion is equivalent to the family of fixed-ratio shell limits

$$
\boxed{
\sum_{X/\rho<n\leq X}
\frac{\lambda(n)\lambda(n+h)}n
\longrightarrow0
\quad\text{for every fixed }\rho\in(1,2].
}
$$

This is a fixed-scale criterion: the logarithmic width $\log\rho$ is constant as $X\to\infty$.

### 17.4 Comparison with Tao's theorem

Tao's theorem in Section 16 assumes $\omega(X)\to\infty$. It therefore establishes cancellation on logarithmic windows whose width grows with $X$; it does not directly apply with a fixed $\omega(X)=\rho$.

The fixed-ratio criterion above shows exactly what would suffice for ordinary Chowla. The gap is not a normalization detail: the known logarithmically averaged theorem controls expanding logarithmic scales, whereas the equivalent ordinary target requires cancellation on every fixed logarithmic scale.

Consequently, substituting a fixed $\rho$ into Tao's theorem would be invalid because it violates the theorem's hypothesis $\omega(X)\to\infty$. Conversely, the theorem with $\omega(X)\to\infty$ cannot be cited as if it established the fixed-$\rho$ shell limit.

---

## 18. Expanding logarithmic windows do not control fixed-ratio shells

The fixed-ratio criterion in Section 17 is stronger than cancellation on windows whose logarithmic width tends to infinity. We now prove that this gap is real for bounded sign sequences, even when cancellation holds uniformly on every expanding logarithmic window.

### 18.1 A dyadic sign sequence

Define

$$
a_n=(-1)^k
\qquad\text{if}\qquad
2^k\leq n<2^{k+1},
\quad k=0,1,2,\ldots.
$$

For each complete dyadic block, let

$$
B_k=\sum_{2^k\leq n<2^{k+1}}\frac1n.
$$

For $m=2^k$, monotonicity of $1/t$ gives

$$
\int_m^{2m}\frac{dt}{t}
\leq
\sum_{n=m}^{2m-1}\frac1n
\leq
\frac1m+\int_m^{2m-1}\frac{dt}{t}
\leq
\log2+\frac1m.
$$

Therefore

$$
\log2\leq B_k\leq\log2+2^{-k}.
$$

In particular, $B_k$ is uniformly bounded.

### 18.2 Uniform bound on every harmonic interval

**Proposition 3.** There is an absolute constant $C$ such that for every pair of real numbers $1\leq y<x$,

$$
\left|\sum_{y<n\leq x}\frac{a_n}{n}\right|\leq C.
$$

**Proof.** The interval $(y,x]$ consists of at most two partial dyadic blocks together with a consecutive run of complete dyadic blocks.

The absolute harmonic weight of either partial block is at most the weight of its complete block, and these weights satisfy $B_k\leq\log2+1<2$. Their combined contribution is therefore at most $4$.

For the complete blocks, the signed contribution is a sum

$$
\sum_{k=r}^{s}(-1)^k B_k
=
\log2\sum_{k=r}^{s}(-1)^k
+
\sum_{k=r}^{s}(-1)^k(B_k-\log2).
$$

The first sum has absolute value at most $1$, so its contribution is at most $\log2$. The second is bounded uniformly in $r,s$, because

$$
\sum_{k=0}^{\infty}|B_k-\log2|<\infty
$$

by the explicit bound $0\leq B_k-\log2\leq2^{-k}$. Thus the complete-block contribution is at most $\log2+2$. Combining this with the two partial blocks gives, for example, the absolute bound

$$
\left|\sum_{y<n\leq x}\frac{a_n}{n}\right|
\leq 4+\log2+2<7.
$$

Thus one may take $C=7$. $\square$

### 18.3 Cancellation on all expanding logarithmic windows

Let $\omega(x)$ be any function satisfying

$$
1\leq\omega(x)\leq x,
\qquad
\omega(x)\to\infty.
$$

Apply Proposition 3 with $y=x/\omega(x)$. It gives

$$
\sum_{x/\omega(x)<n\leq x}\frac{a_n}{n}=O(1)
=o(\log\omega(x)).
$$

Thus this sequence has the same qualitative expanding-window cancellation as the conclusion of the logarithmically averaged theorem, for every admissible expanding window.

### 18.4 Failure on a fixed-ratio shell

Set $X=2^{K+1}$. Then

$$
\sum_{X/2<n\leq X}\frac{a_n}{n}
=
(-1)^K
\left(
B_K-\frac1{2^K}-\frac1{2^{K+1}}
\right).
$$

Since $B_K\to\log2$, it follows that

$$
\sum_{X/2<n\leq X}\frac{a_n}{n}
=
(-1)^K\log2+o(1).
$$

This does not tend to zero. Therefore cancellation on every logarithmic window whose width tends to infinity does not, for general bounded sign sequences, imply cancellation on the fixed-ratio shell $(X/2,X]$.

### 18.5 Consequence and limitation

The sequence $(a_n)$ is an obstruction to a **purely summability-theoretic** deduction from Tao-type expanding-window bounds to the fixed-ratio criterion. It is not multiplicative and is not the Liouville correlation sequence. It therefore neither proves nor disproves the ordinary Chowla assertion.

Any deduction for $\lambda(n)\lambda(n+h)$ must use additional arithmetic structure that rules out this dyadic scale oscillation. The published logarithmic theorem establishes the expanding-window estimate, but the argument above shows why that estimate alone cannot be promoted to the ordinary fixed-shift limit.

---

## 19. Two fixed logarithmic widths suffice

Section 17 asks for shell cancellation at every fixed ratio. We now reduce that family to two ratios. This is an equivalence theorem for bounded sequences; it supplies no arithmetic cancellation estimate by itself.

### 19.1 Statement, toy case, and proof architecture

**Theorem 9 (two-width criterion).** Let $(a_n)$ be a real sequence with $|a_n|\leq1$, and put

$$
S(N)=\sum_{n\leq N}a_n,
\qquad
W_r(X)=\sum_{X/r<n\leq X}\frac{a_n}{n}.
$$

Fix $r,s>1$ such that

$$
\frac{\log r}{\log s}\notin\mathbb Q.
$$

Then the following are equivalent:

1. $S(N)=o(N)$ through all positive integer cutoffs.
2. $W_r(X)\to0$ and $W_s(X)\to0$ through all positive integer cutoffs.

For example, $r=2$ and $s=3$ satisfy the hypothesis: a rational relation $\log2/\log3=p/q$ with positive integers $p,q$ would imply $2^q=3^p$, contradicting unique prime factorization. The nearby ratio $2^8/3^5=256/243$ illustrates how combinations of these two ratios produce a much shorter logarithmic width. Arbitrarily short widths, not just this numerical example, are needed in the proof.

The proof has four steps:

1. Allow real cutoffs with a vanishing rounding error.
2. Write shells as increments of one function on the logarithmic scale.
3. Show that lengths with vanishing increments form a closed additive subgroup of $\mathbb R$.
4. Use the irrational ratio to obtain every length, then apply Theorem 8.

### 19.2 Real cutoffs and a uniform increment bound

For real $x\geq1$, define

$$
Q(x)=\sum_{1\leq n\leq x}\frac{a_n}{n}.
$$

Thus $W_r(x)=Q(x)-Q(x/r)$ for large $x$, with all sums interpreted using integer indices. If $X=\lfloor x\rfloor$ and $r>1$ is fixed, then $Q(x)=Q(X)$. The interval between $X/r$ and $x/r$ has length less than one and contains at most one contributing integer. Consequently

$$
|W_r(x)-W_r(X)|=O_r(1/X).
$$

Integer-cutoff shell convergence therefore implies real-cutoff shell convergence.

We also need a bound that does not assume cancellation. For $1\leq A\leq B$, let $m=\lfloor A\rfloor$. Monotonicity of $1/u$ gives, when the sum is nonempty,

$$
\sum_{A<n\leq B}\frac1n
\leq\int_m^{\lfloor B\rfloor}\frac{du}{u}
\leq\log(B/A)+\log(A/m)
\leq\log(B/A)+\frac2A.
$$

For the last inequality, use $A/m\leq1+1/m$, $\log(1+v)\leq v$ for $v\geq0$, and $m\geq A/2$. The same final bound holds for an empty sum. Since $|a_n|\leq1$, it follows that

$$
|Q(B)-Q(A)|\leq\log(B/A)+\frac2A.
$$

Define $F(t)=Q(e^t)$ for real $t\geq0$. For any fixed real $u,v$ and sufficiently large $t$,

$$
\boxed{
|F(t+u)-F(t+v)|
\leq |u-v|+2e^{-t-\min(u,v)}.
}
$$

No boundedness of $F$ is asserted or needed. The bound controls its increments over nearby logarithmic lengths.

### 19.3 The set of vanishing increments

Define

$$
D=\left\{u\in\mathbb R:
F(t+u)-F(t)\longrightarrow0\ \text{as }t\to\infty\right\}.
$$

All limits are through real $t$, sufficiently large that every argument is nonnegative. Clearly $0\in D$.

If $u,v\in D$, then

$$
F(t+u+v)-F(t)
=[F(t+v+u)-F(t+v)]+[F(t+v)-F(t)]\longrightarrow0.
$$

Thus $u+v\in D$. Also

$$
F(t-u)-F(t)
=-[F((t-u)+u)-F(t-u)]\longrightarrow0,
$$

so $-u\in D$. Hence $D$ is an additive subgroup.

To prove it is closed, let $u_j\in D$ and $u_j\to u$. For each fixed $j$, the bound in Section 19.2 gives

$$
\begin{aligned}
\limsup_{t\to\infty}|F(t+u)-F(t)|
&\leq\limsup_{t\to\infty}|F(t+u)-F(t+u_j)|\\
&\quad+\limsup_{t\to\infty}|F(t+u_j)-F(t)|\\
&\leq|u-u_j|.
\end{aligned}
$$

Now let $j\to\infty$. The left side is zero, so $u\in D$. The order of limits is essential: $j$ is fixed before $t$ tends to infinity. No uniform cancellation for moving widths is assumed.

### 19.4 Irrational widths generate every length

Suppose condition 2 of Theorem 9 holds. Put $\alpha=\log r$ and $\beta=\log s$. Since

$$
F(t+\alpha)-F(t)=W_r(e^{t+\alpha}),
$$

and likewise for $\beta$, Section 19.2 implies $\alpha,\beta\in D$. Thus every integer combination $m\alpha+n\beta$ belongs to $D$.

Here is an elementary proof that these combinations are dense. For each positive integer $J$, place the $J+1$ fractional parts of

$$
0,\ \alpha/\beta,\ 2\alpha/\beta,\ldots,J\alpha/\beta
$$

in $J$ half-open intervals of length $1/J$ partitioning $[0,1)$. Two fractional parts lie in one interval. Subtracting them gives integers $m,n$ with

$$
0<|m\alpha+n\beta|<\beta/J.
$$

The expression is nonzero because $\alpha/\beta$ is irrational. Taking its absolute value, which remains in the subgroup, produces $d_J\in D$ with $0<d_J<\beta/J$.

For any real $u$, choose an integer $k_J$ nearest to $u/d_J$. Then $k_Jd_J\in D$ and

$$
|u-k_Jd_J|\leq d_J/2\longrightarrow0.
$$

Closedness therefore gives $u\in D$. We have proved $D=\mathbb R$.

For every fixed $\rho>1$, take $u=\log\rho$. Since

$$
W_\rho(x)=F(\log x)-F(\log x-\log\rho),
$$

we obtain $W_\rho(x)\to0$. Theorem 8 now gives $S(N)=o(N)$. Conversely, Theorem 7 gives condition 2 from condition 1. This proves Theorem 9. $\square$

### 19.5 Why one width, or commensurate widths, can fail

The irrationality hypothesis has a real role. We give a counterexample for every prescribed single ratio, not just for ratio 4.

**Proposition 4.** Fix $b>1$ and define

$$
a_n=(-1)^k\quad\text{when }b^k\leq n<b^{k+1},
\qquad k=0,1,2,\ldots.
$$

Then $W_{b^2}(x)=O_b(1/x)$ as $x\to\infty$, and every expanding logarithmic window has weighted sum $O_b(1)$. Nevertheless the ordinary averages have subsequential limits

$$
-\frac{b-1}{b+1}\quad\text{and}\quad\frac{b-1}{b+1}.
$$

**Proof.** Define $g(u)=(-1)^{\lfloor\log_b u\rfloor}$ for real $u\geq1$, so $a_n=g(n)$. On the logarithmic scale, $g(e^t)$ is periodic with period $2\log b$ and has integral zero over a period.

For $x\geq b^2$, partition $(x/b^2,x]$ at its block boundaries $b^k$. There are a bounded number of pieces. On each piece $g$ is constant, and comparison of the harmonic sum with the integral gives an error bounded by a constant times the reciprocal of the lower endpoint. Assigning a boundary integer to the appropriate piece has the same error bound. All endpoints are at least $x/b^2$, so

$$
W_{b^2}(x)
=\int_{x/b^2}^{x}\frac{g(u)}u\,du+O_b(1/x)
=O_b(1/x).
$$

For completeness, the comparison used here follows from

$$
\sum_{A<n\leq B}\frac1n
=\log(B/A)+O(1/A),\qquad B\geq A\geq1.
$$

The upper bound was proved in Section 19.2. The lower bound follows by comparing the sum to $\int_{\lfloor A\rfloor+1}^{\lfloor B\rfloor+1}du/u$, whose difference from $\log(B/A)$ is $O(1/A)$. Changing either endpoint convention alters at most one term.

The harmonic weight of a complete block $[b^k,b^{k+1})$ is consequently

$$
\log b+O_b(b^{-k}).
$$

The signed sum of the constant weights over consecutive complete blocks is bounded by $\log b$. The errors have finite total since $\sum_{k\geq0}b^{-k}<\infty$. Two partial end blocks contribute bounded weight. Hence

$$
\left|\sum_{y<n\leq x}\frac{a_n}{n}\right|=O_b(1)
\qquad(1\leq y<x),
$$

uniformly in the endpoints. This implies the expanding-window assertion exactly as in Section 18.3.

Finally let $N_K=\lceil b^K\rceil-1$. The first $K$ blocks contain all positive integers up to $N_K$, and their sizes are $\lceil b^{k+1}\rceil-\lceil b^k\rceil$. Therefore

$$
\begin{aligned}
S(N_K)
&=\sum_{k=0}^{K-1}(-1)^k
\bigl(\lceil b^{k+1}\rceil-\lceil b^k\rceil\bigr)\\
&=(b-1)\sum_{k=0}^{K-1}(-b)^k+O(K)\\
&=\frac{b-1}{b+1}\bigl(1-(-b)^K\bigr)+O(K).
\end{aligned}
$$

Since $N_K=b^K+O(1)$ and $K/b^K\to0$,

$$
\frac{S(N_K)}{N_K}
=(-1)^{K+1}\frac{b-1}{b+1}+o(1).
$$

Even and odd $K$ give the two claimed limits. $\square$

Given any single ratio $r>1$, take $b=\sqrt r$ to obtain a counterexample to its sufficiency. More generally, if $\log r/\log s=p/q\in\mathbb Q$ with positive integers $p,q$, write $r=d^p$ and $s=d^q$ for $d>1$, and take $b=\sqrt d$. Cancellation for ratio $d=b^2$ gives cancellation for each fixed integer power by the exact telescoping identity

$$
W_{d^m}(x)=\sum_{j=0}^{m-1}W_d(x/d^j).
$$

Thus this same sequence cancels for both $r$ and $s$ while its ordinary averages fail to converge. Theorem 9 cannot generally dispense with irrationality, even when expanding-window cancellation is also supplied.

### 19.6 Exact remaining target for the Liouville correlation

For each fixed $h\geq1$, Theorem 9 gives

$$
\boxed{
T_h(N)=o(N)
\quad\Longleftrightarrow\quad
\begin{cases}
\displaystyle\sum_{X/2<n\leq X}\frac{\lambda(n)\lambda(n+h)}n=o(1),\\[6pt]
\displaystyle\sum_{X/3<n\leq X}\frac{\lambda(n)\lambda(n+h)}n=o(1).
\end{cases}
}
$$

Both limits must hold for all sufficiently large cutoffs $X$, with $h$ fixed. Neither limit is proved in this paper. Tao's theorem as quoted in Section 16 supplies neither fixed-width hypothesis. Proposition 4 also rules out combining an expanding-window theorem with just one arbitrary fixed-width estimate as a general substitute.

The result reduces the list of sufficient estimates to two; it does not show that either estimate is easier to prove. The argument gives qualitative convergence, not a rate: the integer combinations approximating a desired width are fixed before the cutoff tends to infinity, and their coefficients can grow when a finer approximation is required. No originality claim is made for this elementary summability criterion.

---

## 20. An independent arithmetic bound at shift one

We now use complete multiplicativity to obtain an actual restriction on the ordinary correlation, beyond its general summability properties. The arithmetic proofs in this section and Section 21 are self-contained: neither Tao's logarithmic theorem nor the reported 2026 ordinary-correlation result is used in them. A subsequent comparison with the earlier cluster-set result is explicitly identified as such.

### 20.1 A dyadic identity and the first obstruction

Write $c(n)=c_1(n)=\lambda(n)\lambda(n+1)$. Complete multiplicativity gives

$$
\begin{aligned}
c(2n)c(2n+1)
&=\lambda(2n)\lambda(2n+1)^2\lambda(2n+2)\\
&=\lambda(2)^2\lambda(n)\lambda(n+1)=c(n).
\end{aligned}
$$

Thus

$$
\boxed{c(n)c(2n)c(2n+1)=1.}
$$

At least one term of each triple $(c(n),c(2n),c(2n+1))$ must equal $+1$. The possible triples are $(+,+,+)$, $(+,-,-)$, $(-,+,-)$, and $(-,-,+)$. In particular,

$$
c(n)+c(2n)+c(2n+1)\geq-1.
$$

There is no corresponding upper bound below $3$ from this identity: the all-positive triple is allowed. We therefore seek a one-sided estimate, without treating it as a proof of cancellation.

For a concrete example, the five index triples

$$
(1,2,3),\quad(4,8,9),\quad(5,10,11),\quad
(6,12,13),\quad(7,14,15)
$$

partition $\{1,\ldots,15\}$. Summing the five inequalities gives $T_1(15)\geq-5$. The issue for general $N$ is to construct disjoint triples while controlling unused indices.

The proof proceeds by packing triples near the largest indices, repeating on the initial segment left over, and bounding the number of unused indices at each stage. We then construct a completely multiplicative comparison sequence to test sharpness.

### 20.2 Disjoint packing at every cutoff

**Theorem 10.** For every integer $N\geq1$, set

$$
L_N=1+\lfloor\log_4 N\rfloor.
$$

Then

$$
P_1(N)\geq\frac N3-\frac{2L_N}{3},
\qquad
T_1(N)\geq-\frac N3-\frac{4L_N}{3}.
$$

Consequently

$$
\boxed{\liminf_{N\to\infty}C_1(N)\geq-\frac13.}
$$

**Proof.** We construct disjoint triples of the form $(n,2n,2n+1)$ in $\{1,\ldots,N\}$. At a stage with current cutoff $M\geq3$, put

$$
k=\left\lfloor\frac{M-1}{2}\right\rfloor,
\qquad j=\lfloor k/2\rfloor.
$$

Select all triples with $j<n\leq k$, and then repeat the construction on $\{1,\ldots,j\}$. The parent indices are $j+1,\ldots,k$. Their children are exactly $2j+2,\ldots,2k+1$, which lie above the parents since $2j+2>k$. Different parents have disjoint child pairs. All selected indices exceed $j$, and $2k+1\leq M$, so the recursive stages are also disjoint.

Apart from the recursive initial segment, the number of unused indices is

$$
r_M=M-j-3(k-j)=M-3k+2j.
$$

For $M\equiv0,1,2,3\pmod4$, this number is respectively $1,1,2,0$. Thus at most two indices are left unused at a stage. The next cutoff satisfies $j\leq M/4$. At the terminal stage $M\leq2$, leave those at most two indices unused. There are at most $L_N$ nonempty stages, so the total unused count $U$ satisfies $U\leq2L_N$.

Let $K$ be the number of selected triples. Then $3K=N-U$. Each triple contains a positive $c$-value by Section 20.1, so

$$
P_1(N)\geq K=\frac{N-U}{3}\geq\frac N3-\frac{2L_N}{3}.
$$

Using $T_1(N)=2P_1(N)-N$ proves the stated bound. Since $L_N/N\to0$, division by $N$ proves the limit-inferior assertion. $\square$

This elementary $1/3$ lower-density bound for equal adjacent Liouville signs is also recorded as an exercise in [Tao's lecture notes on the primes](https://icmu.ua/f/240358/x/2a4eb35b21/numbers-in-the-universe-tao-course-notes.pdf), in the discussion of Liouville sign patterns. The finite-cutoff proof above is supplied in full; no novelty is claimed for the asymptotic bound.

Combined with Section 16.2, the result refines the cluster information to

$$
0\in\mathcal K_1\subseteq[-1/3,1].
$$

Only the containment of zero in this last display uses Tao's logarithmic theorem. The lower endpoint bound itself is independent of it. Section 29 extends the packing argument to every fixed odd positive shift. The corresponding bound for even shifts is not established by this packing argument.

### 20.3 A sharp multiplicative counterexample to the restricted method

The hypotheses used so far cannot force the correlation to vanish, even if we add very strong one-point cancellation and the correct Liouville values at both 2 and 3.

**Proposition 5.** There is a completely multiplicative function $f:\mathbb N\to\{-1,1\}$ such that

$$
f(2)=f(3)=-1,
\qquad
\left|\sum_{n\leq N}f(n)\right|\leq1+\lfloor\log_3 N\rfloor,
$$

but

$$
\sum_{n\leq N}f(n)f(n+1)=-\frac N3+O(1).
$$

**Proof.** For positive integers $m$ not divisible by 3, define

$$
\chi(m)=
\begin{cases}
1,&m\equiv1\pmod3,\\
-1,&m\equiv2\pmod3.
\end{cases}
$$

Every positive integer has a unique expression $n=3^j m$ with $3\nmid m$. Set

$$
f(3^j m)=(-1)^j\chi(m).
$$

Multiplication of the two nonzero residue classes modulo 3 shows that $\chi$ is multiplicative on integers coprime to 3. The powers of 3 add under multiplication, so $f$ is completely multiplicative. Its first values are

$$
(f(1),\ldots,f(7))=(1,-1,-1,1,-1,1,1).
$$

Thus $f(2)=f(3)=-1$, but $f(7)=1\ne\lambda(7)$.

For real $X\geq1$, the sum of $\chi(m)$ over $m\leq X$ with $3\nmid m$ has absolute value at most 1: each complete residue block contributes $1-1=0$. Splitting the sum of $f$ according to the exact power of 3 gives

$$
\sum_{n\leq N}f(n)
=\sum_{j=0}^{\lfloor\log_3 N\rfloor}
(-1)^j\sum_{\substack{m\leq N/3^j\\3\nmid m}}\chi(m),
$$

which proves the one-point bound.

For the two-point sum, note that, for $m\geq0$,

$$
f(3m+1)=1,\qquad f(3m+2)=-1,
\qquad f(3m+3)=-f(m+1),\qquad f(3m+4)=1.
$$

Consequently the three consecutive correlation terms at indices $3m+1,3m+2,3m+3$ sum to

$$
-1+f(m+1)-f(m+1)=-1.
$$

For every integer $M\geq1$, therefore,

$$
\sum_{n=1}^{3M}f(n)f(n+1)=-M.
$$

At a general cutoff, at most two remaining sign terms change this identity, proving the asserted asymptotic. $\square$

This example shows that the constant $-1/3$ is optimal for the class used in Theorem 10, even after imposing the extra hypotheses in Proposition 5. It is not a counterexample to Chowla: $f$ differs from $\lambda$ at primes such as 7. It also does not satisfy zero logarithmic two-point average; Theorem 2 gives logarithmic correlation $-1/3$. It therefore tests the restricted multiplicativity-plus-one-point method, not all the information available about Liouville in this paper.

---

## 21. Prime-divisor averaging with an explicit error

To use more of the arithmetic structure, we now exploit $\lambda(p)=-1$ at every prime in a finite set. The first task is to justify inserting a prime-divisor weight. We prove its error tends to zero for a concrete growing choice of primes, then identify the remaining bilinear estimate.

The proof has three parts: count the first two moments of the divisor weight; use complete multiplicativity to rewrite the weighted correlation; and expand a Cauchy–Schwarz bound, keeping the off-diagonal sums explicit.

### 21.1 Definitions and a finite example

Fix integers $N,h\geq1$ and a nonempty finite set $\mathcal P$ of primes not exceeding $N$. Define

$$
k=\#\mathcal P,\qquad
\sigma=\sum_{p\in\mathcal P}\frac1p,\qquad
A(n)=\sum_{p\in\mathcal P}\mathbf1_{p\mid n},
$$

where $\mathbf1_{p\mid n}$ is 1 if $p$ divides $n$ and 0 otherwise. Each prime is counted once, regardless of its exponent. Also put

$$
B_{\mathcal P,h}(N)
=\sum_{p\in\mathcal P}\sum_{m\leq N/p}
\lambda(m)\lambda(pm+h).
$$

For $N=12$, $h=1$, and $\mathcal P=\{2,3\}$, direct calculation gives

$$
\sigma=\frac56,\quad T_1(12)=-2,\quad B_{\mathcal P,1}(12)=2,
\quad \frac{T_1(12)}{12}+\frac{B_{\mathcal P,1}(12)}{12\sigma}=\frac1{30}.
$$

Thus the weighted substitution has an error even at a small concrete cutoff; it must be bounded rather than silently discarded.

### 21.2 The divisor-weight variance

**Lemma 1.** With the definitions above,

$$
\boxed{
\sum_{n\leq N}(A(n)-\sigma)^2
\leq N\sigma+2\sigma k.
}
$$

**Proof.** Counting multiples gives

$$
\sum_{n\leq N}A(n)=\sum_{p\in\mathcal P}\lfloor N/p\rfloor
\geq N\sigma-k.
$$

Distinct primes are coprime, so an integer is divisible by both $p$ and $q$ exactly when it is divisible by $pq$. Therefore

$$
\begin{aligned}
\sum_{n\leq N}A(n)^2
&=\sum_{p\in\mathcal P}\lfloor N/p\rfloor
+2\sum_{\substack{p,q\in\mathcal P\\p<q}}\lfloor N/(pq)\rfloor\\
&\leq N\left(\sigma+\sigma^2-\sum_{p\in\mathcal P}\frac1{p^2}\right).
\end{aligned}
$$

Expanding the square and using the two bounds yields

$$
\begin{aligned}
\sum_{n\leq N}(A(n)-\sigma)^2
&=\sum_{n\leq N}A(n)^2-2\sigma\sum_{n\leq N}A(n)+N\sigma^2\\
&\leq N\left(\sigma-\sum_{p\in\mathcal P}\frac1{p^2}\right)+2\sigma k\\
&\leq N\sigma+2\sigma k.
\end{aligned}
$$

No independence assumption about divisibility events has been used. $\square$

### 21.3 The prime-averaging identity and its controlled error

**Theorem 11.** For every $N,h,\mathcal P$ as in Section 21.1,

$$
\boxed{
\left|C_h(N)+\frac{B_{\mathcal P,h}(N)}{N\sigma}\right|
\leq\sqrt{\frac{1+2k/N}{\sigma}}.
}
$$

**Proof.** Cauchy–Schwarz and $|c_h(n)|=1$ give

$$
\begin{aligned}
\left|T_h(N)-\frac1\sigma\sum_{n\leq N}A(n)c_h(n)\right|
&\leq\frac1\sigma\sqrt{N\sum_{n\leq N}(A(n)-\sigma)^2}\\
&\leq N\sqrt{\frac{1+2k/N}{\sigma}}.
\end{aligned}
$$

The weighted sum itself has an exact arithmetic form:

$$
\begin{aligned}
\sum_{n\leq N}A(n)c_h(n)
&=\sum_{p\in\mathcal P}\sum_{m\leq N/p}\lambda(pm)\lambda(pm+h)\\
&=-\sum_{p\in\mathcal P}\sum_{m\leq N/p}\lambda(m)\lambda(pm+h)\\
&=-B_{\mathcal P,h}(N).
\end{aligned}
$$

Here the second line uses $\lambda(pm)=-\lambda(m)$, without any coprimality restriction on $p$ and $m$. We have not simplified $\lambda(pm+h)$: the shift prevents that simplification in general. Substitution and division by $N$ prove the theorem. $\square$

For a concrete asymptotic choice, take

$$
\mathcal P_N=\{p\text{ prime}:p\leq N^{1/4}\},\qquad N\geq16,
$$

and denote its parameters by $k_N,\sigma_N$. Then $k_N\leq N^{1/4}$ and $\sigma_N\to\infty$.

The latter fact needs only the elementary divergence of the sum of prime reciprocals. Indeed, if $\sum_p1/p$ converged, the inequality $-\log(1-1/p)\leq2/p$ would bound all finite products $\prod_{p\leq M}(1-1/p)^{-1}$ by one constant. Expanding the geometric series for this finite product includes every integer $n\leq M$ with weight $1/n$, so

$$
\sum_{n\leq M}\frac1n\leq\prod_{p\leq M}(1-1/p)^{-1},
$$

contradicting divergence of the harmonic series. This proves $\sigma_N\to\infty$, without a prime number theorem or a rate estimate.

It follows that

$$
\left|C_h(N)+\frac{B_{\mathcal P_N,h}(N)}{N\sigma_N}\right|
\leq\sqrt{\frac{1+2N^{-3/4}}{\sigma_N}}=o(1).
$$

The replacement error is therefore proved to vanish. What remains is

$$
\boxed{B_{\mathcal P_N,h}(N)=o(N\sigma_N).}
$$

This last estimate is not proved here. Theorem 11 makes it equivalent to the ordinary target for this choice of prime sets. The unconditional progress is the controlled replacement error and the exact arithmetic expression to which the remaining cancellation belongs.

### 21.4 The diagonal is controlled; the off-diagonal estimate remains

Put $p_0=\min\mathcal P$. For distinct $p,q\in\mathcal P$ with $p<q$, define

$$
R_{p,q,h}(N)
=\sum_{m\leq N/q}\lambda(pm+h)\lambda(qm+h),
\qquad
\mathcal E_{\mathcal P,h}(N)
=\sum_{\substack{p,q\in\mathcal P\\p<q}}|R_{p,q,h}(N)|.
$$

**Proposition 6.** The following finite bound holds:

$$
\boxed{
|C_h(N)|
\leq\sqrt{\frac{1+2k/N}{\sigma}}
+\sqrt{\frac{1}{p_0\sigma}
+\frac{2\mathcal E_{\mathcal P,h}(N)}{p_0N\sigma^2}}.
}
$$

**Proof.** Let $M=\lfloor N/p_0\rfloor$ and set

$$
U(m)=\sum_{\substack{p\in\mathcal P\\pm\leq N}}\lambda(pm+h),
\qquad 1\leq m\leq M.
$$

Then $B_{\mathcal P,h}(N)=\sum_{m\leq M}\lambda(m)U(m)$. By Cauchy–Schwarz,

$$
|B_{\mathcal P,h}(N)|^2\leq M\sum_{m\leq M}|U(m)|^2.
$$

Expand the square. Its diagonal terms contribute $\sum_{p\in\mathcal P}\lfloor N/p\rfloor$, since $\lambda(pm+h)^2=1$. A pair $p<q$ occurs exactly for $m\leq N/q$, so

$$
\sum_{m\leq M}|U(m)|^2
=\sum_{p\in\mathcal P}\lfloor N/p\rfloor
+2\sum_{\substack{p,q\in\mathcal P\\p<q}}R_{p,q,h}(N)
\leq N\sigma+2\mathcal E_{\mathcal P,h}(N).
$$

Using $M\leq N/p_0$ and dividing by $N^2\sigma^2$ gives

$$
\frac{|B_{\mathcal P,h}(N)|}{N\sigma}
\leq\sqrt{\frac{1}{p_0\sigma}
+\frac{2\mathcal E_{\mathcal P,h}(N)}{p_0N\sigma^2}}.
$$

Combine this with Theorem 11. $\square$

For the sets $\mathcal P_N$ above, the divisor-replacement term and the diagonal contribution both tend to zero. A sufficient additional estimate is

$$
\boxed{
\mathcal E_{\mathcal P_N,h}(N)=o(N\sigma_N^2)
\quad\text{for each fixed }h\geq1.
}
$$

This is a sufficient condition, not an equivalence: taking absolute values of all off-diagonal sums may lose useful cancellation. No such bound is established here.

Already the pair $p=2,q=3$ asks about $\lambda(2m+h)\lambda(3m+h)$. The determinant of the two affine forms $pm+h$ and $qm+h$ is $h(p-q)\ne0$, so these are genuine two-form correlations. They are not one-point Liouville sums. Moreover, in $\mathcal P_N$ the coefficients vary with $N$, so separate qualitative estimates for each fixed pair cannot simply be summed over the growing family.

There is a valid alternative order of limits: fix $\mathcal P$ first. If every fixed distinct pair satisfied $R_{p,q,h}(N)=o(N)$, the finite sum would be $o(N)$, and Proposition 6 would give

$$
\limsup_{N\to\infty}|C_h(N)|
\leq\frac{1+1/\sqrt{p_0}}{\sqrt\sigma}.
$$

One could then take larger fixed prime sets with $\sigma\to\infty$. However, those pairwise affine-correlation estimates would be additional unproved arithmetic input. The reduction must not be presented as establishing them.

### 21.5 What the independent step has accomplished

Theorem 10 gives a genuine one-sided restriction at shift one. Proposition 5 proves a limit of that restricted method, even with strong one-point cancellation. Theorem 11 uses all primes in a growing set and proves that introducing their divisor weight costs $o(1)$ after normalization. Proposition 6 isolates a diagonal term that also tends to zero.

The remaining task on this route is to bound the bilinear expression $B_{\mathcal P_N,h}(N)$, or to establish a sufficient off-diagonal estimate. Bounding the shifted factors separately, treating divisibility as probabilistic independence, or assuming the affine correlations vanish would leave the central gap unchanged. No ordinary Chowla conclusion is drawn from the partial estimates above.

---

## 22. Auditing the arithmetic input at a finite prime cutoff

Section 21 leaves an off-diagonal correlation estimate unproved. Before trying to infer that estimate from multiplicativity and one-point cancellation, we test those premises more thoroughly. Proposition 5 handled the prime values at 2 and 3. We now extend the obstruction to every fixed finite set of prescribed Liouville prime values, and compute a specific nonvanishing affine correlation.

The construction and proofs in this section are independent of the external correlation theorems discussed earlier. They establish limitations of proposed inputs; they do not establish a new bound for the actual Liouville bilinear sum.

### 22.1 The construction and a concrete test

Let $f_0$ denote the function in Proposition 5:

$$
f_0(3^j m)=(-1)^j\chi(m),\qquad 3\nmid m,
$$

where $\chi(m)=1$ for $m\equiv1\pmod3$ and $\chi(m)=-1$ for $m\equiv2\pmod3$. Thus $f_0(3)=-1$, and for a prime $p\ne3$ its value is $\chi(p)$.

Fix a real number $z\geq3$ and define

$$
\mathcal S_z=\{p\leq z:p\text{ is prime and }p\equiv1\pmod3\},
\qquad s=\#\mathcal S_z.
$$

For a prime $p$, let $v_p(n)$ be the exponent of $p$ in $n$. Set

$$
\boxed{f_z(n)=f_0(n)\prod_{p\in\mathcal S_z}(-1)^{v_p(n)}.}
$$

An empty product is 1. Every factor is completely multiplicative, so $f_z$ is completely multiplicative and takes values in $\{-1,1\}$. For $p\leq z$, primes congruent to 1 modulo 3 are exactly the ones whose $f_0$-value needed changing. Consequently

$$
f_z(p)=-1=\lambda(p)\qquad(p\leq z).
$$

In particular, $f_z(n)=\lambda(n)$ for every positive integer whose prime factors are all at most $z$. This includes every $n\leq z$.

The first additional test is $z=7$. Here $\mathcal S_7=\{7\}$, so $f_7(n)=f_0(n)(-1)^{v_7(n)}$ matches Liouville at 2, 3, 5, and 7. We will prove

$$
\sum_{n\leq N}f_7(n)=O((1+\log N)^2),
\qquad
\frac1N\sum_{n\leq N}f_7(n)f_7(n+1)\longrightarrow-\frac16.
$$

The proof architecture is:

1. Express each finite prime modification by a divisor sum, preserving strong one-point cancellation.
2. Truncate the relevant prime valuations to obtain periodic functions with explicit approximation errors.
3. Use the Chinese remainder theorem to compute their correlation means as products of finite local means.
4. Pass to the limit with a quantitative error, keeping $z$ fixed throughout.

### 22.2 One-point cancellation survives every finite modification

**Proposition 7.** For every fixed $z\geq3$ and integer $N\geq1$,

$$
\left|\sum_{n\leq N}f_z(n)\right|
\leq
2^s\bigl(1+\lfloor\log_3 N\rfloor\bigr)
\prod_{p\in\mathcal S_z}\bigl(1+\lfloor\log_p N\rfloor\bigr).
$$

In particular, the sum is $O_z((1+\log N)^{s+1})=o(N)$.

**Proof.** Define a function $g$ supported on integers whose prime factors lie in $\mathcal S_z$, by

$$
g(1)=1,\qquad g(p^j)=2(-1)^j\quad(p\in\mathcal S_z,\ j\geq1),
$$

and extend it multiplicatively on this support. Set $g(d)=0$ outside the support. We claim the exact identity

$$
f_z(n)=\sum_{d\mid n}g(d)f_0(n/d).
$$

To check it, factor the divisor sum over the prime powers dividing $n$. At a prime $p\in\mathcal S_z$, $f_0(p)=1$, and for every $a\geq0$,

$$
\sum_{j=0}^{a}g(p^j)f_0(p^{a-j})
=1+2\sum_{j=1}^{a}(-1)^j=(-1)^a=f_z(p^a).
$$

At a prime outside $\mathcal S_z$, only the divisor exponent zero contributes, giving $f_0(p^a)=f_z(p^a)$. Multiplication over the prime powers proves the identity.

Interchanging finite sums now gives

$$
\sum_{n\leq N}f_z(n)
=\sum_{d\leq N}g(d)\sum_{m\leq N/d}f_0(m).
$$

By Proposition 5, the inner sum has absolute value at most $1+\lfloor\log_3 N\rfloor$. Also $|g(d)|\leq2^s$. Each exponent of a supported $d\leq N$ is at most $\lfloor\log_p N\rfloor$, so there are at most

$$
\prod_{p\in\mathcal S_z}(1+\lfloor\log_p N\rfloor)
$$

such divisors. These bounds give the result. $\square$

### 22.3 Periodic truncation and the exact correlation limit

Define

$$
\mathcal R_z=\{3\}\cup\mathcal S_z,
\qquad Q_z=\prod_{r\in\mathcal R_z}r.
$$

**Theorem 12.** For fixed $z\geq3$, the ordinary adjacent correlation of $f_z$ exists and equals

$$
\boxed{
L_z=-\frac13\prod_{p\in\mathcal S_z}\frac{p-3}{p+1}<0.
}
$$

More precisely, for every integer $K\geq1$ and $N\geq1$,

$$
\left|\frac1N\sum_{n\leq N}f_z(n)f_z(n+1)-L_z\right|
\leq4\sum_{r\in\mathcal R_z}r^{-K}
+\frac{2\bigl(\#\mathcal R_z+Q_z^K\bigr)}N.
$$

Thus, with $\delta_z=\log3/(2\log Q_z)>0$,

$$
\frac1N\sum_{n\leq N}f_z(n)f_z(n+1)
=L_z+O_z(N^{-\delta_z}).
$$

**Proof.** For $r=3$ write $u_3(n)=f_0(n)$; for $p\in\mathcal S_z$ write $u_p(n)=(-1)^{v_p(n)}$. For each $r\in\mathcal R_z$, truncate by

$$
u_{r,K}(n)=
\begin{cases}
u_r(n),&r^K\nmid n,\\
0,&r^K\mid n.
\end{cases}
$$

This function is periodic modulo $r^K$. For $r=3$, if $v_3(n)=j<K$, the value uses only $j$ and $n/3^j$ modulo 3, both determined by $n$ modulo $3^K$. The verification for $r\in\mathcal S_z$ uses only the valuation. Define

$$
F_K(n)=\prod_{r\in\mathcal R_z}u_{r,K}(n),
\qquad q_K=Q_z^K.
$$

Then $F_K$ is periodic modulo $q_K$ and equals $f_z$ unless some $r^K$ divides $n$, in which case $F_K(n)=0$. Hence

$$
|f_z(n)f_z(n+1)-F_K(n)F_K(n+1)|
\leq\sum_{r\in\mathcal R_z}
\bigl(\mathbf1_{r^K\mid n}+\mathbf1_{r^K\mid n+1}\bigr).
$$

Averaging through $N$ bounds this error by

$$
2\sum_{r\in\mathcal R_z}r^{-K}+\frac{2\#\mathcal R_z}{N}.
$$

Let $\mu_K$ be the mean of $F_K(n)F_K(n+1)$ over one full period. Since these terms have absolute value at most 1, splitting an initial segment into complete periods and a final partial period gives

$$
\left|\frac1N\sum_{n\leq N}F_K(n)F_K(n+1)-\mu_K\right|
\leq\frac{2q_K}{N}.
$$

The moduli $r^K$ are pairwise coprime. The Chinese remainder theorem identifies the residue classes modulo $q_K$ with all tuples of residue classes modulo the $r^K$. Summing a product over this Cartesian product therefore gives the exact factorization

$$
\mu_K=\prod_{r\in\mathcal R_z}\beta_{r,K},
\qquad
\beta_{r,K}=\frac1{r^K}\sum_{n=1}^{r^K}u_{r,K}(n)u_{r,K}(n+1).
$$

This is finite residue counting, not an assumption of statistical independence about Liouville.

For $r=3$, the values at $3m+1$, $3m+2$, and $3m+4$ remain $1,-1,1$ under truncation. If the value at $3m+3$ is $a$, the three adjacent products sum to $-1-a+a=-1$. Since $3^K$ is divisible by 3,

$$
\beta_{3,K}=-\frac13
$$

exactly, including the periodic endpoint.

For a prime $p\in\mathcal S_z$, the fraction of residues for which neither $n$ nor $n+1$ is divisible by $p$ is $1-2/p$; their product is 1. The residues with $v_p(n)=j$ have proportion $(p-1)/p^{j+1}$, and so do those with $v_p(n+1)=j$. These two events are disjoint for $j\geq1$. Terms with either valuation at least $K$ vanish after truncation. Thus

$$
\beta_{p,K}=1-\frac2p
+2\sum_{j=1}^{K-1}(-1)^j\frac{p-1}{p^{j+1}}.
$$

Summing the infinite geometric series yields

$$
\beta_p:=\lim_{K\to\infty}\beta_{p,K}
=1-\frac4{p+1}=\frac{p-3}{p+1},
\qquad
|\beta_{p,K}-\beta_p|
=\frac{2(p-1)}{p+1}p^{-K}\leq2p^{-K}.
$$

Every factor has absolute value at most 1, so telescoping the finite products gives

$$
|\mu_K-L_z|\leq2\sum_{r\in\mathcal R_z}r^{-K}.
$$

Combining the three error bounds proves the displayed finite estimate. For fixed $z$, first let $N\to\infty$ with $K$ fixed, and then let $K\to\infty$. This establishes the limit. Every prime in $\mathcal S_z$ is at least 7, so every factor $(p-3)/(p+1)$ is strictly positive; hence $L_z<0$.

For the effective bound, take $N\geq Q_z^2$ and

$$
K=\left\lfloor\frac{\log N}{2\log Q_z}\right\rfloor.
$$

Then $q_K\leq N^{1/2}$ and, for each fixed $r\in\mathcal R_z$,

$$
r^{-K}\leq r N^{-\log r/(2\log Q_z)}
\leq r N^{-\delta_z}.
$$

Since $\delta_z\leq1/2$, the finite estimate proves the stated rate. $\square$

For the concrete cutoffs $z=7$ and $z=13$, this gives respectively

$$
L_7=-\frac13\frac{7-3}{7+1}=-\frac16,
\qquad
L_{13}=-\frac13\frac{7-3}{7+1}\frac{13-3}{13+1}
=-\frac5{42}.
$$

### 22.4 An explicit off-diagonal term that does not cancel

The base function $f_0$ also directly tests the off-diagonal step in Section 21.4. It agrees with Liouville at the primes 2, 3, and 5 and has one-point sums $O(\log N)$, but a relevant affine correlation is large.

**Proposition 8.** For positive integers $M$,

$$
\sum_{m=1}^{M}f_0(2m+1)f_0(5m+1)
=\frac59M+O(\log(2M)).
$$

**Proof.** We first record a one-point bound on arithmetic progressions. If $a,b\geq1$ are fixed integers with $3\nmid a$, then

$$
\sum_{r=0}^{J-1}f_0(ar+b)=O_{a,b}(\log(2J)).
$$

Indeed, at each valuation $j$, the conditions $ar+b\equiv3^j$ and $ar+b\equiv2\cdot3^j\pmod{3^{j+1}}$ specify two residue classes of $r$, because $a$ is invertible modulo $3^{j+1}$. Their counts in $0\leq r<J$ differ by at most one. Their $f_0$-values are $(-1)^j$ and $-(-1)^j$. Summing over $0\leq j\leq\lfloor\log_3(a(J-1)+b)\rfloor$ gives the bound for $J\geq1$.

Now put $m=9r+t$, where $1\leq t\leq9$. Direct use of the residue definition of $f_0$ gives the following nine products, in order:

$$
\bigl(f_0(2m+1)f_0(5m+1)\bigr)_{t=1}^{9}
=\bigl(-1,1,1,-f_0(2r+1),1,1,f_0(5r+4),1,1\bigr).
$$

Their sum is $5-f_0(2r+1)+f_0(5r+4)$. For $M=9J$, the progression bounds with $(a,b)=(2,1)$ and $(5,4)$ therefore give

$$
\sum_{m=1}^{9J}f_0(2m+1)f_0(5m+1)=5J+O(\log(2J)).
$$

At most eight terms remain for a general cutoff, proving the result. $\square$

In the notation of Section 21.4, if the Liouville factors were replaced by $f_0$ and $h=1$, this would give

$$
R^{(f_0)}_{2,5,1}(N)=\frac N9+O(\log(2N)).
$$

Thus even one-point cancellation on every progression with step coprime to 3 does not make this off-diagonal term small. This is a counterexample to that proposed inference, not a claim about the actual Liouville affine correlation.

### 22.5 Consequences for the next proof step

For every fixed $z$, Proposition 7 and Theorem 12 supply all of the following simultaneously:

- complete multiplicativity and sign values;
- the exact Liouville values at every prime at most $z$;
- one-point sums bounded by a fixed power of $1+\log N$;
- an ordinary adjacent correlation limit $L_z\ne0$.

Consequently, no implication using only those properties for a fixed $z$ can prove ordinary two-point cancellation. Proposition 8 shows concretely how the off-diagonal estimate can fail under a smaller set of those premises.

There are important limits to this conclusion. The comparison function changes when $z$ changes; no single comparison function here matches all of Liouville's prime values. The constants and exponent $\delta_z$ in the estimates also depend on $z$. Thus this construction does not refute a uniform bound whose error tends to zero as the prime cutoff grows. It does not refute the desired bilinear or off-diagonal estimate for Liouville. Finally, by Theorem 2, $f_z$ has logarithmic adjacent correlation $L_z\ne0$, so it does not satisfy the logarithmic two-point conclusion already available for Liouville.

The current independent prime-divisor route therefore still needs an estimate that controls the signed bilinear sum, or its sufficient off-diagonal majorant, while using arithmetic information beyond any single fixed list of prime values. Section 21.3 already handles the replacement error for a growing prime set. This section does not supply the remaining saving; it rigorously rules out substituting finite prime agreement and one-point cancellation for that saving.

---

## 23. Assumptions and claim audit

The assumptions used in Sections 12.5 and 19–22 are explicit below; Section 29.3 adds the ledger for Sections 28–29.

| Assumption | Where used | Can it be removed here? |
|---|---|---|
| $a_n$ is real and bounded | Theorem 3: finite liminf/limsup, positive weighted averaging, shrinking increments | Real-valuedness is needed for this interval formulation; boundedness is a sufficient hypothesis used in the proof. |
| $\lvert a_n\rvert\leq1$ | Section 19.2: harmonic comparison controls changes in cutoff and width | Any fixed finite bound works after rescaling; no unbounded-sequence extension is proved. |
| $r,s>1$ are fixed and $\log r/\log s$ is irrational | Section 19.4: dense additive subgroup | Commensurate widths fail in general by Proposition 4. |
| Both shell limits hold at every sufficiently large integer cutoff | Sections 19.2–19.4: extension to real cutoffs and translated increments | Limits only along selected subsequences do not establish these steps. |
| $h$ is fixed and positive | Section 16: Tao's determinant condition; Section 19.6: application | No Chowla cancellation uniform in growing $h$ is established. |
| $c(n)=c(2n)c(2n+1)$ and $c(n)\in\{-1,1\}$ | Theorem 10: disjoint triples force positive terms | Verified for $c_1$ by complete multiplicativity; sharp in this restricted class by Proposition 5. |
| Distinct primes in $\mathcal P$, with $\sigma>0$ | Lemma 1: joint divisibility is divisibility by $pq$ | No statistical independence is assumed. |
| Complete multiplicativity and $\lambda(p)=-1$ for every $p\in\mathcal P$ | Theorem 11: exact bilinear rewrite | Proposition 5 does not satisfy the prime-value condition for all growing sets. |
| $\sigma_N\to\infty$ and $k_N/N\to0$ | Section 21.3: replacement error vanishes | Proved for $p\leq N^{1/4}$ using an elementary Euler-product argument. |
| The prime cutoff $z$ is fixed | Proposition 7 and Theorem 12: finite products, constants, and rates | No estimate uniform in growing $z$ is claimed. |
| Distinct prime-power moduli and periodic truncated factors | Theorem 12: exact Chinese-remainder factorization | Applies to the constructed comparison functions; it is not a local factorization for Liouville. |
| $3\nmid a$ for the progression $ar+b$ | Proposition 8: each valuation sign specifies one residue class | Verified for both progressions used in its proof. |

The claim–evidence map separates proved consequences from the remaining arithmetic input:

| Claim | Evidence | Status in this paper |
|---|---|---|
| A logarithmic limit is an ordinary cluster value for bounded real sequences | Theorem 3 and Theorem 1 | Proved |
| $0\in\mathcal K_h$ and some $C_h(N_j)\to0$ | Section 16.2, using Tao's theorem and Theorem 3 | Proved using the cited theorem |
| If $C_h(N)$ converges, its limit is zero | Theorem 2 and Section 16.2 | Proved using the cited theorem |
| Two fixed shell widths with irrational ratio imply ordinary cancellation | Theorem 9, Sections 19.2–19.4 | Proved |
| One width, or two commensurate widths, need not suffice even with expanding-window cancellation | Proposition 4 | Proved by counterexample |
| Both ratio-2 and ratio-3 Liouville shell sums tend to zero | Section 19.6 identifies the estimates but supplies no bound | Gap: arithmetic input still needed |
| $\liminf C_1(N)\geq-1/3$ | Theorem 10, including the explicit finite error | Proved independently |
| Multiplicativity, $f(2)=f(3)=-1$, and one-point sums $O(\log N)$ do not force two-point cancellation | Proposition 5 | Proved by a completely multiplicative counterexample |
| Prime-divisor replacement has error tending to zero for $\mathcal P_N$ | Lemma 1 and Theorem 11 | Proved independently |
| The diagonal contribution after Cauchy–Schwarz tends to zero | Proposition 6 | Proved independently |
| $B_{\mathcal P_N,h}(N)=o(N\sigma_N)$ | Section 21.3 identifies the sum but supplies no saving | Gap: equivalent remaining bilinear estimate |
| $\mathcal E_{\mathcal P_N,h}(N)=o(N\sigma_N^2)$ | Section 21.4 identifies a sufficient bound | Gap: sufficient off-diagonal estimate, not assumed |
| Agreement with Liouville at every prime below a fixed cutoff, even with polylogarithmic one-point sums, does not imply ordinary two-point cancellation | Proposition 7 and Theorem 12 | Proved by explicit comparison functions |
| The comparison function's correlation limit has the stated product formula and effective error | Theorem 12 | Proved by periodic truncation and finite residue counting |
| Strong one-point progression bounds do not force the tested affine correlation to vanish | Proposition 8 | Proved by an explicit nonzero off-diagonal mean |
| Pointwise scaling $c_h(kn)=c_{h/k}(n)$ whenever $k\mid h$ | Section 26.1, Lemma 2 | Proved (exact identity) |
| The $k$-divisible part of a fixed shell equals $k^{-1}W^{(h/k)}_\rho(X/k)$ | Section 26.2, Corollary | Proved (exact identity); does not bound the shells |
| Two fixed shells $W^{(h)}_2(X),W^{(h)}_3(X)\to0$ iff $T_h(N)=o(N)$ | Section 26.4, Theorem 9 | Equivalence proved; convergence of either shell is open |
| $B_{\mathcal P_N,h}(N)=o(N\sigma_N)$ iff Chowla for shift $h$ | Section 27.1, Theorem 11 + $\sigma_N\to\infty$ | Equivalence proved; estimate itself is open |
| $p\mid h$ part of $B_{\mathcal P_N,h}$ is $O_h(N)=o(N\sigma_N)$ | Section 27.2, Lemma 3 | Proved exactly |
| CS reduction: diagonal controlled, signed off-diagonal sum is the barrier | Section 27.3, Proposition | Reduction exact; off-diagonal sum open |
| Fixed-pair cancellation can suffice by first fixing the prime cutoff | Sections 21.4, 27.4, 28.3 | Implication proved; the required arithmetic estimates are unproved here |
| Signed off-diagonal sum $\sum_{p<q}R_{p,q,h}(N/q)=o(N\sigma_N^2)$ suffices | Section 27.5 | Sufficient condition; necessity not proved |
| Only pairs within common dyadic prime blocks are needed in an alternative sufficient criterion | Theorem 13 and Section 28.3 | Proved finite bound and implication; within-block cancellation remains a gap |
| Every fixed $f_z$ fails the within-block mean-cancellation input | Section 28.4 | Proved quantitative obstruction, with constant depending on $z$ |
| $\liminf C_h(N)\geq-1/3$ for every fixed odd $h$ | Theorem 14 | Proved independently, with explicit boundary error |
| The reported 2026 ordinary-correlation result can be used without further checking | Scope note in Section 1 | Not adopted; external proof not audited here |

---

## 24. Theoretical proof program

The objective is to prove, for every fixed $h\geq1$,

$$
T_h(N)=o(N).
$$

The work must be organized into claims whose hypotheses and conclusions can each be checked independently:

1. Establish an exact structural identity or decomposition for $T_h(N)$.
2. Derive a cancellation estimate from that structure, with all error terms explicit.
3. Show that the estimate is uniform for every sufficiently large $N$, not merely along a subsequence.
4. Prove that the total error is $o(N)$ for the fixed shift under consideration.
5. Only then conclude that $\iota_d(c_h)=0$.

The parity and quadratic-polynomial formulations above identify equivalent forms of the target. Neither currently supplies the missing cancellation estimate. A proposed decomposition is useful only if it yields a bound stronger than the trivial estimate $|T_h(N)|\leq N$.

Section 19 gives a specific alternative target: prove the ratio-2 and ratio-3 shell estimates in Section 19.6, with the shift fixed and the cutoff unrestricted. Any proposed use of multiplicativity must retain the resulting shifted arguments and cutoff changes explicitly. Merely deriving more equivalent formulations, or proving convergence along a subsequence already guaranteed by Section 16.2, does not supply these two estimates.

The independent prime-divisor route in Section 21 has now proved the replacement error and controlled the Cauchy–Schwarz diagonal. Its next concrete target is a saving for $B_{\mathcal P_N,h}(N)$; the stronger absolute off-diagonal bound in Section 21.4 is one sufficient route. Any further proof attempt should identify which property of Liouville controls those affine-form sums and check whether the proposed argument would also incorrectly apply to Proposition 5's comparison function.

Section 28 gives a more localized sufficient route: establish $\eta_{\mathcal P_N^*,h}(N)\to0$, or the fixed-block criterion in Section 28.3. This needs only pairs of primes in a common dyadic block. The theorem removes the global pair-counting loss but does not prove this new arithmetic input. Section 29 separately extends the unconditional one-sided lower bound to all odd shifts.

Section 22 strengthens this test to comparison functions matching every prime below an arbitrary fixed cutoff. A proposed cancellation proof must identify the additional hypothesis or uniform estimate that excludes these functions. Correct handling of a finite set of primes and one-point progression estimates alone does not prove the off-diagonal input, as Proposition 8 demonstrates directly.

The discrete-Iota notation records the limiting average and its possible cluster set. By itself it does not create cancellation in the Liouville sequence. Any proof must establish that cancellation through a new theorem or a valid application of an existing theorem, with its assumptions stated and verified.

Until a proof establishes the required $o(N)$ estimate, the two-point assertion remains a conjectural target in this project.

## 26. A structural scaling step and the two-shell target

### 26.1 Pointwise scaling for composite shifts

**Lemma 2.** Let $h\geq1$ and let $k\geq2$ divide $h$. Then for every $n\geq1$,

$$
\boxed{
c_h(kn)=c_{h/k}(n).
}
$$

**Proof.** Write $h=kh'$. Complete multiplicativity gives

$$
\begin{aligned}
c_h(kn)
&=\lambda(kn)\lambda(kn+h)\\
&=\lambda(k)\lambda(n)\cdot\lambda(k)\lambda(n+h')\\
&=\lambda(k)^2\lambda(n)\lambda(n+h')\\
&=\lambda(n)\lambda(n+h')
=c_{h/k}(n),
\end{aligned}
$$

where $\lambda(k)^2=1$ because $\lambda(k)\in\{-1,1\}$. $\square$

This is a pointwise corollary of complete multiplicativity. The same idea is implicit in the gcd partition of Section 13.2, but it was not stated there as an identity on individual correlation terms.

### 26.2 Consequence for fixed shells

For $\rho>1$, define the fixed-width shell at shift $h$ by

$$
W^{(h)}_\rho(X)
=
\sum_{X/\rho<n\leq X}\frac{c_h(n)}n,
\qquad X\geq1.
$$

**Corollary.** If $k\mid h$ then the indices divisible by $k$ contribute exactly

$$
\boxed{
\sum_{\substack{X/\rho<n\leq X\\ k\mid n}}
\frac{c_h(n)}n
=
\frac1k\,
W^{(h/k)}_\rho\left(\frac Xk\right).
}
$$

**Proof.** Put $n=km$. The condition $X/\rho<km\leq X$ is equivalent to $X/(k\rho)<m\leq X/k$, and by Lemma 2, $c_h(km)=c_{h/k}(m)$. Hence

$$
\begin{aligned}
\sum_{\substack{X/\rho<n\leq X\\ k\mid n}}\frac{c_h(n)}n
&=
\frac1k\sum_{X/(k\rho)<m\leq X/k}\frac{c_{h/k}(m)}m
=
\frac1k\,W^{(h/k)}_\rho\left(\frac Xk\right).
\end{aligned}
$$

$\square$

For example, when $h$ is even, the even part of $W^{(h)}_2(X)$ is exactly $\frac12 W^{(h/2)}_2(X/2)$. Iterating removes factors of 2 (and similarly factors of 3) from the shift, but only on the corresponding divisible-by-$k$ subsequence.

### 26.3 What this step does and does not accomplish

This is exact structural progress of the kind called for in Section 24 (step 1: an exact structural identity). It reshuffles part of one shell into a shell at a smaller shift and smaller scale. Two limitations are immediate:

1. **It is not cancellation.** Expressing a sub-sum as another shell does not bound it by $o(1)$; the problem is moved, not solved.
2. **The base case is untouched.** For $h=1$ there is no divisor $k\geq2$, so Lemma 2 gives no reduction at all. This is consistent with Section 13.5 ($R_1=S_1$ for $h=1$). Theorem 10 gives a one-sided bound at $h=1$, extended to odd shifts in Section 29; it does not prove cancellation.

Consequently, the two fixed shells at shift $1$ remain an unresolved special case:
$$
W^{(1)}_2(X)\to0,
\qquad
W^{(1)}_3(X)\to0.
$$

This is not a reduction of every shift to shift $1$. For $k\mid h$, the indices not divisible by $k$ remain untreated. In particular, proving the two shift-$1$ shells alone would not, through this argument, establish the shells for every $h$.

### 26.4 The remaining core estimate, stated with quantifiers

By Theorem 9 (Sections 19.2–19.4), applied with $r=2$ and $s=3$ — whose logarithmic ratio is irrational, since $\log2/\log3=p/q$ would imply $2^q=3^p$, contradicting unique prime factorization — for every fixed $h\geq1$,

$$
\boxed{
T_h(N)=o(N)
\quad\Longleftrightarrow\quad
\begin{cases}
\displaystyle W^{(h)}_2(X)\longrightarrow0,\\[4pt]
\displaystyle W^{(h)}_3(X)\longrightarrow0,
\end{cases}
\qquad (X\to\infty\text{ through integers}).
}
$$

This is the boxed equivalence of Section 19.6. Neither convergence is proved in this paper; Tao's theorem (Section 16) supplies neither fixed-width limit (it requires $\omega(x)\to\infty$), and Proposition 4 shows that one width, or two commensurate widths, cannot substitute even alongside expanding-window cancellation.

With quantifiers made explicit, Chowla for shift $h$ holds iff for every $\varepsilon>0$ there is $X_0$ such that for every integer $X\geq X_0$,

$$
\left|W^{(h)}_2(X)\right|<\varepsilon
\quad\text{and}\quad
\left|W^{(h)}_3(X)\right|<\varepsilon.
$$

This is a uniform-in-all-large-$X$ requirement on two fixed-width logarithmic shells.

### 26.6 Status

**Proved in this step:** Lemma 2 (pointwise scaling) and its Corollary (shell-subsequence identity), both exact consequences of complete multiplicativity.

**Still open:** the two fixed-shell estimates $W^{(h)}_2(X)\to0$ and $W^{(h)}_3(X)\to0$, equivalently $T_h(N)=o(N)$, equivalently $B_{\mathcal P_N,h}(N)=o(N\sigma_N)$ (Section 21.3). No ordinary Chowla conclusion follows from the structural work so far. Sections 21–22 show that any proof must use arithmetic information uniform in a growing prime cutoff and beyond any fixed finite list of prime values; the scaling identity above does not supply such information.

## 27. The prime-divisor estimate $B_{\mathcal P_N,h}(N)=o(N\sigma_N)$: exact reduction and barrier

This section works purely theoretically through the remaining estimate identified in Section 21.3. It records an equivalence and sufficient off-diagonal conditions, without proving the missing cancellation. The corrected Sections 27.4–27.5 distinguish a loss in one particular Cauchy–Schwarz estimate from a necessary obstruction. Section 28 gives a different estimate that avoids correlations between distinct prime blocks.

### 27.1 Exact equivalence to Chowla

Recall from Theorem 11 (Section 21.3) that for every finite set $\mathcal P$ of primes $\le N$,

$$
\left|C_h(N)+\frac{B_{\mathcal P,h}(N)}{N\sigma}\right|
\le\sqrt{\frac{1+2k/N}{\sigma}},
\qquad
k=\#\mathcal P,\quad \sigma=\sum_{p\in\mathcal P}\frac1p.
$$

With $\mathcal P_N=\{p\text{ prime}:p\le N^{1/4}\}$, one has $k_N\le N^{1/4}$ and $\sigma_N\to\infty$ by the elementary divergence of $\sum_p1/p$ (Section 21.3). Hence

$$
\sqrt{\frac{1+2k_N/N}{\sigma_N}}
=\sqrt{\frac{1+2N^{-3/4}}{\sigma_N}}
=o(1).
$$

Therefore, for each fixed $h\ge1$,

$$
\boxed{
C_h(N)\to0
\quad\Longleftrightarrow\quad
B_{\mathcal P_N,h}(N)=o(N\sigma_N).
}
$$

This is an equivalence: proving $B_{\mathcal P_N,h}(N)=o(N\sigma_N)$ is exactly equivalent to proving the two-point Chowla assertion for shift $h$.

### 27.2 Reduction of $B$ to its $p\nmid h$ part

Split $\mathcal P_N$ according to whether $p\mid h$:

$$
B_{\mathcal P_N,h}(N)=B_{\mathrm{div}}(N)+B_{\mathrm{ndiv}}(N),
$$

where $B_{\mathrm{div}}$ sums over $p\mid h$ and $B_{\mathrm{ndiv}}$ over $p\nmid h$.

**Lemma 3.** If $p\mid h$, write $h=ph'$. Then for every $X\ge1$,

$$
\sum_{m\le X}\lambda(m)\lambda(pm+h)
=
-\sum_{m\le X}\lambda(m)\lambda(m+h')
=
-T_{h'}(X).
$$

**Proof.** $pm+h=p(m+h')$, so by complete multiplicativity,
$\lambda(pm+h)=\lambda(p)\lambda(m+h')=-\lambda(m+h')$. $\square$

Since $h$ is fixed, the set $\{p:p\mid h\}$ is finite, and

$$
|B_{\mathrm{div}}(N)|
\le
\sum_{p\mid h}\left|\sum_{m\le N/p}\lambda(m)\lambda(pm+h)\right|
\le
\sum_{p\mid h}\frac{N}{p}
=
O_h(N).
$$

Because $\sigma_N\to\infty$,

$$
|B_{\mathrm{div}}(N)|=O_h(N)=o(N\sigma_N).
$$

Hence

$$
\boxed{
B_{\mathcal P_N,h}(N)=o(N\sigma_N)
\quad\Longleftrightarrow\quad
B_{\mathrm{ndiv}}(N)=o(N\sigma_N).
}
$$

For $h=1$, every prime satisfies $p\nmid h$, so $B_{\mathrm{div}}=0$ and the full problem is already present at shift one.

### 27.3 Cauchy–Schwarz reduction to off-diagonal correlations

Define, for $m\le N$,

$$
U(m)=\sum_{\substack{p\in\mathcal P_N\\p\nmid h\\p\le N/m}}\lambda(pm+h),
\qquad
B_{\mathrm{ndiv}}(N)=\sum_{m\le N}\lambda(m)U(m).
$$

By Cauchy–Schwarz,

$$
|B_{\mathrm{ndiv}}(N)|^2
\le
N\sum_{m\le N}|U(m)|^2.
$$

Expand the square:

$$
\sum_{m\le N}|U(m)|^2
=
\sum_{\substack{p,q\in\mathcal P_N\\p,q\nmid h}}
\sum_{m\le N/\max(p,q)}
\lambda(pm+h)\lambda(qm+h).
$$

**Diagonal ($p=q$):** $\lambda(pm+h)^2=1$, so the inner sum is $\lfloor N/p\rfloor$. Total:

$$
D_N=\sum_{\substack{p\in\mathcal P_N\\p\nmid h}}\left\lfloor\frac Np\right\rfloor
=N\sigma_N^*+O(k_N),
\qquad
\sigma_N^*=\sum_{\substack{p\in\mathcal P_N\\p\nmid h}}\frac1p.
$$

Here $\sigma_N^*=\sigma_N-\sum_{p\in\mathcal P_N,\,p\mid h}1/p$. Omitting this finite prime-divisor sum would give an incorrect $O(k_N)$ error when $h>1$. For the upper bound below, the exact inequality $D_N\leq N\sigma_N$ suffices.

**Off-diagonal ($p<q$):** the inner sum is over $m\le N/q$:

$$
R_{p,q,h}(X)
=
\sum_{m\le X}\lambda(pm+h)\lambda(qm+h),
\qquad
\text{contribution }2\sum_{\substack{p,q\in\mathcal P_N\\p<q\\p,q\nmid h}}
R_{p,q,h}(N/q).
$$

Thus the exact expansion is

$$
\sum_{m\le N}|U(m)|^2
=D_N
+
2\sum_{\substack{p,q\in\mathcal P_N\\p<q\\p,q\nmid h}}
R_{p,q,h}(N/q).
$$

Dividing the CS bound by $N^2\sigma_N^2$:

$$
\left|\frac{B_{\mathrm{ndiv}}(N)}{N\sigma_N}\right|
\le
\sqrt{
\frac{1}{\sigma_N}
+
\frac{2}{N\sigma_N^2}
\sum_{\substack{p,q\in\mathcal P_N\\p<q\\p,q\nmid h}}
R_{p,q,h}(N/q)
}.
$$

The displayed radicand is nonnegative because $N\sigma_N\geq D_N$ and $D_N$ plus the signed off-diagonal contribution is a squared norm. Since $\sigma_N\to\infty$, its diagonal term tends to zero. Therefore:

**Proposition.** If the signed off-diagonal sum satisfies

$$
\sum_{\substack{p,q\in\mathcal P_N\\p<q\\p,q\nmid h}}
R_{p,q,h}(N/q)
=
o(N\sigma_N^2),
$$

then $B_{\mathrm{ndiv}}(N)=o(N\sigma_N)$, hence Chowla holds for shift $h$.

### 27.4 What the pair-counting loss does and does not imply

For distinct primes $p,q\nmid h$,

$$
R_{p,q,h}(X)
=
\sum_{m\le X}\lambda((pm+h)(qm+h))
$$

is a correlation of $\lambda$ along values of the quadratic polynomial $(pm+h)(qm+h)$, whose discriminant is $h^2(p-q)^2$. This paper does not establish $R_{p,q,h}(X)=o(X)$ for the pairs needed below. No assertion about the full current literature is required for this proof audit.

Two distinct issues must be separated.

First, a qualitative estimate for each fixed pair cannot automatically be summed over pairs growing with $N$: the thresholds may depend on the pair. Nevertheless, estimates for **all fixed distinct pairs would suffice**, by fixing the prime set first, letting $N\to\infty$, and only then enlarging that set. Section 21.4 already proves this implication. No uniform rate in the prime coefficients is required in that order of limits.

Second, a sufficiently strong uniform estimate also suffices even in the original growing-cutoff argument. To see this without any prime-counting asymptotic, set $Y=N^{1/4}$ and

$$
\Xi(Y)=\sum_{\substack{p<q\leq Y\\p,q\text{ prime}}}\frac1q.
$$

There are fewer than $q$ possible primes $p<q$, and at most $Y$ possible primes $q$, so $\Xi(Y)\leq Y$. If hypothetically

$$
|R_{p,q,h}(N/q)|\leq\varepsilon_N N/q
$$

for every relevant pair, then

$$
\sum_{p<q}|R_{p,q,h}(N/q)|
\leq\varepsilon_N N\Xi(Y).
$$

Thus $\varepsilon_N\Xi(Y)=o(\sigma_N^2)$ is sufficient. For example, the hypothetical uniform saving $\varepsilon_N=N^{-1/3}$ would give an upper bound $N^{11/12}=o(N)$ for the entire absolute sum. This illustrates sufficiency; that saving has not been proved.

The earlier assertion that individual bounds could never suffice, regardless of strength, was false. Pair counting identifies a loss in this particular estimate, not a necessity for cancellation between different pairs. Section 28 removes the polynomial pair-counting loss by applying Cauchy–Schwarz separately within dyadic prime blocks.

### 27.5 One sufficient global condition

The global Cauchy–Schwarz argument is closed by the sufficient condition

$$
\boxed{
\sum_{\substack{p,q\in\mathcal P_N\\p<q\\p,q\nmid h}}
R_{p,q,h}(N/q)
=
o(N\sigma_N^2).
}
$$

This is weaker than the corresponding absolute off-diagonal bound from Proposition 6, but it is still unproved. It is sufficient, not proved necessary for Chowla: Cauchy–Schwarz need not be reversible. It concerns the collective behavior of correlations

$$
\sum_{m\le X}\lambda(pm+h)\lambda(qm+h)
$$

across prime pairs $p<q\le N^{1/4}$. It could follow either from sufficiently strong individual bounds or from cancellation in the signed aggregate. Section 28 supplies another sufficient condition involving only pairs within the same prime block.

### 27.6 Equivalent formulation via fixed shells

By Theorem 9 (Section 19), Chowla for shift $h$ is equivalently

$$
W^{(h)}_2(X)\to0
\quad\text{and}\quad
W^{(h)}_3(X)\to0,
$$

where $W^{(h)}_\rho(X)=\sum_{X/\rho<n\le X}c_h(n)/n$. This is a different decomposition of the same problem. The prime-divisor route (Sections 21, 27) and the shell route (Sections 19, 26) are two equivalent formulations of the same open estimate; neither is known to be easier.

### 27.7 Barrier summary

The following approaches do **not** suffice, by the results in Sections 11, 16, 18, 21, and 22:

- **RH/GRH one-point bounds:** control $\sum_{n\le x}\lambda(n)$, not correlations at two shifted arguments. Direct Abel summation yields $O(N^{3/2+\varepsilon})$, worse than trivial (Section 11.2).
- **Matching $\lambda$ at finitely many primes + one-point cancellation:** Section 22 constructs comparison functions satisfying these properties with nonzero two-point correlation.
- **Tao's logarithmic theorem as used here:** controls expanding logarithmic windows ($\omega(x)\to\infty$), not the ordinary affine-correlation sums needed above. Its general formulation does cover suitable affine forms with logarithmic weights; the missing issue is the ordinary averaging required here.
- **One width, or two commensurate widths:** Proposition 4 gives counterexamples where these hold but ordinary averages fail.

For each fixed $h$, the estimate $B_{\mathcal P_N,h}(N)=o(N\sigma_N)$ remains equivalent to the two-point assertion for that shift and is unproved here. Proving it for every positive shift would establish this paper's full two-point target, not the higher-order Chowla conjectures.

---

## 28. Removing the global pair-counting loss

This section proves a different finite estimate for the prime-divisor route. Its conclusion is conditional only when it is used to infer cancellation: the inequality itself is unconditional. No estimate for a Liouville affine correlation is assumed in its proof.

The method belongs to the framework of the Kátai–Bourgain–Sarnak–Ziegler criterion; see, for example, Theorem 2 and Section 2 of [Bourgain, Sarnak, and Ziegler, *Disjointness of Möbius from horocycle flows*](https://publications.ias.edu/sites/default/files/disjointness%20b-s-z%20oct.pdf). The proof below is supplied directly from Theorem 11. No novelty is claimed for the general method, and no external ordinary-correlation result is used.

### 28.1 Definitions, toy case, and proof architecture

Fix $h,N\geq1$ and a nonempty finite prime set $\mathcal P\subseteq[2,N]$. One may exclude primes dividing $h$; Theorem 11 remains valid for that prime set without an additional error. Retain

$$
k=\#\mathcal P,\qquad \sigma=\sum_{p\in\mathcal P}\frac1p.
$$

For integers $j\geq1$, define

$$
a_j=2^j,\qquad
\mathcal P_j=\mathcal P\cap[a_j,2a_j),\qquad
k_j=\#\mathcal P_j,\qquad
\sigma_j=\sum_{p\in\mathcal P_j}\frac1p.
$$

All sums over blocks below are finite, with empty blocks contributing zero. Use the raw-cutoff notation of Section 27,

$$
R_{p,q,h}(X)=\sum_{m\leq X}\lambda(pm+h)\lambda(qm+h).
$$

Thus $R_{p,q,h}(N/q)$ here is the quantity denoted $R_{p,q,h}(N)$ in Section 21.4. Define

$$
E_j(N)=\sum_{\substack{p<q\\p,q\in\mathcal P_j}}
|R_{p,q,h}(N/q)|,
\qquad
e_j(N)=\frac{2a_j E_j(N)}{Nk_j^2}\quad(k_j>0),
$$

and put $e_j(N)=0$ for an empty block. Finally set

$$
\eta_{\mathcal P,h}(N)
=\frac1\sigma\sum_j\sigma_j e_j(N).
$$

These normalizations give $0\leq e_j(N)\leq1$ and $0\leq\eta_{\mathcal P,h}(N)\leq1$. Indeed, each pair contributes at most $N/q\leq N/a_j$, so

$$
E_j(N)\leq\frac{N}{a_j}\frac{k_j(k_j-1)}2.
$$

For a concrete example, take $h=1$, $N\geq7$, and $\mathcal P=\{2,3,5,7\}$. There are two blocks, $\{2,3\}$ and $\{5,7\}$, with $\sigma=247/210$. The new estimate uses only $R_{2,3,1}(N/3)$ and $R_{5,7,1}(N/7)$. It uses none of the four pairs crossing between these two blocks. This example checks the decomposition; it does not assert either within-block sum is small.

The proof has four steps:

1. Keep the divisor-replacement estimate of Theorem 11.
2. Split $B_{\mathcal P,h}(N)$ by dyadic prime blocks before squaring.
3. Apply Cauchy–Schwarz on the actual support $m\leq N/a_j$ of each block.
4. Sum the resulting bounds; the diagonal terms have a bounded total after division by $N$, and the off-diagonal terms are controlled by $\eta$.

### 28.2 A finite bound with only within-block correlations

**Theorem 13.** With the definitions above,

$$
\boxed{
|C_h(N)|
\leq
\sqrt{\frac{1+2k/N}{\sigma}}
+\frac{1+\sqrt2}{\sigma}
+2\sqrt{\eta_{\mathcal P,h}(N)}.
}
$$

**Proof.** Write

$$
B_{\mathcal P,h}(N)=\sum_j B_j(N),\qquad
B_j(N)=\sum_{p\in\mathcal P_j}\sum_{m\leq N/p}
\lambda(m)\lambda(pm+h).
$$

For a nonempty block, put

$$
U_j(m)=\sum_{\substack{p\in\mathcal P_j\\pm\leq N}}\lambda(pm+h).
$$

Then $U_j(m)=0$ when $m>N/a_j$, and Cauchy–Schwarz gives

$$
\begin{aligned}
|B_j(N)|^2
&\leq\left\lfloor\frac N{a_j}\right\rfloor
\sum_{m\leq N/a_j}|U_j(m)|^2\\
&\leq\frac N{a_j}
\left(\sum_{p\in\mathcal P_j}\left\lfloor\frac Np\right\rfloor
+2E_j(N)\right)\\
&\leq\frac{N^2k_j}{a_j^2}+\frac{2N E_j(N)}{a_j}.
\end{aligned}
$$

The middle line expands the square only within this block. Using $\sqrt{x+y}\leq\sqrt x+\sqrt y$ for nonnegative $x,y$ and the definition of $e_j$ yields

$$
\frac{|B_j(N)|}{N}
\leq\frac{\sqrt{k_j}}{a_j}
+\frac{k_j}{a_j}\sqrt{e_j(N)}.
$$

There are $a_j$ integers in $[a_j,2a_j)$, so $k_j\leq a_j$ and

$$
\sum_j\frac{\sqrt{k_j}}{a_j}
\leq\sum_{j=1}^{\infty}2^{-j/2}
=1+\sqrt2.
$$

Also $\sigma_j\geq k_j/(2a_j)$. The triangle inequality over blocks therefore gives

$$
\frac{|B_{\mathcal P,h}(N)|}{N\sigma}
\leq\frac{1+\sqrt2}{\sigma}
+\frac2\sigma\sum_j\sigma_j\sqrt{e_j(N)}.
$$

A second application of Cauchy–Schwarz, now to this finite sum with weights $\sigma_j$, gives

$$
\left(\sum_j\sigma_j\sqrt{e_j(N)}\right)^2
\leq\left(\sum_j\sigma_j\right)
\left(\sum_j\sigma_j e_j(N)\right)
=\sigma^2\eta_{\mathcal P,h}(N).
$$

Combine these inequalities with Theorem 11. $\square$

The improvement is in the scale of the sufficient input. If

$$
|R_{p,q,h}(N/q)|\leq\varepsilon_N N/q
$$

for all pairs within each block, then $e_j(N)\leq\varepsilon_N$ by the same counting bound used above. Theorem 13 gives

$$
|C_h(N)|\leq
\sqrt{\frac{1+2k/N}{\sigma}}
+\frac{1+\sqrt2}{\sigma}+2\sqrt{\varepsilon_N}.
$$

There is no power of $N$ multiplying $\varepsilon_N$. With $k/N\to0$ and $\sigma\to\infty$, any uniform saving $\varepsilon_N\to0$ on these within-block pairs would suffice. This saving is not proved here. The averaged condition $\eta\to0$ is enough and does not require such a bound for every pair.

### 28.3 A precise remaining target and its order of limits

For the growing prime set

$$
\mathcal P_N^*=\{p\leq N^{1/4}:p\text{ prime},\ p\nmid h\},
$$

write $\sigma_N^*=\sum_{p\in\mathcal P_N^*}1/p$ and $k_N^*=\#\mathcal P_N^*$. For each fixed $h$, these sets are eventually nonempty, $\sigma_N^*\to\infty$, and $k_N^*/N\to0$. Theorem 13 therefore proves the sufficient implication

$$
\boxed{
\eta_{\mathcal P_N^*,h}(N)\longrightarrow0
\quad\Longrightarrow\quad C_h(N)\longrightarrow0.
}
$$

This is not asserted to be an equivalence. It removes all cross-block pairs and permits exceptional within-block pairs or blocks, provided their contribution to the displayed weighted mean tends to zero. No cancellation between signed pair sums is used in this version.

There is also a fixed-cutoff criterion that requires no rate uniform in a growing prime cutoff. Define the full blocks

$$
\mathcal Q_j=\{p:2^j\leq p<2^{j+1},\ p\text{ prime},\ p\nmid h\}.
$$

Let $e_j^{\mathrm{full}}(N)$ be the expression in Section 28.1 using the fixed set $\mathcal Q_j$, and put

$$
\overline e_j=\limsup_{N\to\infty}e_j^{\mathrm{full}}(N).
$$

**Corollary.** If $\overline e_j\to0$ as $j\to\infty$, then $C_h(N)\to0$.

**Proof.** For fixed $J$ sufficiently large that $\mathcal P^{(J)}=\bigcup_{j=1}^J\mathcal Q_j$ is nonempty, apply Theorem 13 for $N$ sufficiently large to contain this fixed set. Denote its reciprocal mass by $\sigma^{(J)}$ and that of $\mathcal Q_j$ by $\sigma_j$. Taking $N\to\infty$ first yields

$$
\limsup_{N\to\infty}|C_h(N)|
\leq\frac1{\sqrt{\sigma^{(J)}}}
+\frac{1+\sqrt2}{\sigma^{(J)}}
+2\sqrt{\frac1{\sigma^{(J)}}\sum_{j\leq J}\sigma_j\overline e_j}.
$$

The finite-sum inequality for limit superior is valid because $J$ is fixed. Now $\sigma^{(J)}\to\infty$. Given $\varepsilon>0$, fix $j_0$ such that $\overline e_j\leq\varepsilon$ for $j\geq j_0$. The contribution from $j<j_0$, divided by $\sigma^{(J)}$, tends to zero; the remaining contribution is at most $\varepsilon$. Let $J\to\infty$ and then $\varepsilon\downarrow0$. $\square$

In particular, the still-unproved estimates $R_{p,q,h}(X)=o(X)$ for every fixed pair lying in one common dyadic block would imply the corollary's hypothesis. Pairs in different blocks need not be estimated at all. The corollary also allows nonzero correlation limits for fixed pairs: it only asks that the normalized block means become small as the block moves out.

### 28.4 Testing the new input against every finite-prime comparison function

The sufficient condition should not be mistaken for a consequence of one-point cancellation. We check this directly for all the comparison functions $f_z$ of Section 22.

Fix $z\geq3$. Retain $\mathcal R_z$, $Q_z$, and the periodic truncation $F_K$ from Theorem 12. Choose a fixed integer $K\geq1$ such that

$$
\sum_{r\in\mathcal R_z}r^{-K}\leq\frac14,
\qquad M=Q_z^K,\qquad t=\#\mathcal R_z.
$$

This is possible because $\mathcal R_z$ is finite. If primes $p,q$ do not divide $M$ and satisfy $p\equiv q\pmod M$, periodicity gives

$$
F_K(pm+h)=F_K(qm+h)\qquad(m\geq1).
$$

Outside the residues where some $r^K\mid pm+h$, both values equal their respective $f_z$-values, so their product is $+1$. For each $r$, the exceptional condition specifies exactly one residue class of $m$ modulo $r^K$, because $p$ is invertible modulo $r^K$. Consequently, with

$$
R^{(f_z)}_{p,q,h}(X)=\sum_{m\leq X}f_z(pm+h)f_z(qm+h),
$$

we have the finite bound

$$
\begin{aligned}
R^{(f_z)}_{p,q,h}(X)
&\geq\lfloor X\rfloor
-2\sum_{r\in\mathcal R_z}\left(\frac X{r^K}+1\right)\\
&\geq\frac X2-(2t+1).
\end{aligned}
$$

The constants depend on the fixed comparison function and truncation, not on $p,q$.

Consider a full block $\mathcal Q_j$ lying above every prime dividing $M$, and put $k_j=\#\mathcal Q_j$. If $b_u$ counts its primes in residue class $u\pmod M$, then

$$
\#\{p<q\text{ in }\mathcal Q_j:p\equiv q\pmod M\}
=\frac12\left(\sum_{u=0}^{M-1}b_u^2-k_j\right)
\geq\frac12\left(\frac{k_j^2}{M}-k_j\right).
$$

Only finite Cauchy–Schwarz is used here; no equidistribution of primes in residue classes is assumed. For these pairs, $q<2a_j$ and the preceding bound at $X=N/q$ gives

$$
|R^{(f_z)}_{p,q,h}(N/q)|\geq\frac{N}{4a_j}-(2t+1).
$$

Define $e_j^{(f_z)}(N)$ as in Section 28.1, replacing $\lambda$ by $f_z$ in the affine correlations. For every such fixed block with $k_j>0$,

$$
\liminf_{N\to\infty}e_j^{(f_z)}(N)
\geq\frac1{4M}-\frac1{4k_j}.
$$

Thus blocks with $k_j\geq2M$ have limit inferior at least $1/(8M)$. The reciprocal prime mass of all remaining blocks is finite, since

$$
\sum_{j:k_j<2M}\sigma_j
\leq\sum_{j\geq1}\frac{2M}{2^j}<\infty.
$$

Because the total reciprocal prime mass diverges, the blocks with $k_j\geq2M$ carry all but a bounded amount of that mass as $J\to\infty$. In particular,

$$
\liminf_{J\to\infty}\liminf_{N\to\infty}
\frac1{\sigma^{(J)}}\sum_{j\leq J}\sigma_j e_j^{(f_z)}(N)
\geq\frac1{8M}>0.
$$

The growing-cutoff version fails for these functions as well. The same finite estimates, before taking limits, give for every block above the fixed exceptional primes with $k_j\geq2M$,

$$
e_j^{(f_z)}(N)\geq\frac1{8M}-\frac{(2t+1)a_j}{N}.
$$

This remains valid for a last block truncated at $N^{1/4}$. For all blocks of $\mathcal P_N^*$, $a_j\leq N^{1/4}$, so the error is at most $(2t+1)N^{-3/4}$. Blocks with fewer than $2M$ primes and blocks below the fixed exceptional primes have bounded total reciprocal mass. Hence, writing $\eta^{(f_z)}$ for the same weighted mean formed from the comparison correlations,

$$
\liminf_{N\to\infty}\eta^{(f_z)}_{\mathcal P_N^*,h}(N)
\geq\frac1{8M}>0.
$$

This proves a concrete obstruction to both block criteria for each $f_z$, despite its polylogarithmic one-point sums. It is a test of the proposed affine-cancellation input; it does not apply Theorem 13's Liouville prime-sign identity to $f_z$ outside the primes where the signs agree. Since $M$ depends on $z$, the displayed positive lower bound is not uniform in $z$.

### 28.5 What remains unproved

Theorem 13 improves the reduction, but supplies no estimate forcing $\eta$ to zero for Liouville. The open task is now concrete: bound the normalized mean of the absolute affine correlations within prime blocks, either in the growing-cutoff formulation or in the stated iterated-limit formulation. Smallness for each fixed block, smallness for large block means, and a rate uniform over growing blocks are different hypotheses; none may be silently substituted for another.

Section 28.4 shows why periodic finite-prime comparison functions fail the new input. It does not show that Liouville satisfies it merely because those functions fail. The missing arithmetic cancellation remains missing.

---

## 29. An unconditional lower bound for every odd shift

The next result extends the actual one-sided estimate of Theorem 10, independently of the unresolved block criterion. It uses only complete multiplicativity and sign values, not a one-point bound, logarithmic cancellation, or any conjectural estimate.

### 29.1 Identity, toy case, and the parity restriction

For every positive shift $h$, complete multiplicativity gives

$$
\begin{aligned}
c_h(2n)c_h(2n+h)
&=\lambda(2n)\lambda(2n+h)^2\lambda(2n+2h)\\
&=\lambda(2)^2\lambda(n)\lambda(n+h)=c_h(n).
\end{aligned}
$$

Therefore

$$
c_h(n)c_h(2n)c_h(2n+h)=1,
\qquad
c_h(n)+c_h(2n)+c_h(2n+h)\geq-1.
$$

The identity holds for even shifts too. Oddness is used only to make the two sets of children disjoint: $2n$ is even, whereas $2n+h$ is odd when $h$ is odd.

For example, at $h=3$, $N=19$, the four triples

$$
(5,10,13),\quad(6,12,15),\quad(7,14,17),\quad(8,16,19)
$$

are disjoint. They leave the recursive prefix $\{1,2,3,4\}$ and the three other indices $9,11,18$. The latter are boundary losses, whose number stays bounded by a constant depending on $h$ at each stage.

For even $h$ the same packing is invalid. For instance, at $h=2$, the children of parents $3$ and $4$ are $(6,8)$ and $(8,10)$; the repeated index $8$ prevents adding the triple inequalities as if they were disjoint.

The proof repeats the following steps: pack triples in the upper part of the current interval, retain a prefix at most one quarter as long, count at most $h+1$ unused indices, and iterate. Each selected triple contains a positive correlation term.

### 29.2 Finite-cutoff theorem

**Theorem 14.** Let $h\geq1$ be odd and $N\geq1$ an integer. Set

$$
L_N=1+\lfloor\log_4N\rfloor.
$$

Then

$$
\boxed{
P_h(N)\geq\frac N3-\frac{h+1}{3}L_N,
\qquad
T_h(N)\geq-\frac N3-\frac{2(h+1)}3L_N.
}
$$

Consequently, for every fixed odd $h$,

$$
\boxed{\liminf_{N\to\infty}C_h(N)\geq-\frac13.}
$$

**Proof.** At a stage with current cutoff $M\geq h+2$, put

$$
k=\left\lfloor\frac{M-h}{2}\right\rfloor,
\qquad j=\lfloor k/2\rfloor.
$$

Select the triples $(n,2n,2n+h)$ for all integers $j<n\leq k$, and continue recursively on $\{1,\ldots,j\}$.

The parents lie in $(j,k]$. Both children exceed $k$, because $2n\geq2j+2>k$. Both lie at most $M$, because $2n+h\leq2k+h\leq M$. Different parents have distinct even children and distinct odd children, and an even child cannot equal an odd child. Thus all selected triples are disjoint. Every selected index exceeds $j$, so different recursive stages are disjoint as well.

Write $M-h=2k+s$ with $s\in\{0,1\}$, and $k=2j+e$ with $e\in\{0,1\}$. Apart from the recursive prefix, the unused count at this stage is exactly

$$
r_M=M-j-3(k-j)=M-3k+2j=h+s-e.
$$

In particular $0\leq r_M\leq h+1$. Also

$$
j\leq\frac{M-h}{4}\leq\frac M4.
$$

When the remaining cutoff is at most $h+1$, stop and leave those at most $h+1$ indices unused. Every nonempty stage reduces the next cutoff by at least a factor of four, so there are at most $L_N$ nonempty stages, including a terminal one when present. The total unused count $U$ therefore satisfies

$$
U\leq(h+1)L_N.
$$

If $K$ triples were selected, then $3K=N-U$. Each selected triple has product $+1$ and consists of three signs, so it contains at least one $+1$. Disjointness gives

$$
P_h(N)\geq K=\frac{N-U}{3}
\geq\frac N3-\frac{h+1}{3}L_N.
$$

Finally $T_h(N)=2P_h(N)-N$, proving the second inequality. For fixed $h$, $(h+1)L_N/N\to0$, which proves the limit-inferior bound. $\square$

At $h=1$ this reproduces Theorem 10, including its constants. The same proof holds for $c_h(n)=f(n)f(n+h)$ for any completely multiplicative $f:\mathbb N\to\{-1,1\}$: it only uses $f(2)^2=1$. It therefore cannot establish Liouville-specific cancellation on its own.

Combined with the separate logarithmic theorem from Section 16, this gives

$$
0\in\mathcal K_h\subseteq[-1/3,1]
\qquad\text{for every fixed odd }h.
$$

Only the containment of zero uses that external logarithmic theorem. The finite bound is also uniform over choices of odd $h=h(N)$ satisfying $h(N)\log(2N)=o(N)$, in the sense that it gives $C_{h(N)}(N)\geq-1/3-o(1)$. No zero-cluster assertion or cancellation for a growing shift follows from the fixed-shift logarithmic theorem.

### 29.3 Assumptions and claim audit for this step

| Premise | Used where | Limitation |
|---|---|---|
| Complete multiplicativity and $\lambda(p)=-1$ on the selected primes | Theorem 11, used in Theorem 13 | Required for the stated bilinear rewrite; one-point cancellation is unused. |
| Prime blocks lie in $[2^j,2^{j+1})$ | Theorem 13: support $m\leq N/2^j$ and $k_j/2^j\leq2\sigma_j$ | A comparable fixed-ratio partition would change constants. |
| $\sigma\to\infty$, $k/N\to0$ | Growing-cutoff implication in Section 28.3 | Verified for $\mathcal P_N^*$ with fixed $h$. |
| $\eta\to0$, or the stated fixed-block limit hypothesis | Section 28.3: inference of Chowla | Unproved for Liouville; no independence assumption replaces it. |
| Fixed $z$ and fixed truncation $K$ | Section 28.4: periodic comparison and order of limits | The obstruction constant depends on $z,K$. |
| Complete multiplicativity and sign values | Theorem 14: triple product | No specified prime signs or one-point estimates needed. |
| Odd $h$ | Theorem 14: disjoint even and odd children | Even shifts can have colliding children. |
| Fixed $h$, or $h\log(2N)=o(N)$ | Theorem 14: vanishing normalized boundary error | The finite inequality itself holds for every odd $h,N$. |

| Claim | Evidence | Status |
|---|---|---|
| Individual pair estimates can suffice with the correct order of limits | Sections 21.4, 27.4, 28.3 | Proved implication; arithmetic premise unproved here |
| The global pair-counting loss can be avoided using only within-block pairs | Theorem 13 | Proved finite inequality |
| The normalized within-block error tends to zero for Liouville | Section 28.3 | Gap |
| Every fixed finite-prime comparison function has persistent within-block affine correlations | Section 28.4 | Proved; no uniform constant in $z$ |
| $\liminf C_h(N)\geq-1/3$ for every fixed odd $h$ | Theorem 14 | Proved independently |
| The same packing proves the bound for even $h$ | Child-collision example in Section 29.1 | Invalid inference |
| The shift-$1$ shell problem alone settles every shift | Section 26.3 | Not established; complementary residue classes remain |
| Either fixed shell tends to zero, or ordinary Chowla follows unconditionally from this step | No such cancellation estimate supplied | Gap |

---

## 30. A direct attack on the weighted within-block error

This section continues the independent attempt to prove the estimate in Section 28.3. It proves an exact second-moment criterion, bounds the index diagonals and crossed-factor coincidences, and reduces the relevant prime coefficients to a range tending to infinity but smaller than every fixed power of $N$. None of these results proves the remaining cancellation. All arguments below are finite inequalities or elementary counting; no external correlation theorem is used.

### 30.1 The target and a counterexample check

Fix $h\geq1$ and use

$$
\mathcal P_N^*=\{p\leq N^{1/4}:p\text{ prime},\ p\nmid h\},
\qquad \sigma_N=\sum_{p\in\mathcal P_N^*}\frac1p.
$$

In this section $\sigma_N$ always denotes this restricted reciprocal mass. It tends to infinity for fixed $h$. For a nonempty dyadic block, retain the notation

$$
a_j=2^j,\quad
\mathcal P_j=\mathcal P_N^*\cap[a_j,2a_j),\quad
k_j=\#\mathcal P_j,\quad
\sigma_j=\sum_{p\in\mathcal P_j}\frac1p,
$$

and

$$
e_j=\frac{2a_j}{Nk_j^2}
\sum_{\substack{p<q\\p,q\in\mathcal P_j}}
\left|\sum_{m\leq N/q}\lambda(pm+h)\lambda(qm+h)\right|,
\qquad
\eta_N=\frac1{\sigma_N}\sum_j\sigma_j e_j.
$$

Empty blocks contribute zero throughout. The specific unproved target is $\eta_N\to0$.

Before trying to remove the absolute values, consider the diagnostic shift $h=0$, using all primes up to $N^{1/4}$ rather than the empty set defined by $p\nmid0$. Complete multiplicativity gives, for distinct primes $p,q$,

$$
\lambda(pm)\lambda(qm)=\lambda(p)\lambda(q)\lambda(m)^2=1.
$$

Thus $R_{p,q,0}(N/q)=\lfloor N/q\rfloor$. Since $q<2a_j$,

$$
e_j^{(0)}\geq
\left(1-\frac1{k_j}\right)\left(\frac12-\frac{a_j}{N}\right).
$$

For any dyadic prime selection,

$$
\sum_{j:k_j>0}\frac{\sigma_j}{k_j}
\leq\sum_{j\geq1}\frac1{2^j}=1.
$$

Consequently, if $\sigma_N^{(0)}$ is the reciprocal mass of all primes up to $N^{1/4}$,

$$
\eta_N^{(0)}\geq\frac12-\frac1{2\sigma_N^{(0)}}-N^{-3/4}.
$$

This rules out a proof of vanishing that uses only matrix size, bounded signs, or complete multiplicativity without using the nonzero shift. It does not give a counterexample at the required positive shift. The functions $f_z$ in Section 28.4 provide the separate positive-shift obstruction to substituting one-point cancellation for the needed input.

The proof architecture for the next step is:

1. Place the affine values in a finite matrix, retaining each column's cutoff.
2. Compare the mean absolute off-diagonal correlation to the squared matrix correlations in both directions.
3. Expand the second moment and count the index diagonals and crossed-factor coincidences.
4. Identify exactly what additional arithmetic estimate would force the residual sum to vanish.

### 30.2 An equivalent second-moment criterion

For each nonempty block, define a real matrix $V_j$, with rows $1\leq m\leq\lfloor N/a_j\rfloor$ and columns $p\in\mathcal P_j$, by

$$
V_j(m,p)=\mathbf1_{pm\leq N}\lambda(pm+h).
$$

Its Gram matrix $G_j=V_j^{\mathsf T}V_j$ has entries

$$
G_j(p,q)=\sum_{m\leq N/\max(p,q)}\lambda(pm+h)\lambda(qm+h).
$$

In particular, $G_j(p,p)=\lfloor N/p\rfloor$ and $|G_j(p,q)|\leq N/a_j$. Define

$$
q_j=\frac{a_j^2}{N^2k_j^2}
\sum_{p,q\in\mathcal P_j}G_j(p,q)^2,
\qquad
\mathcal Q_N=\frac1{\sigma_N}\sum_j\sigma_j q_j.
$$

The symbol $q_j$ denotes a normalized moment, not a prime. These moments lie in $[0,1]$ by the entrywise bound on $G_j$.

As a finite check, take $N=12$, the block $\{2,3\}$, and the diagnostic shift $h=0$. Then

$$
G=\begin{pmatrix}6&4\\4&4\end{pmatrix},
\qquad e=\frac13,\qquad
q=\frac{2^2}{12^2\,2^2}(6^2+4^2+4^2+4^2)=\frac7{12}.
$$

The diagonal is part of the moment and cannot be omitted at a finite cutoff.

**Theorem 15.** For every nonempty block,

$$
e_j^2\leq q_j\leq e_j+\frac1{k_j}.
$$

Consequently,

$$
\boxed{\eta_N^2\leq\mathcal Q_N\leq\eta_N+\frac1{\sigma_N}.}
$$

In particular, for fixed positive $h$,

$$
\boxed{\eta_N\to0\quad\Longleftrightarrow\quad\mathcal Q_N\to0.}
$$

**Proof.** Fix a block and abbreviate its parameters by $a,k,G,e,q$. Put $E=\sum_{p<r}|G(p,r)|$, using $r$ for the second prime to avoid confusing it with the moment $q$. If $k\geq2$, Cauchy–Schwarz gives

$$
E^2\leq\frac{k(k-1)}2\sum_{p<r}G(p,r)^2.
$$

Therefore

$$
e^2=\frac{4a^2 E^2}{N^2k^4}
\leq\frac{k-1}{k}\frac{a^2}{N^2k^2}
\sum_{p\ne r}G(p,r)^2\leq q.
$$

For $k=1$, $e=0$, so the same lower bound holds. The diagonal contribution to $q$ is at most $1/k$. Off the diagonal, $G(p,r)^2\leq(N/a)|G(p,r)|$, whence

$$
\frac{a^2}{N^2k^2}\sum_{p\ne r}G(p,r)^2
\leq\frac{2aE}{Nk^2}=e.
$$

This proves both block inequalities. Weighted Cauchy–Schwarz gives

$$
\eta_N^2\leq\frac1{\sigma_N}\sum_j\sigma_j e_j^2
\leq\mathcal Q_N.
$$

For the upper bound, sum $q_j\leq e_j+1/k_j$ and use $\sum_j\sigma_j/k_j\leq1$ from Section 30.1. Finally $\sigma_N\to\infty$, proving the equivalence. $\square$

This replaces the absolute-value target by a positive second moment without strengthening the asymptotic hypothesis. It does not prove that moment small.

### 30.3 The diagonal and crossed-factor terms vanish

Expanding the square gives the exact identity

$$
q_j=\frac{a_j^2}{N^2k_j^2}
\sum_{p,q\in\mathcal P_j}
\sum_{m,n\leq N/\max(p,q)}
\lambda(pm+h)\lambda(qm+h)
\lambda(pn+h)\lambda(qn+h).
$$

First separate the index diagonals $p=q$ or $m=n$. Every such term equals $+1$. The $p=q$ contribution is at most

$$
\frac{a_j^2}{N^2k_j^2}\sum_{p\in\mathcal P_j}\lfloor N/p\rfloor^2
\leq\frac1{k_j}.
$$

The $m=n$ contribution is at most

$$
\frac{a_j^2}{N^2k_j^2}
\sum_{p,q\in\mathcal P_j}\left\lfloor\frac N{\max(p,q)}\right\rfloor
\leq\frac{a_j}{N}.
$$

Their intersection must be counted only once; using their sum is a valid upper bound. If $F_j$ is the normalized sum with $p\ne q$ and $m\ne n$, then

$$
0\leq q_j-F_j\leq\frac1{k_j}+\frac{a_j}{N}.
$$

There are two further ways in which arguments of $\lambda$ can coincide: $pm=qn$ or $pn=qm$. These are not index diagonals, and their terms need not be positive. For distinct primes $p,q$, the first equation implies

$$
m=qr,\qquad n=pr
$$

for a positive integer $r$. The common cutoff $m,n\leq N/\max(p,q)$ then gives

$$
r\leq\frac{N}{\max(p,q)^2}\leq\frac{N}{a_j^2}.
$$

The second equation has the same bound. Summing over ordered prime pairs shows that deleting all these crossed-factor coincidences changes the normalized sum by at most

$$
\frac{a_j^2}{N^2k_j^2}\,2k_j^2\frac{N}{a_j^2}=\frac2N.
$$

Let $\widetilde F_j$ denote the resulting sum, so its indices satisfy

$$
p\ne q,\qquad m\ne n,\qquad pm\ne qn,\qquad pn\ne qm.
$$

These conditions make the four arguments $pm+h,qm+h,pn+h,qn+h$ pairwise distinct. Set

$$
\mathcal F_N=\frac1{\sigma_N}\sum_j\sigma_j\widetilde F_j.
$$

Since every block has $a_j\leq N^{1/4}$, the preceding bounds give the unconditional estimate

$$
\boxed{
|\mathcal Q_N-\mathcal F_N|
\leq\frac1{\sigma_N}+N^{-3/4}+\frac2N.
}
$$

Together with Theorem 15, this proves

$$
\boxed{
\eta_N\to0\quad\Longleftrightarrow\quad\mathcal F_N\to0.
}
$$

The sign of $\mathcal F_N$ is not prescribed, but it is bounded below by the negative of the displayed vanishing error, since $\mathcal Q_N\geq0$. Therefore an upper bound $\mathcal F_N\leq o(1)$ would also suffice.

The terms proved negligible are genuine sub-contributions of the target moment. The surviving four-factor sum has not been estimated by $o(1)$.

### 30.4 Removing the largest coefficient ranges with an explicit error

The upper cutoff $N^{1/4}$ need not be attacked all at once. We first prove an elementary prime-weight bound. For real $Y\geq2$, set $M=\lfloor Y\rfloor$. Since $\lfloor Y/p\rfloor\geq Y/(2p)$ for $p\leq Y$,

$$
\frac Y2\sum_{p\leq Y}\frac{\log p}{p}
\leq\sum_{p\leq Y}\lfloor Y/p\rfloor\log p
\leq\log(M!)\leq Y\log Y.
$$

The middle inequality follows by counting the prime factors of $M!$; its first-power contributions already contain the preceding sum. Consequently

$$
\sum_{Z\leq p\leq Y}\frac1p
\leq\frac{2\log Y}{\log Z}
\qquad(2\leq Z\leq Y).
$$

No prime number theorem or prime-counting asymptotic is used.

Now retain an arbitrary nonempty collection $I$ of whole dyadic blocks from $\mathcal P_N^*$. Write $\sigma_I=\sum_{j\in I}\sigma_j$ and $\eta_I=\sigma_I^{-1}\sum_{j\in I}\sigma_j e_j$. Because $0\leq e_j\leq1$,

$$
\boxed{|\eta_N-\eta_I|\leq\frac{\sigma_N-\sigma_I}{\sigma_N}.}
$$

Indeed, $\eta_N$ is the convex combination of the retained and discarded weighted means. Retaining whole blocks matters: it leaves the $k_j$ and the pair normalizations unchanged.

**Theorem 16.** For sufficiently large $N$, define dyadic endpoints

$$
W_N=2^{\left\lceil\sqrt{\sigma_N}/\log2\right\rceil},
\qquad
Z_N=2^{\left\lfloor\log N/(\sqrt{\sigma_N}\log2)\right\rfloor}.
$$

Retain precisely the blocks in $[W_N,Z_N)$, and let $\eta_N^{\mathrm{mid}}$ be their weighted mean, normalized by their own reciprocal mass. Then that mass tends to infinity, and

$$
\boxed{
|\eta_N-\eta_N^{\mathrm{mid}}|
\leq\frac2{\sqrt{\sigma_N}}+\frac{1+\log2}{\sigma_N}.
}
$$

In particular, $\eta_N\to0$ if and only if $\eta_N^{\mathrm{mid}}\to0$. Every retained prime satisfies

$$
\exp(\sqrt{\sigma_N})\leq p<N^{1/\sqrt{\sigma_N}},
$$

so the retained primes tend to infinity and are $N^{o(1)}$.

**Proof.** We have $\sigma_N\to\infty$ and the elementary upper bound $\sigma_N\leq1+\frac14\log N$. These imply, for sufficiently large $N$,

$$
2<W_N<Z_N\leq N^{1/4},
\qquad
\log Z_N\geq\frac{\log N}{2\sqrt{\sigma_N}}.
$$

The low primes have total reciprocal mass at most

$$
\sum_{p<W_N}\frac1p
\leq1+\log W_N
\leq1+\sqrt{\sigma_N}+\log2.
$$

The factorial bound with $Y=N^{1/4}$ gives

$$
\sum_{Z_N\leq p\leq N^{1/4}}\frac1p
\leq\frac{2\log(N^{1/4})}{\log Z_N}
\leq\sqrt{\sigma_N}.
$$

Deleting primes dividing $h$ can only decrease these upper bounds. Thus the discarded mass is at most $2\sqrt{\sigma_N}+1+\log2$, while the retained mass is $\sigma_N-O(\sqrt{\sigma_N})\to\infty$. Apply the whole-block comparison. The displayed bounds on retained primes follow directly from the definitions of $W_N,Z_N$. $\square$

This theorem makes the coefficient range smaller with a proved vanishing error. It still requires estimates uniform over the retained growing range. A separate qualitative estimate for each fixed pair does not supply that uniformity.

### 30.5 What failure of cancellation would force

The second moment also gives an exact finite obstruction in terms of coherent combinations of prime columns. Let $\|G_j\|_{\mathrm{op}}$ denote the largest eigenvalue of the positive semidefinite matrix $G_j$, and define

$$
\rho_j=\frac{a_j}{Nk_j}\|G_j\|_{\mathrm{op}},
\qquad
\overline\rho_N=\frac1{\sigma_N}\sum_j\sigma_j\rho_j.
$$

Since $\operatorname{tr}G_j=\sum_p\lfloor N/p\rfloor\leq Nk_j/a_j$, we have $0\leq\rho_j\leq1$. For nonnegative eigenvalues,

$$
\|G_j\|_{\mathrm{op}}^2
\leq\operatorname{tr}(G_j^2)
\leq\|G_j\|_{\mathrm{op}}\operatorname{tr}G_j.
$$

After normalization this gives $\rho_j^2\leq q_j\leq\rho_j$, and hence

$$
\overline\rho_N^2\leq\mathcal Q_N\leq\overline\rho_N.
$$

Thus $\eta_N\to0$, $\mathcal Q_N\to0$, and $\overline\rho_N\to0$ are equivalent for the specified prime sets.

More concretely, if $\eta_N\geq\varepsilon>0$, then Theorem 15 gives $\overline\rho_N\geq\varepsilon^2$. The blocks satisfying $\rho_j\geq\varepsilon^2/2$ must carry at least an $\varepsilon^2/2$ fraction of the total reciprocal mass: otherwise the mean of numbers in $[0,1]$ would be less than $\varepsilon^2$.

For each such block, the variational characterization of the largest eigenvalue gives real coefficients $(b_p)_{p\in\mathcal P_j}$, with $\sum_p b_p^2=1$, such that

$$
\boxed{
\sum_{m\leq N/a_j}
\left|\sum_{\substack{p\in\mathcal P_j\\pm\leq N}}
b_p\lambda(pm+h)\right|^2
\geq\frac{\varepsilon^2}{2}\frac{Nk_j}{a_j}.
}
$$

This is a proved consequence of failure of the target estimate. The coefficients may depend on $N,h$, and the block. No argument here shows that they are Dirichlet characters, periodic functions, or any other specified arithmetic structure. Excluding such arbitrary coherent combinations is an additional arithmetic problem, not a consequence of the spectral calculation.

### 30.6 Attempts that do not close the residual estimate

**Taking absolute values after the rectangle expansion.** Each term has modulus one and the number of terms is on the scale canceled by $a_j^2/(N^2k_j^2)$. This yields only an $O(1)$ bound. Distinctness of the four arguments does not establish independence of their Liouville signs.

**Replacing affine correlations by unrestricted shift correlations.** For $p<q$, complete multiplicativity gives the exact expression

$$
R_{p,q,h}(N/q)
=\sum_{\substack{ph<n\leq ph+pq\lfloor N/q\rfloor\\n\equiv ph\pmod{pq}}}
\lambda(n)\lambda\bigl(n+h(q-p)\bigr).
$$

To check it, put $n=pqm+ph=p(qm+h)$ and note that $n+h(q-p)=q(pm+h)$. The two prime signs multiply to $+1$. The residue restriction has modulus $pq$ and cannot be discarded. An estimate for an unrestricted interval sum does not by itself control a sum over one residue class; replacing this progression by a full interval leaves a gap.

**Treating the four-factor sum as a free average over shifts.** If

$$
A=(pm+h)(qn+h),\qquad B=(pn+h)(qm+h),
$$

then

$$
A-B=h(p-q)(m-n),
\qquad
\lambda(pm+h)\lambda(qm+h)\lambda(pn+h)\lambda(qn+h)
=\lambda(A)\lambda(B).
$$

Although the resulting shift varies, the base point $B$, the shift, and the multiplicities are coupled through the same four variables. This is not a full interval average over independent base points and shifts. No such replacement is justified here.

**Using nonzero shift only through the matrix dimensions.** The dimensions and elementary norm bounds are identical at $h=0$, where Section 30.1 proves a positive lower bound. A successful proof must add arithmetic information that distinguishes $h\ne0$ and excludes the positive-shift comparison functions of Section 28.4.

### 30.7 Status and assumptions

| Claim | Evidence | Status |
|---|---|---|
| $\eta_N\to0$ is equivalent to the squared-correlation moment tending to zero | Theorem 15 | Proved equivalence, not cancellation |
| Index diagonals contribute at most $\sigma_N^{-1}+N^{-3/4}$ | Section 30.3 | Proved vanishing bound |
| Crossed-factor coincidences cost at most $2/N$ | Section 30.3 | Proved vanishing bound using distinct prime coefficients |
| It suffices, and is equivalent for this error target, to control the residual signed four-factor sum | Section 30.3 | Proved equivalence; residual estimate unproved |
| Only the indicated growing $N^{o(1)}$ prime range need be retained | Theorem 16 | Proved, with explicit error |
| Persistent error forces coherent prime-column combinations on a positive fraction of reciprocal mass | Section 30.5 | Proved finite implication |
| Those coherent combinations have a classified arithmetic form | No inverse theorem supplied | Gap |
| $\mathcal F_N\to0$, hence $\eta_N\to0$, for positive fixed $h$ | No cancellation estimate supplied | Gap |

The matrix comparisons need only sign-valued entries and the stated cutoffs. The crossed-factor count additionally uses that distinct primes are coprime. The cutoff reduction uses only divergence of the reciprocal-prime sum, the factorial estimate, and retention of whole blocks. Fixed $h$ ensures that excluding its prime divisors removes only finitely many primes. None of these premises supplies the unresolved arithmetic cancellation.

---

## 25. Conclusion

The discrete-Iota formulation of the two-point Liouville correlation is

$$
\iota_d(c_h)
=
\lim_{N\to\infty}\frac1N
\sum_{n=1}^{N}\lambda(n)\lambda(n+h).
$$

The elementary structure of the finite averages is now explicit, including their boundedness, exact recurrence, and interval-valued cluster set.

The logarithmic discrete-Iota value is zero for each fixed positive shift by the theorem in Section 16. Consequently zero belongs to the ordinary cluster interval, and any ordinary limit must be zero. The remaining central task within this paper is to prove

$$
\sum_{n=1}^{N}\lambda(n)\lambda(n+h)=o(N)
$$

for each fixed positive shift $h$.

Theorem 9 shows that it is enough to prove cancellation on the two fixed shells $(X/2,X]$ and $(X/3,X]$. Proposition 4 shows why an arbitrary single width, or two commensurate widths, cannot replace this criterion for general sign sequences, even in the presence of expanding-window cancellation. The ordinary fixed-shift estimate for the Liouville correlation remains unproved by this paper's arguments; the separately reported 2026 result is recorded in Section 1 and has not been incorporated as a verified premise.

The independent arithmetic results now give $\liminf C_h(N)\geq-1/3$ for every fixed odd $h$, with the finite estimate in Theorem 14, and an exact prime-divisor reduction with a proved vanishing error. Theorem 13 removes cross-block prime pairs from a sufficient cancellation criterion and avoids the global pair-counting loss. The required within-block cancellation is still unproved. Proposition 5 makes explicit why the dyadic identity and even very strong one-point bounds cannot close that gap by themselves.

The finite-prime audit extends this obstruction to every fixed prime cutoff and computes an explicit nonvanishing affine correlation for a comparison function. Section 28.4 further proves that every fixed comparison function has a positive residual within-block correlation mean, so the new input is not a consequence of its strong one-point estimates. The bilinear estimate remains unproved. These counterexamples delimit the information needed by an independent proof; they are not counterexamples to Chowla for Liouville.

---

## End of Paper 1
