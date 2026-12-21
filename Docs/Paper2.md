# The Iota Operator and the Classification of Oscillatory Functions

## Paper 2 - Convergence, Phase Behaviour, and Generalized Averaging

**Subject:** Oscillatory functions, running averages, phase coordinates, generalized averaging, and classification

**Status:** Continuation of foundational theory - Version 1.0

---

## Abstract

Paper 1 introduced the Iota Operator through the running average

$$
A_{f,a}(R)=\frac{1}{R-a}\int_a^R f(x)\,dx.
$$

It established ordinary-limit consistency, starting-point independence, numerical linearity, interval-valued Iota values, and an asymptotic average-history operator.

This paper develops the next stage of the framework: the classification of oscillatory functions according to their axial running averages.

The central distinction is between:

- functions whose running averages converge,
- functions whose running averages oscillate between limiting values,
- functions whose running averages are unbounded,
- functions whose phase grows linearly,
- functions whose phase grows faster than linearly,
- functions whose phase grows more slowly than linearly,
- sums of functions with incommensurable frequencies,
- functions for which phase averaging cannot be distinguished from ordinary-axis averaging without additional information.

We introduce three useful classifications:

1. an amplitude-frequency representation of the running average,
2. a phase-growth classification,
3. a convergence classification for numerical, interval-valued, and history-valued Iota results.

The paper also develops a rigorous distinction between averaging in the original coordinate and averaging in a supplied phase coordinate.

**Keywords:** Iota Operator, oscillatory functions, Cesàro averaging, phase coordinates, convergence classes, cluster sets, slowly varying phase, rapidly varying phase, generalized averaging.

---

## 1. Introduction

### 1.1 The classification problem

Paper 1 showed that periodic oscillation is not the only kind of oscillatory behaviour.

For example:

$$
\sin x,
\qquad
\sin(\ln x),
\qquad
\sin(x^2),
\qquad
\sin(\ln\ln x)
$$

all fail to possess an ordinary limit at infinity, but they do not have the same collective behaviour.

Their running averages exhibit different patterns:

- $\sin x$ has a convergent running average.
- $\sin(\ln x)$ has an oscillating running average.
- $\sin(x^2)$ has a convergent running average equal to zero.
- $\sin(\ln\ln x)$ has an oscillating running average whose limiting values cover a larger interval.

The objective is therefore not merely to assign a number to each function.

The objective is to classify the asymptotic behaviour of

$$
A_{f,a}(R)
$$

and to identify structural reasons for that behaviour.

### 1.2 Why the ordinary limit is insufficient

The ordinary limit

$$
\lim_{x\to\infty}f(x)=L
$$

tests the values of $f(x)$ themselves.

The Iota limit

$$
\lim_{R\to\infty}\frac1{R-a}\int_a^R f(x)\,dx
$$

tests the accumulated average of those values.

Two functions may differ pointwise while having the same Iota value.

For example,

$$
f(x)=\sin x
$$

and

$$
g(x)=\sin x+\frac1{x+1}
$$

do not have the same point values, but

$$
d_a(f,g)=0
$$

and hence

$$
\mathcal I(f,a)=\mathcal I(g,a).
$$

This example explains why Iota classification is a classification of collective behaviour rather than of pointwise convergence.

### 1.3 Scope of this paper

We restrict the main discussion to real-valued, locally integrable functions on $[a,\infty)$.

Unless stated otherwise:

$$
R>a,\qquad R\to\infty.
$$

We use $\boldsymbol\iota(f,a)$ for the interval-valued result and $\mathcal I(f,a)$ for the asymptotic average-history result.

We do not assume that every function possesses a finite numerical Iota value.

---

## 2. Definitions for the Classification

### 2.1 The average-history set

For a locally integrable function $f$, define

$$
A_f(R;a)=\frac1{R-a}\int_a^R f(x)\,dx.
$$

The unlabelled function $A_f(R)$ may be used when the starting point is fixed.

### 2.2 Limit values

The lower and upper limiting averages are

$$
m_f=\liminf_{R\to\infty}A_f(R),
\qquad
M_f=\limsup_{R\to\infty}A_f(R).
$$

If they are finite, the interval-valued Iota result is

$$
\boldsymbol\iota(f,a)=[m_f,M_f].
$$

If

$$
m_f=M_f=L,
$$

then

$$
\iota(f,a)=L.
$$

### 2.3 Cluster set

The cluster set of the running average is

$$
C_f=
\left\{
L\in\mathbb R:
\text{there exists }R_n\to\infty
\text{ with }A_f(R_n)\to L
\right\}.
$$

For a continuous running average whose values remain bounded, its cluster set is the interval

$$
C_f=[m_f,M_f].
$$

### 2.4 Convergence classes

We define the following classes.

**Numerical-convergence class**

$$
\mathcal C_N=
\left\{
f:\lim_{R\to\infty}A_{f,a}(R)\text{ exists as a finite real number}
\right\}.
$$

**Interval-convergence class**

$$
\mathcal C_I=
\left\{
f:
m_f,M_f\in\mathbb R
\right\}.
$$

**Oscillatory-history class**

$$
\mathcal C_H=
\left\{
f:\mathcal I(f,a)\text{ is well defined}
\right\}.
$$

If the running average is well defined and locally continuous or locally integrable as an endpoint function, $\mathcal C_H$ is the broadest of the three representational classes.

### 2.5 Zero-Iota functions

A function belongs to the zero-Iota class if

$$
\iota(f,a)=0.
$$

This does not imply

$$
f(x)=0
$$

or even

$$
f(x)\to0.
$$

It means only that the accumulated average tends to zero.

Examples include:

$$
\sin x,\qquad
\cos x,\qquad
\sin(x^2),\qquad
\sin x+\sin(\sqrt2x).
$$

---

## 3. Axial, Phase, and Interval Convergence

### 3.1 Axial convergence

Axial convergence means convergence with respect to the original variable $x$.

We use the ordinary average

$$
A_{f,a}(R).
$$

No transformed variable is introduced.

The result is therefore independent of:

- artificial phase variables,
- phase shifts,
- coordinate changes that merely relabel a function,
- the choice of a different origin for the oscillation parameter.

### 3.2 Phase convergence

Phase convergence means convergence with respect to a supplied phase coordinate.

Suppose

$$
u=\theta(x),
$$

where $\theta$ is continuously differentiable and strictly increasing.

Let

$$
\psi(u)=\theta^{-1}(u).
$$

The phase average is

$$
P_f(U;a)
=
\frac1{U-\theta(a)}
\int_{\theta(a)}^U f(\psi(u))\,du.
$$

This is distinct from the original average

$$
A_{f,a}(R).
$$

The two averages are equal only in special circumstances or for coordinate structures satisfying additional identities.

### 3.3 Why phase and axial averaging differ

The original coordinate has measure $dx$.

The phase coordinate has measure $du$.

When the original integral is transformed,

$$
A_{f,a}(\psi(U))
=
\frac{
\int_{\theta(a)}^U f(\psi(u))\psi'(u)\,du
}{
\int_{\theta(a)}^U\psi'(u)\,du
}.
$$

The weight $\psi'(u)$ appears.

The raw phase average

$$
\frac1{U-\theta(a)}
\int_{\theta(a)}^U f(\psi(u))\,du
$$

does not include this weight.

It therefore describes uniform averaging in phase, not ordinary averaging in the original coordinate.

### 3.4 A deterministic rule

For the initial Iota theory, the deterministic rule is:

$$
\text{use the original variable }x\text{ unless a phase measure is supplied}.
$$

A phase coordinate does not become part of the Iota definition merely because it looks natural.

To use it, the phase must be treated as an additional input to the operator.

---

## 4. Phase-Growth Classification

We classify an oscillatory function by the phase appearing in a representation of the form

$$
f(x)=F(\theta(x)),
$$

where $F$ is periodic or quasi-periodic and $\theta(x)$ is increasing.

This representation is one possible structural description, not a required canonical description.

### 4.1 Linear phase

A phase is linear if

$$
\theta(x)=kx+c
$$

for a nonzero finite constant $k$.

For $F$ continuous and $k$-periodic in phase, the running average normally tends to zero or to the phase-average constant.

For the basic sine function,

$$
f(x)=\sin x,
$$

$$
A_{f,a}(R)
=
\frac{\cos a-\cos R}{R-a}.
$$

Hence

$$
\iota(\sin x,a)=0.
$$

For a constant offset,

$$
f(x)=c+\sin x,
$$

$$
A_{f,a}(R)
=
c+\frac{\cos a-\cos R}{R-a},
$$

and

$$
\iota(c+\sin x,a)=c.
$$

### 4.2 Rapidly increasing phase

A phase is rapidly increasing if

$$
\frac{\theta(x)}x\to\infty
$$

or if the phase derivative grows sufficiently fast that the primitive integral remains bounded.

Example:

$$
f(x)=\sin(x^2).
$$

Let

$$
G(R)=\int_0^R\sin(x^2)\,dx.
$$

The Fresnel integral converges,

$$
\lim_{R\to\infty}G(R)=\frac{\sqrt{2\pi}}4,
$$

so $G(R)$ is bounded.

Therefore

$$
A_{f,0}(R)=\frac{G(R)}R\to0.
$$

The Iota value is

$$
\iota(\sin(x^2),0)=0.
$$

This is not evidence that $\sin(x^2)$ averages to zero for the same reason as $\sin x$.

The accumulated integral is bounded, and division by $R$ eliminates it.

### 4.3 Mixed rapid phase

Consider

$$
f(x)=\sin(x^2)+\sin x.
$$

The integral

$$
\int_0^R\sin(x^2)\,dx
$$

is bounded, while

$$
\int_0^R\sin x\,dx=1-\cos R
$$

is also bounded.

Both accumulated integrals remain bounded, so

$$
\iota(f,0)=0.
$$

More generally, if

$$
\int_a^R f(x)\,dx=O(1),
$$

then

$$
A_{f,a}(R)=O(R^{-1})\to0.
$$

### 4.4 Slowly varying phase

A phase is slowly varying if it increases unboundedly but

$$
\frac{\theta(x)}x\to0.
$$

Examples include

$$
\theta(x)=\ln x,
\qquad
\theta(x)=\ln\ln x,
\qquad
\theta(x)=\sqrt{x}.
$$

Slow phase does not guarantee slow oscillation in the original variable.

For $\sin(\ln x)$, $\ln x$ grows slowly, but the oscillation is sufficiently slow that the running average itself continues to oscillate.

### 4.5 Logarithmic phase

For

$$
f(x)=\sin(\ln x),\qquad x\geq1,
$$

the running average is

$$
A_{f,1}(R)
=
\frac{R[\sin(\ln R)-\cos(\ln R)]+1}{2(R-1)}.
$$

Thus

$$
A_{f,1}(R)
=
\frac12[\sin(\ln R)-\cos(\ln R)]+o(1).
$$

Since

$$
\sin u-\cos u=\sqrt2\sin(u-\pi/4),
$$

the interval is

$$
\boldsymbol\iota(\sin(\ln x),1)
=
\left[-\frac1{\sqrt2},\frac1{\sqrt2}\right].
$$

The numerical Iota value does not exist.

### 4.6 Double-logarithmic phase

Consider

$$
f(x)=\sin(\ln\ln x),\qquad x>1.
$$

Integration by parts gives

$$
\int_A^R\sin(\ln\ln x)\,dx
=
R\sin(\ln\ln R)
-\int_A^R\frac{\cos(\ln\ln x)}{\ln x}\,dx+O(1).
$$

The remaining integral is asymptotically smaller than $R$, even though it need not vanish immediately.

The leading normalized contribution is therefore

$$
A(R)
=
\sin(\ln\ln R)+o(1),
$$

and hence

$$
\boldsymbol\iota(\sin(\ln\ln x),e)
=[-1,1].
$$

The precise asymptotic history is determined by the full integral rather than only by the leading oscillatory term.

### 4.7 Logarithmic exponent classification

For the family

$$
f(x)=\sin((\ln x)^p),
$$

phase-growth classification depends on $p$.

For $0<p<1$, the phase is increasing and sublogarithmic.

For $p=1$, the phase is logarithmic.

For $p>1$, the phase grows more rapidly than logarithmically but may still be much slower than linear growth.

No universal scalar Iota result follows solely from $p>0$.

The running-average history must be evaluated for the selected phase.

---

## 5. Average-Boundedness Classification

### 5.1 Strongly convergent averages

A function belongs to the strongly convergent class if

$$
A_{f,a}(R)\to L
$$

for some finite $L$.

Equivalent numerical statements include:

$$
\limsup_{R\to\infty}|A_{f,a}(R)-L|=0,
$$

and

$$
\lim_{R\to\infty}|A_{f,a}(R)-L|=0.
$$

Examples:

$$
\sin x,\quad
\cos x,\quad
1/x,\quad
\sin(x^2),\quad
c+\sin x.
$$

### 5.2 Conditionally convergent averages

A function has a conditionally convergent average if

$$
A_{f,a}(R)
$$

converges only after normalization by interval length.

For example, $\sin x$ has a bounded accumulated integral:

$$
\int_a^R\sin x\,dx=\cos a-\cos R.
$$

Normalization makes the result converge to zero.

The distinction is not merely the convergence of

$$
\int_a^Rf(x)\,dx.
$$

It is the convergence of

$$
\frac1{R-a}\int_a^Rf(x)\,dx.
$$

### 5.3 Interval-valued averages

A function belongs to the interval-valued class if

$$
-\infty<m_f\leq M_f<\infty
$$

and

$$
m_f<M_f.
$$

For $\sin(\ln x)$,

$$
C_f=\left[-\frac1{\sqrt2},\frac1{\sqrt2}\right].
$$

For $\sin(\ln\ln x)$,

$$
C_f=[-1,1].
$$

The interval is a summary, not a complete history.

### 5.4 Unbounded-average functions

If

$$
A_{f,a}(R)\to+\infty
$$

then $f$ belongs to the positive unbounded-average class.

If

$$
A_{f,a}(R)\to-\infty,
$$

it belongs to the negative unbounded-average class.

Example:

$$
f(x)=x,
\qquad
A_{f,a}(R)=\frac{R+a}{2}.
$$

Hence

$$
A_{f,a}(R)\to+\infty.
$$

The finite interval-valued construction does not apply.

An extended-real-valued Iota operator could assign

$$
\iota(x,a)=+\infty,
$$

but this is a separate extension.

### 5.5 Nonexistent finite or infinite interval

A running average may remain unbounded but fail to approach a fixed infinity.

For example, it may alternate between intervals with values approaching $+\infty$ and intervals with values approaching finite values.

Such behaviour requires the average-history construction or a separate extended cluster-set representation.

---

## 6. Periodic and Almost-Periodic Functions

### 6.1 Continuous periodic functions

Let $f$ be continuous and periodic with period $T>0$.

Its mean value over one period is

$$
\overline f=\frac1T\int_0^T f(x)\,dx.
$$

For $R>a$,

$$
A_{f,a}(R)=\overline f+O(R^{-1}).
$$

Therefore

$$
\iota(f,a)=\overline f.
$$

This is a finite Iota value independent of $a$.

### 6.2 Periodic function with mean zero

If

$$
\int_0^T f(x)\,dx=0,
$$

then

$$
\iota(f,a)=0.
$$

This includes:

$$
\sin x,\qquad
\cos x,\qquad
\sin(kx)
$$

for positive integer or positive real nonzero frequencies $k$.

### 6.3 Periodic function with a constant term

If

$$
f(x)=c+h(x),
$$

where $h$ has period $T$ and zero mean, then

$$
\iota(f,a)=c.
$$

### 6.4 Finite trigonometric sums

Let

$$
f(x)=\sum_{k=1}^n c_k e^{i\omega_kx},
$$

with real frequencies $\omega_k$.

For $\omega_k\neq0$,

$$
A_{f,0}(R)
=
\frac1R
\sum_{k=1}^n c_k
\frac{e^{i\omega_kR}-1}{i\omega_k}.
$$

Each term is bounded and divided by $R$.

Hence

$$
\iota(f,0)=0
$$

for a finite sum with no constant or zero-frequency term.

If

$$
f(x)=c+\sum_{k=1}^n c_ke^{i\omega_kx},
$$

then

$$
\iota(f,0)=c.
$$

### 6.5 Infinite trigonometric sums

For an infinite sum, bounded partial integrals do not follow automatically.

The convergence of

$$
\sum c_ke^{i\omega_kx}
$$

must be distinguished from the convergence of

$$
\frac1R\int_0^R\sum c_ke^{i\omega_kx}\,dx.
$$

A finite-frequency argument cannot be applied by default to an infinite sum.

Additional assumptions are required concerning convergence, uniformity, coefficients, and partial integrals.

---

## 7. Incommensurable Frequencies

### 7.1 Two-frequency function

Consider

$$
f(x)=\sin x+\sin(\sqrt2x).
$$

At $R>a$,

$$
A_{f,0}(R)
=
\frac{1-\cos R}{R}
+
\frac{1-\cos(\sqrt2R)}{\sqrt2R}.
$$

Therefore

$$
\iota(f,0)=0.
$$

The irrational ratio between the frequencies does not change the result.

It affects the phase distribution of the two components but not the individual bounded-integral normalization.

### 7.2 Linear combination with rational frequencies

A finite sum of rationally commensurable frequencies is periodic and has a periodic mean.

For

$$
f(x)=\sin x+\sin 2x,
$$

the period is $2\pi$, and

$$
\iota(f,a)=0.
$$

### 7.3 Linear combination with irrational frequencies

A finite sum of irrationally related frequencies may not be periodic, but each nonzero frequency component is still bounded in its accumulated integral.

For

$$
\sum_{k=1}^n c_k\sin(\omega_kx),
$$

with $\omega_k\neq0$,

$$
A(R)
=
\frac1R
\sum_{k=1}^n c_k
\frac{\cos(\omega_k a)-\cos(\omega_kR)}{\omega_k}
$$

when starting at $a$.

If the coefficients are finite and fixed, the numerator is bounded.

Hence

$$
\iota(f,a)=0.
$$

This is the finite-frequency cancellation class.

### 7.4 Arbitrarily many frequencies

For an infinite-frequency sum, the Iota result depends on the coefficient amplitudes and on the behavior of the partial integrals.

No general conclusion follows from frequency incommensurability alone.

---

## 8. Amplitude Modulation

### 8.1 Decaying amplitudes

Let

$$
f(x)=g(x)\sin x,
$$

where $g(x)\to0$.

Integration by parts does not automatically give zero, but bounded variation or additional regularity can.

A sufficient common case is

$$
g(x)=O(x^{-p}),\qquad p>0.
$$

The running average is then zero if

$$
\int_a^R g(x)\sin x\,dx=o(R).
$$

For $g(x)=1/(x+1)$, the integral grows like $O(\ln R)$, and hence

$$
\frac1R\int_a^R\frac{\sin x}{x+1}\,dx\to0.
$$

### 8.2 Growing amplitudes

Let

$$
f(x)=x\sin x.
$$

The running average is

$$
A_{f,0}(R)
=
\frac1R
\int_0^R x\sin x\,dx.
$$

The integral evaluates to

$$
\int_0^R x\sin x\,dx
=
-R\cos R+\sin R.
$$

Thus

$$
A_{f,0}(R)
=
-\cos R+\frac{\sin R}{R}.
$$

The interval-valued Iota result is

$$
\boldsymbol\iota(x\sin x,0)=[-1,1].
$$

This is an oscillatory finite interval, not an unbounded average.

Growing amplitude can therefore produce a bounded running average whose limit does not exist.

### 8.3 Bounded amplitude variation

If $g(x)$ remains bounded and $\sin x$ has bounded accumulated integrals relative to scaling by $g$, no general Iota result follows unless the joint integral is controlled.

Amplitude modulation is therefore a separate classification dimension from phase growth.

### 8.4 Constant-amplitude product

For

$$
f(x)=c\sin x,
$$

the Iota value is

$$
\iota(cf,a)=c\iota(f,a)=0.
$$

For interval-valued behaviour,

$$
\boldsymbol\iota(c\sin x,a)
=
c\,\boldsymbol\iota(\sin x,a).
$$

For negative $c$, interval endpoints are reversed before normal interval ordering:

$$
c[m,M]=[\min(cm,cM),\max(cm,cM)].
$$

---

## 9. Phase Shifts and Starting Points

### 9.1 Shifted sine

Let

$$
f(x)=\sin(x+\phi).
$$

Then

$$
A_{f,a}(R)
=
\frac{\cos(a+\phi)-\cos(R+\phi)}{R-a}.
$$

The numerator is bounded, and hence

$$
\iota(\sin(x+\phi),a)=0.
$$

Phase shifts do not alter the numerical Iota value for a complete periodic sine component.

### 9.2 Initial phase of a logarithmic function

For

$$
\sin(\ln x+\phi),
$$

the asymptotic interval becomes a rotation of the logarithmic average history.

The interval remains

$$
\left[-\frac1{\sqrt2},\frac1{\sqrt2}\right].
$$

The exact asymptotic history changes through the phase shift.

### 9.3 Starting-point independence

Changing the starting point $a$ leaves all finite asymptotic Iota results unchanged under the bounded-average domain.

The exact starting point can affect:

- finite lower and upper interval terms,
- a finite transient,
- the particular representatives of the average history.

It does not affect the equivalence class if

$$
A_{f,a}(R)-A_{f,b}(R)\to0.
$$

### 9.4 Exceptions

Starting-point independence should not be assumed for functions with unbounded or conditionally nonbounded running averages.

The proof in Paper 1 depends on boundedness of the running average.

---

## 10. Perturbation Stability in Oscillatory Classes

### 10.1 Vanishing perturbations

If

$$
d_a(f,g)=0,
$$

then

$$
A_f(R)-A_g(R)\to0,
$$

and hence

$$
\mathcal I(f,a)=\mathcal I(g,a).
$$

This means that a perturbation whose average absolute magnitude disappears cannot change the asymptotic history.

### 10.2 Sparse perturbations

Suppose $h(x)$ is nonzero only on a sequence of intervals.

If the union of those intervals has negligible asymptotic density, then

$$
d_a(f,f+h)=0
$$

when $h$ is bounded.

The asymptotic average is unchanged.

### 10.3 Large sparse spikes

Sparse perturbations can have nonzero Iota effect if their amplitude is sufficiently large.

For a spike of height $R$ on an interval of length $1$ near $R$, the average may receive an extra contribution

$$
\frac1R\int_{\text{spike}}h(x)\,dx,
$$

which may remain nonzero.

Sparsity alone does not guarantee zero average effect.

The average absolute magnitude must be evaluated.

### 10.4 Stability of interval-valued Iota

If $d_a(f,g)=0$, then

$$
\limsup_{R\to\infty}|A_f(R)-A_g(R)|=0.
$$

Therefore

$$
\boldsymbol\iota(f,a)=\boldsymbol\iota(g,a)
$$

whenever the interval-valued construction applies.

The interval operator is stable under asymptotically mean-negligible perturbations.

---

## 11. The Phase-Average Operator

### 11.1 Definition

Given a phase coordinate $\theta$ and an original function $f$, define

$$
\iota_\theta(f,a)
=
\lim_{U\to\infty}
\frac1{U-\theta(a)}
\int_{\theta(a)}^U
f(\theta^{-1}(u))\,du,
$$

when the limit exists.

This is a raw phase average.

It is not the ordinary Iota operator.

### 11.2 Transformed phase average

The coordinate-preserving form is

$$
\iota_{\theta}^{(x)}(f,a)
=
\lim_{U\to\infty}
\frac{
\int_{\theta(a)}^Uf(\psi(u))\psi'(u)\,du
}{
\int_{\theta(a)}^U\psi'(u)\,du
}.
$$

This reduces to ordinary Iota under the original coordinate substitution.

### 11.3 Periodic phase

If

$$
F(u+T)=F(u)
$$

and phase is uniform in $u$, then

$$
\lim_{U\to\infty}
\frac1{U-\theta(a)}
\int_{\theta(a)}^UF(u)\,du
=
\frac1T\int_0^TF(u)\,du.
$$

This result is valid for uniform averaging in phase.

It is not automatically valid for ordinary-axis averaging.

### 11.4 Phase is additional structure

A phase representation

$$
f(x)=F(\theta(x))
$$

is not unique.

The phase average is therefore a separate construction with additional input.

It cannot be used to redefine the original Iota value without explicit justification.

---

## 12. Classification Table

| Function class | Typical example | Accumulated integral behaviour | Numerical Iota |
|---|---|---|---|
| Ordinary limit | $1/x$ | $\ln R-\ln a$ | $0$ |
| Constant | $c$ | $c(R-a)$ | $c$ |
| Periodic mean zero | $\sin x$ | Bounded | $0$ |
| Constant plus periodic | $c+\sin x$ | $cR+$bounded | $c$ |
| Rapid phase | $\sin(x^2)$ | Convergent Fresnel integral tail | $0$ |
| Logarithmic phase | $\sin(\ln x)$ | $R$-scaled oscillatory term | Does not exist |
| Double-logarithmic phase | $\sin(\ln\ln x)$ | Larger normalized oscillatory cluster | Does not exist |
| Finite frequency sum | $\sin x+\sin(\sqrt2x)$ | Bounded numerator | $0$ |
| Growing amplitude | $x\sin x$ | $O(R)$ with oscillatory direction | Does not exist |
| Positive unbounded | $x$ | $R^2/2+O(R)$ | $+\infty$ in extended form |

The table is a classification aid, not a complete theorem.

Each row requires the stated class assumptions.

---

## 13. Convergence under Linear Combinations

### 13.1 Numerical stability

If

$$
\iota(f,a)=L,
\qquad
\iota(g,a)=M,
$$

then

$$
\iota(f+g,a)=L+M.
$$

This holds because

$$
A_{f+g}=A_f+A_g
$$

at every finite $R$.

### 13.2 Cancellation between numerical classes

Consider

$$
f(x)=x\sin x,
\qquad
g(x)=-x\sin x.
$$

Neither function may necessarily have a numerical Iota value, but

$$
f+g=0
$$

and

$$
\iota(f+g,a)=0.
$$

This is expected.

It cannot be solved by blindly adding interval endpoints.

### 13.3 History-valued cancellation

The history operator resolves the cancellation exactly:

$$
\mathcal I(f+g,a)
=
\mathcal I(f,a)+\mathcal I(g,a).
$$

For $g=-f$,

$$
\mathcal I(f,a)+\mathcal I(-f,a)=0
$$

in the vector space of average-history equivalence classes.

### 13.4 Limitations of interval additivity

The interval operation

$$
[m_f,M_f]+[m_g,M_g]
=
[m_f+m_g,M_f+M_g]
$$

is a sum of possible endpoint bounds.

It is not an exact representation of the correlated running averages.

This is why interval-valued Iota is descriptive but not the strongest algebraic construction.

---

## 14. Oscillatory Amplitude and Phase Dimensions

### 14.1 Phase dimension

The phase dimension asks how rapidly the oscillatory argument changes.

It produces classes such as:

- linear phase,
- rapid phase,
- logarithmic phase,
- double-logarithmic phase,
- mixed phase.

### 14.2 Amplitude dimension

The amplitude dimension asks how large the oscillatory component becomes.

It produces classes such as:

- bounded amplitude,
- decaying amplitude,
- growing amplitude,
- piecewise bounded amplitude,
- unbounded amplitude.

### 14.3 Combined classification

A complete oscillatory description uses at least both dimensions:

$$
f(x)=g(x)F(\theta(x)).
$$

The resulting Iota behaviour depends on:

- the phase map $\theta$,
- the periodic or quasi-periodic profile $F$,
- the amplitude function $g$,
- the interaction of amplitude and phase,
- the original averaging measure.

No one-dimensional frequency classification is sufficient.

---

## 15. Examples by Convergence Type

### 15.1 Functions with a numerical Iota value

$$
\sin x,\quad
\cos x,\quad
c+\sin x,\quad
1/x,\quad
\sin(x^2),\quad
\sin x+\sin(\sqrt2x).
$$

These functions have

$$
\lim_{R\to\infty}A_f(R)=L
$$

for a finite $L$.

### 15.2 Functions with interval Iota values

$$
\sin(\ln x),
\qquad
\sin(\ln\ln x),
\qquad
x\sin x.
$$

Their running averages remain bounded but do not converge.

### 15.3 Functions with unbounded Iota values

$$
x,\qquad
x^p\quad(p>0).
$$

Their running averages grow without bound in an extended-real sense.

### 15.4 Functions requiring history representation

Functions for which the liminf and limsup lose correlated information require $\mathcal I$.

The pair

$$
f(x)=\sin(\ln x),
\qquad
g(x)=-\sin(\ln x)
$$

is the basic example.

Both interval representations contain the same bounds.

Their correlated average histories cancel exactly.

---

## 16. Necessary and Sufficient Conditions for Common Oscillatory Classes

### 16.1 Bounded accumulated-integral class

If

$$
\int_a^Rf(x)\,dx
$$

remains bounded for all sufficiently large $R$, then

$$
\iota(f,a)=0.
$$

This is a sufficient condition, not a necessary condition.

Functions may have unbounded accumulated integrals but still have a zero running average.

### 16.2 Divergent accumulated integral with zero mean

If

$$
\int_a^Rf(x)\,dx=o(R),
$$

then

$$
A_{f,a}(R)\to0.
$$

This is broader than bounded accumulated integrals.

### 16.3 Divergent accumulated integral with constant mean

If

$$
\int_a^Rf(x)\,dx=c(R-a)+o(R),
$$

then

$$
\iota(f,a)=c.
$$

### 16.4 Oscillatory accumulated integral

If

$$
\int_a^Rf(x)\,dx
=
R\,h(R)+o(R),
$$

where $h(R)$ has limiting values $[m,M]$, then

$$
\boldsymbol\iota(f,a)
$$

will typically reflect those limiting values.

The exact interval must be computed from

$$
A(R)=
\frac1R\int_a^Rf(x)\,dx
$$

rather than inferred from pointwise frequency alone.

---

## 17. Classification Algorithm

For a given locally integrable function $f$, the following procedure applies.

### 17.1 Step 1: Construct the running average

Calculate

$$
A_{f,a}(R)
=
\frac1{R-a}\int_a^Rf(x)\,dx.
$$

Evaluate it for one fixed finite $a$.

### 17.2 Step 2: Determine asymptotic boundedness

Check whether

$$
\sup_{R\geq R_0}|A_{f,a}(R)|<\infty.
$$

If so, finite interval-valued Iota analysis applies.

If not, determine whether the result approaches infinity or oscillates.

### 17.3 Step 3: Determine the limit

Check

$$
\lim_{R\to\infty}A_{f,a}(R).
$$

If it exists finitely, assign the numerical Iota value.

### 17.4 Step 4: Calculate liminf and limsup

If the limit does not exist, calculate

$$
\liminf A,\qquad
\limsup A.
$$

Use the interval-valued Iota result if both are finite.

### 17.5 Step 5: Preserve the history

If endpoint bounds are insufficient, retain

$$
\mathcal I(f,a)=[A_{f,a}]_\sim.
$$

Use this construction for exact linear combinations and correlated oscillatory histories.

### 17.6 Step 6: Verify structural assumptions

For a phase representation, verify:

- the phase is a meaningful coordinate,
- the phase transformation is increasing and differentiable,
- the original averaging measure is used unless a phase measure is explicitly supplied,
- the Jacobian is included for coordinate-preserving averages.

---

## 18. Open Problems Specific to Classification

### 18.1 Complete oscillation classes

No complete classification is currently established for all oscillatory functions.

The numerical, interval, and history constructions provide the framework, but they do not themselves classify every function in an algorithmically simple way.

### 18.2 Phase-growth thresholds

It is unresolved in the general theory what phase-growth conditions are sufficient or necessary for numerical convergence.

In particular:

- when does $\sin(\theta(x))$ have zero Iota value,
- when does its running average oscillate,
- when does the interval become a full symmetric range,
- which phase functions give unbounded running averages.

### 18.3 Amplitude-growth thresholds

The interaction of amplitude and phase requires separate threshold analysis.

For example, $\sin x$ and $x\sin x$ differ by amplitude growth and have different average histories.

### 18.4 Nonperiodic phase profiles

Functions of the form

$$
f(x)=F(\theta(x))
$$

are most tractable when $F$ is periodic or periodic with a known mean.

Functions with nonperiodic $F$ require other methods.

### 18.5 Random oscillatory functions

Random phase or random amplitude can introduce a distinction between:

- pointwise random behaviour,
- almost-sure convergence,
- convergence in probability,
- expectation-valued Iota behaviour,
- sample-history Iota behaviour.

These distinctions require a separate probabilistic formulation.

### 18.6 Universal scalar selection

The interval-valued construction does not define a unique scalar for nonconvergent averages.

Any scalar selection convention would require separate assumptions and would not follow from the interval alone.

---

## 19. Relation to Paper 1

Paper 1 established the core operator.

Paper 2 extends it by identifying families for which the core operator has:

- numerical convergence,
- interval convergence,
- history-valued representation,
- unbounded extended behaviour,
- phase-dependent behaviour.

The main definitions remain unchanged:

$$
A_{f,a}(R)
=
\frac1{R-a}\int_a^Rf(x)\,dx,
$$

$$
\iota(f,a)
=
\lim_{R\to\infty}A_{f,a}(R),
$$

$$
\boldsymbol\iota(f,a)
=
\left[
\liminf A_{f,a},
\limsup A_{f,a}
\right],
$$

and

$$
\mathcal I(f,a)
=
[A_{f,a}]_\sim.
$$

Paper 2 adds classification rules but does not replace these definitions.

---

## 20. The Iota Inclination

### 20.1 Motivation

For a differentiable graph $y=f(x)$, the local tangent slope at $x$ is $f'(x)$ and its local tangent inclination is

$$
\alpha(x)=\arctan(f'(x)).
$$

The local inclination may oscillate indefinitely. We can instead ask whether the graph has a stable inclination when viewed from a fixed point on the curve towards points increasingly far along the graph.

This section defines that asymptotic inclination and relates it to the Iota value of the derivative.

### 20.2 Secant slopes from a fixed anchor

Fix a finite anchor $a$ and consider the graph points $(a,f(a))$ and $(R,f(R))$, where $R>a$.

The secant slope is

$$
S_{f,a}(R)=\frac{f(R)-f(a)}{R-a}.
$$

Its inclination, using the principal branch of $\arctan$, is

$$
\Phi_{f,a}(R)=\arctan\left(S_{f,a}(R)\right)
\in\left(-\frac{\pi}{2},\frac{\pi}{2}\right).
$$

Because $R-a>0$, this angle describes the direction from the anchor towards the endpoint. It is not the local tangent angle at $R$.

### 20.3 Definition of numerical Iota inclination

If the finite limit

$$
m_{f,a}=\lim_{R\to\infty}S_{f,a}(R)
$$

exists, define the numerical Iota inclination by

$$
\boxed{
\Phi_{\iota}(f;a)=\arctan(m_{f,a}).
}
$$

Equivalently,

$$
\Phi_{\iota}(f;a)=\lim_{R\to\infty}\Phi_{f,a}(R),
$$

because $\arctan$ is continuous on $\mathbb R$.

The corresponding slope is

$$
\boxed{
\tan\left(\Phi_{\iota}(f;a)\right)=m_{f,a}.
}
$$

Thus, $\tan\Phi_{\iota}$ is the limiting average slope, while $\Phi_{\iota}$ is its angle.

### 20.4 Relation to the Iota value of the derivative

Assume $f$ is absolutely continuous on every compact subinterval of $[a,\infty)$. Then $f'$ exists almost everywhere, is locally integrable, and

$$
f(R)-f(a)=\int_a^R f'(x)\,dx.
$$

Consequently,

$$
S_{f,a}(R)
=
\frac1{R-a}\int_a^R f'(x)\,dx
=A_{f',a}(R).
$$

This gives the following identity.

**Theorem 2.** If $f$ is locally absolutely continuous and $\iota(f',a)$ exists as a finite real number, then

$$
\boxed{
\Phi_{\iota}(f;a)
=
\arctan\bigl(\iota(f',a)\bigr).
}
$$

**Proof.** By absolute continuity and the fundamental theorem of calculus,

$$
A_{f',a}(R)
=
\frac1{R-a}\int_a^R f'(x)\,dx
=
\frac{f(R)-f(a)}{R-a}
=S_{f,a}(R).
$$

If $\iota(f',a)=m$, then $S_{f,a}(R)\to m$. Continuity of $\arctan$ gives

$$
\Phi_{f,a}(R)=\arctan(S_{f,a}(R))\to\arctan(m).
$$

This is the asserted identity. $\square$

This theorem explains the connection with Iota: for locally absolutely continuous graphs, the Iota average of the derivative is exactly the long-run secant slope from the anchor.

### 20.5 A direct definition for functions without derivatives

The secant definition does not require differentiability. For any real-valued function defined at $a$ and for all sufficiently large $R$, $S_{f,a}(R)$ is defined.

Therefore, even when $f'$ does not exist, we can define numerical Iota inclination whenever

$$
\lim_{R\to\infty}\frac{f(R)-f(a)}{R-a}
$$

exists finitely.

In this generality, the construction is based on asymptotic secant slopes. It is not described as an Iota value of $f'$, because a derivative may not exist.

### 20.6 The asymptotic-line characterization

For a fixed finite anchor $a$, the following statements are equivalent for $m\in\mathbb R$:

1. $S_{f,a}(R)\to m$.
2. $f(R)=mR+o(R)$ as $R\to\infty$.

To see this, if $S_{f,a}(R)\to m$, then

$$
f(R)-f(a)=m(R-a)+o(R),
$$

which gives $f(R)=mR+o(R)$. Conversely, if $f(R)=mR+o(R)$, division by $R-a$ gives $S_{f,a}(R)\to m$.

Thus a finite Iota inclination describes the asymptotic direction of the graph. It does **not** imply that the graph has a straight-line asymptote: the stronger statement $f(R)-(mR+b)\to0$ is not required.

### 20.7 Interval-valued Iota inclination

If $f$ is continuous on $[a,\infty)$, then $S_{f,a}(R)$ and $\Phi_{f,a}(R)$ are continuous for $R>a$.

Define the extended lower and upper limiting slopes

$$
m_-=\liminf_{R\to\infty}S_{f,a}(R),
\qquad
m_+=\limsup_{R\to\infty}S_{f,a}(R),
$$

allowing $m_-,m_+\in[-\infty,+\infty]$.

Extend $\arctan$ to the extended real line by

$$
\overline{\arctan}(-\infty)=-\frac{\pi}{2},
\qquad
\overline{\arctan}(+\infty)=\frac{\pi}{2}.
$$

Define the interval-valued Iota inclination by

$$
\boxed{
\boldsymbol{\Phi}_{\iota}(f;a)
=
\left[
\overline{\arctan}(m_-),
\overline{\arctan}(m_+)
\right].
}
$$

For continuous $f$, this is exactly the cluster set of the secant inclinations at infinity. In particular:

- If $m_-=m_+=m$ is finite, the numerical inclination is $\arctan(m)$.
- If $m_-=m_+=+\infty$, the inclination tends to $+\pi/2$.
- If $m_-=m_+=-\infty$, the inclination tends to $-\pi/2$.
- If $m_-<m_+$, the limiting inclinations fill the interval between the transformed endpoints.

The endpoints $+\pi/2$ and $-\pi/2$ represent limiting vertical directions, not finite slopes.

### 20.8 The Iota of the angle is a different quantity

Two natural operations must not be confused:

$$
\arctan\bigl(\iota(f',a)\bigr)
$$

and

$$
\iota\bigl(\arctan(f'),a\bigr).
$$

The first averages slopes and then converts the resulting slope to an angle. The second converts each local slope to an angle and then averages those angles. Since $\arctan$ is nonlinear, these quantities need not agree.

For example, let $f$ be locally absolutely continuous with a periodic derivative that equals $0$ for one unit of each period and $2$ for the next unit. Then

$$
\iota(f',0)=\frac{0+2}{2}=1,
$$

so the Iota inclination is

$$
\arctan(1)=\frac{\pi}{4}.
$$

But the average of the local tangent angles is

$$
\iota(\arctan(f'),0)
=
\frac{\arctan(0)+\arctan(2)}2
=
\frac{\arctan(2)}2,
$$

which is not $\pi/4$.

The definition adopted here is **average slope first, then take the angle**:

$$
\Phi_{\iota}(f;a)=\arctan\bigl(\iota(f',a)\bigr),
$$

when $f$ is locally absolutely continuous and the finite Iota value exists.

### 20.9 Examples

#### Example 1: A line

For $f(x)=mx+b$,

$$
S_{f,a}(R)
=
\frac{m(R-a)}{R-a}
=m.
$$

Therefore

$$
\Phi_{\iota}(f;a)=\arctan(m).
$$

#### Example 2: A line with bounded oscillation

For $f(x)=mx+b+\sin x$,

$$
S_{f,a}(R)
=
m+\frac{\sin R-\sin a}{R-a}
\longrightarrow m.
$$

Thus

$$
\Phi_{\iota}(f;a)=\arctan(m).
$$

The local tangent slope $m+\cos x$ need not converge, but the asymptotic secant inclination does.

#### Example 3: A bounded oscillatory graph

For $f(x)=\sin x$,

$$
S_{f,a}(R)
=
\frac{\sin R-\sin a}{R-a}
\longrightarrow 0.
$$

Hence

$$
\Phi_{\iota}(\sin x;a)=0.
$$

The graph has horizontal asymptotic direction, although it has no horizontal line asymptote.

#### Example 4: Power growth

For $f(x)=x^p$ on $x\geq1$:

- If $0<p<1$, then $S_{f,a}(R)\to0$, so the limiting inclination is $0$.
- If $p=1$, then $S_{f,a}(R)\to1$, so the limiting inclination is $\pi/4$.
- If $p>1$, then $S_{f,a}(R)\to+\infty$, so the limiting inclination is $\pi/2$.

The last case is a vertical limiting direction, not a finite-slope asymptote.

#### Example 5: Oscillating secant slope

For $f(x)=x\sin x$ with anchor $a=0$,

$$
S_{f,0}(R)=\sin R.
$$

Therefore

$$
\boldsymbol{\Phi}_{\iota}(f;0)
=
\left[-\frac{\pi}{4},\frac{\pi}{4}\right].
$$

There is no unique asymptotic inclination, but the full interval of limiting secant inclinations is determined.

### 20.10 Starting-point independence

If $f$ is locally absolutely continuous and $A_{f',a}(R)$ remains bounded for sufficiently large $R$, Paper 1's starting-point theorem implies that changing the finite anchor does not change the limiting secant-slope cluster set.

Consequently, the numerical or interval-valued Iota inclination is independent of the finite anchor under this assumption.

For a finite numerical slope, anchor independence also follows directly from

$$
\frac{f(R)-f(a)}{R-a}
-
\frac{f(R)-f(b)}{R-b}
\longrightarrow0
$$

whenever either quotient has a finite limit.

For unbounded or irregular secant slopes, anchor independence must be established under suitable hypotheses; it is not asserted without them.

### 20.11 Coordinate and unit dependence

Inclination is defined relative to chosen horizontal and vertical coordinates. It is invariant under translations of either axis, because translations do not change limiting secant slopes.

It is not invariant under arbitrary rescaling of axes. If

$$
X=\alpha x,\qquad Y=\beta y,
\qquad \alpha,\beta>0,
$$

then a slope $m$ becomes

$$
\frac{dY}{dX}=\frac{\beta}{\alpha}m.
$$

The corresponding angle becomes

$$
\arctan\left(\frac{\beta}{\alpha}m\right).
$$

This is expected: a numerical angle depends on the chosen coordinate scale. The construction is geometric only after the units and axes have been fixed.

### 20.12 Interpretation and limitations

The Iota inclination is the limiting direction of long secants from a fixed anchor. For locally absolutely continuous functions, it equals the angle corresponding to the Iota average of the local derivative.

It is not:

- the limit of local tangent angles,
- the average of local tangent angles,
- proof that a straight-line asymptote exists,
- independent of coordinate scaling,
- necessarily a single angle when the average slope does not converge.

The construction provides a precise meaning for “asymptotic average inclination” while retaining the distinction between local tangent behaviour and accumulated displacement.

---

## 21. Conclusion

Oscillatory functions require more than a binary decision of whether their pointwise limit exists.

Their collective behaviour can be:

- convergent,
- interval-valued,
- history-valued,
- unbounded,
- phase-dependent,
- amplitude-dependent,
- or dependent on correlations that interval bounds cannot preserve.

The Iota framework provides three levels of representation.

The numerical Iota value records convergence.

The interval-valued Iota result records limiting bounds.

The average-history operator records the full asymptotic history.

For locally absolutely continuous graphs, the Iota average of the derivative is the asymptotic secant slope. Applying $\arctan$ defines the Iota inclination. If the slope average does not converge, the interval-valued construction gives an interval of limiting inclinations.

The classification developed in this paper organizes these outcomes according to:

- phase growth,
- amplitude growth,
- periodicity,
- frequency structure,
- accumulated-integral behaviour,
- and stability under perturbation.

Phase representations require the original averaging coordinate unless a phase coordinate and phase measure are explicitly supplied.

The next stages of Iota theory should investigate general phase-growth theorems, higher-dimensional oscillations, discrete sequences, stochastic oscillation, and extended-valued representations.

---

## Appendix A. Convergence Summary

### A.1 Numerical convergence

$$
\iota(f,a)=L
$$

if

$$
\lim_{R\to\infty}
\frac1{R-a}\int_a^Rf(x)\,dx=L.
$$

### A.2 Interval convergence

$$
\boldsymbol\iota(f,a)
=
\left[
\liminf_{R\to\infty}A_{f,a}(R),
\limsup_{R\to\infty}A_{f,a}(R)
\right].
$$

### A.3 Asymptotic-history representation

$$
\mathcal I(f,a)
=
\left[A_{f,a}\right]_\sim,
$$

where

$$
A\sim B
\iff
\lim_{R\to\infty}[A(R)-B(R)]=0.
$$

### A.4 Phase average

$$
\iota_\theta(f,a)
=
\lim_{U\to\infty}
\frac1{U-\theta(a)}
\int_{\theta(a)}^Uf(\theta^{-1}(u))\,du.
$$

### A.5 Coordinate-preserving phase average

$$
\iota_\theta^{(x)}(f,a)
=
\lim_{U\to\infty}
\frac{
\int_{\theta(a)}^Uf(\psi(u))\psi'(u)\,du
}{
\int_{\theta(a)}^U\psi'(u)\,du
}.
$$

### A.6 Numerical Iota inclination

For locally absolutely continuous $f$, when $\iota(f',a)$ exists finitely,

$$
\Phi_{\iota}(f;a)
=
\arctan\bigl(\iota(f',a)\bigr)
=
\arctan\left(
\lim_{R\to\infty}
\frac{f(R)-f(a)}{R-a}
\right).
$$

### A.7 Interval-valued Iota inclination

For continuous $f$, define

$$
m_-=\liminf_{R\to\infty}\frac{f(R)-f(a)}{R-a},
\qquad
m_+=\limsup_{R\to\infty}\frac{f(R)-f(a)}{R-a}.
$$

Then

$$
\boldsymbol{\Phi}_{\iota}(f;a)
=
\left[
\overline{\arctan}(m_-),
\overline{\arctan}(m_+)
\right],
$$

where $\overline{\arctan}(\pm\infty)=\pm\pi/2$.

---

## Appendix B. Oscillatory Classification Index

| Symbol or class | Meaning |
|---|---|
| $A_{f,a}(R)$ | Running average of $f$ from $a$ to $R$ |
| $C_f$ | Cluster set of the running average |
| $m_f$ | Limit inferior of the running average |
| $M_f$ | Limit superior of the running average |
| $\mathcal C_N$ | Numerical-convergence class |
| $\mathcal C_I$ | Finite interval-convergence class |
| $\mathcal C_H$ | History-valued class |
| $\theta(x)$ | Supplied phase coordinate |
| $\psi(u)$ | Inverse phase coordinate |
| $F(u)$ | Periodic phase profile |
| $g(x)$ | Amplitude function |
| $d_a(f,g)$ | Asymptotic mean-distance |
| $S_{f,a}(R)$ | Secant slope from $(a,f(a))$ to $(R,f(R))$ |
| $\Phi_{\iota}(f;a)$ | Numerical Iota inclination |
| $\boldsymbol{\Phi}_{\iota}(f;a)$ | Interval-valued Iota inclination |

---

## Appendix C. Main Classification Questions

For each function $f$, determine:

1. Is $A_{f,a}(R)$ finite and bounded?
2. Does $A_{f,a}(R)$ converge?
3. Is the result finite or extended-real?
4. Are the liminf and limsup sufficient?
5. Does the average history contain correlations?
6. Is the function periodic, quasi-periodic, or phase-structured?
7. Does the phase grow linearly, rapidly, slowly, or irregularly?
8. Does amplitude decay, remain bounded, or grow?
9. Is the calculation independent of finite starting points?
10. Is an additional phase measure being supplied?

---

## End of Paper 2
