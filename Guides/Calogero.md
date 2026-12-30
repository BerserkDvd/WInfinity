[WInfinity](../README.md) / 3 of 9

# Miura operators and the Calogero Hamiltonian

Put a Miura operator at each of $n$ points and take the vacuum expectation
value. The result is an operator in $n$ variables. It commutes with the
Hamiltonian of $n$ particles on a line that interact through the inverse
square of their distances. We will see that this property, together with a
normalization, determines the expectation values, and with them $W_{1+\infty}$ up to
null vectors.

Procházka, [arXiv:1903.10372](https://arxiv.org/abs/1903.10372), §7, obtained
the integrals of Calogero models as expectation values of products of Miura
operators for one boson. Gaiotto and Rapčák,
[arXiv:2012.04118](https://arxiv.org/abs/2012.04118), (2.15), wrote down the
Hamiltonian for particles of three kinds. Gaiotto, Rapčák and Zhou,
[arXiv:2309.16929](https://arxiv.org/abs/2309.16929), Corollary 9, computed the
correlators for one kind at every level. Their proof derives the commutator with
the Hamiltonian for one boson from an intertwining relation for Miura operators,
Theorem 16. Gaiotto and Zeng,
[arXiv:2603.08783](https://arxiv.org/abs/2603.08783), §3.3, observed that the
correlators commute with it at every level, and that this and conformal symmetry
determine them. They expected analogous statements for degenerate fields of
different types. The product of such a field and its conjugate is the integral
kernel of a Miura operator. The [next guide](DegenerateFields.md) is about these fields.

## Start with two points

Take one boson, as in the [previous guide](Miura.md), with $\varepsilon_3$ a
unit. Divide the factor $\alpha\partial-J$ by $\alpha$ and call the result
$M(x)=\partial+U_1(x)$. The two-point function of $U_1$ is $c/(x_1-x_2)^2$ with
$c=(1+\alpha)/\alpha^2=-\varepsilon_1\varepsilon_2/\varepsilon_3^2$. Therefore

$$
\langle M(x_1)M(x_2)\rangle=F_2(c)=\partial_1\partial_2+\frac{c}{(x_1-x_2)^2}.
$$

(The $U_s$ below differ from those of the previous guide by the factor
$(-1/\alpha)^s$, because the operators now begin with a power of $\partial$.)

Compare this with the Hamiltonian of two particles,

$$
\partial_1^2+\partial_2^2-\frac{2c}{(x_1-x_2)^2}=(\partial_1+\partial_2)^2-2F_2(c).
$$

In another normalization this is (3.12) in the paper of Gaiotto and Rapčák. A
translation of both points does not change $F_2(c)$. So $F_2(c)$ commutes with
$\partial_1+\partial_2$, hence with the Hamiltonian, and so do its powers. With
$x=x_1-x_2$ the square is

$$
F_2(c)^2=\partial_1^2\partial_2^2+\frac{2c}{x^2}\partial_1\partial_2
+\frac{2c}{x^3}(\partial_1-\partial_2)+\frac{c(c-6)}{x^4}.
$$

This is the correlator for two bosons. There the Miura operator
$\partial^2+U_1\partial+U_2$ is a product of two factors with independent
currents, so the expectation values multiply. In the same way $N$ bosons give
$F_2(c)^N$. The coefficient of $\partial_1^{N-s}\partial_2^{N-t}$ is the
correlator of $U_s$ at $x_1$ and $U_t$ at $x_2$, and a polynomial in $N$. Put
$\lambda$ in place of $N$ to obtain

$$
\langle U_1U_1\rangle=\frac{\lambda c}{x^2},\qquad
\langle U_1U_2\rangle=\frac{\lambda(\lambda-1)c}{x^3},\qquad
\langle U_2U_2\rangle=\frac{\lambda(\lambda-1)c(c-4\lambda+2)}{2x^4}.
$$

At $\lambda=2$ these are the coefficients of the square. For arbitrary
$\lambda$ they are coefficients of a series in decreasing powers of $\partial_1$
and $\partial_2$, and this series is what $F_2(c)^\lambda$ means. The
correlators at the level $\psi$ have $\lambda=-\varepsilon_1\varepsilon_2\psi$.
This argument is in §4.1 of the paper of Gaiotto, Rapčák and Zhou, for any number
of points and every matrix rank.

## Any number of points

For $n$ points there is one term for each set of disjoint pairs of points,

$$
F_n(c)=\sum_{\mathrm{pairings}}\ \prod_{\mathrm{pairs}}\frac{c}{(x_i-x_j)^2}
\prod_{\mathrm{others}}\partial_k .
$$

This is the correlator for one boson, by Wick's theorem. It commutes with the
rational Calogero Hamiltonian

$$
H_n(c)=\sum_i\partial_i^2-c\sum_{i\ne j}\frac{1}{(x_i-x_j)^2}.
$$

Feynman's proof of this well-known fact, published by Polychronakos,
[arXiv:1812.03843](https://arxiv.org/abs/1812.03843), also writes $F_n(c)$ as a
Gaussian average.

At the level $\psi$ the correlator is the power $F_n(c)^\lambda$, and it is the
only solution of the following problem. Call an operator

$$
A=1+\sum_{s\ne0}A_s(x)\thinspace\partial_1^{-s_1}\cdots\partial_n^{-s_n},\qquad
s\in\mathbb N^n,
$$

*normalized* if $A_s$ is a homogeneous polynomial of degree $s_1+\cdots+s_n$ in
the functions $1/(x_i-x_j)$. Look for the normalized operators $A$ such that
$A\thinspace\partial_1^\lambda\cdots\partial_n^\lambda$ commutes with $H_n(c)$.
There is exactly one, and this product is $F_n(c)^\lambda$. In Lean the operator
$A$ is called `wickPowerFactor n c lam`.

```lean
import W1Infinity.Calogero.Powers

open VertexAlgebraTools W1Infinity Calogero

example {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} (c lam : R)
    {A : VertexAlgebraTools.MultivarPsiDO n R} (hA : IsNormalized A)
    (h : CommutesWith (calogero n c) (fun _ => lam) A) :
    A = wickPowerFactor n c lam :=
  eq_wickPowerFactor_iff.mpr ⟨hA, h⟩
```

Why is there no other solution? Take the terms of highest order in the
difference of two solutions, and replace $\partial_i$ by a variable $\xi_i$.
The commutator with $\sum_i\partial_i^2$ shows that this function of $x$ and
$\xi$ is constant along the motion of free particles, $x_i\to x_i+t\xi_i$. As a
function of $x$ it is a homogeneous polynomial of positive degree in the
$1/(x_i-x_j)$, so for distinct $\xi_i$ it tends to zero for large $t$. Hence it
vanishes. See
[`eq_of_commutesWith`](../VertexAlgebraTools/DifferentialOperators/CalogeroUniqueness.lean).

## Three kinds of particles

The construction by $N$ bosons singles out $\varepsilon_3$, and
[triality](../W1Infinity/Triality.lean) turns it into the other two directions.
So one algebra contains three Miura operators, as in Gaiotto and Rapčák, §3.4. For
a unit $\varepsilon_k$ write

$$
M^{(k)}(x)=\partial^{\lambda_k}+U^{(k)}_1(x)\partial^{\lambda_k-1}
+U^{(k)}_2(x)\partial^{\lambda_k-2}+\cdots,\qquad
\lambda_k=-\sigma_3\psi/\varepsilon_k .
$$

(In Lean the directions 1, 2, 3 are the elements `0`, `1`, `2` of `Fin 3`.) Now
choose a direction $k_i$ at every point. The correlator of the operators
$M^{(k_i)}(x_i)$ commutes with

$$
\sum_i\varepsilon_{k_i}\partial_i^2
+\sum_{i\ne j}\frac{\sigma_3}{\varepsilon_{k_i}\varepsilon_{k_j}}\frac{1}{(x_i-x_j)^2},
$$

and it is the only normalized operator with the exponents $\lambda_{k_i}$ that
does ([`eq_miuraCorrelator_iff`](../W1Infinity/Calogero/SphereCorrelators.lean)).
The level enters only through the exponents. If all directions are equal, the
Hamiltonian is $\varepsilon_kH_n(c_k)$ with $c_k=-\sigma_3/\varepsilon_k^3$. If
only the first two directions occur, it is, up to the factor $-\varepsilon_1$,
the rational limit of the deformed Calogero operator (4) in Sergeev and Veselov,
[arXiv:math-ph/0303025](https://arxiv.org/abs/math-ph/0303025), with the parameter
$\varepsilon_2/\varepsilon_1$. They attribute (4) to Sergeev and its rational
limit to Berest and Yakimov.

The correlator commutes with this operator because of the field $V$ of weight
three, which triality fixes. Its mode $V_{(0)}$ annihilates the vacuum, and no
vector $V_{(0)}v$ has a component along the vacuum. On $M^{(k)}(x)$ the mode acts
by the commutator with $-\varepsilon_k\partial^2$, up to terms with the
derivative of the current $J$. In a correlator one moves the contour integral of
$J$ to the other points, and this gives the potential. The action of the mode on
Miura operators goes back to Gaiotto and Rapčák, (2.43) and (3.10), and the
conclusion for one boson follows from (8.10) in the paper of Gaiotto, Rapčák and
Zhou.

## Composition is the coproduct

If two operators commute with the Hamiltonian, so does their composition. The
Hamiltonian does not know the level. The composition of two normalized operators
is normalized, and the exponents add. So by uniqueness the correlator at the level
$\psi+\chi$ is the composition of the correlators at the levels $\psi$ and
$\chi$ ([`miuraCorrelator_add'`](../W1Infinity/Calogero/Coproduct.lean)). In the
algebra this is the coproduct, which multiplies the Miura operators of the two
factors,

$$
\Delta M^{(k)}(x)=M^{(k)}(x)\otimes M^{(k)}(x),\qquad k=1,2,3.
$$

On the right the operators are composed. For $k=3$ this is the usual definition.
It is "far from obvious, but true", in the words of Gaiotto and Rapčák, §3.4,
that the algebra with this coproduct is invariant under permutations of the
$\varepsilon_i$. In Lean see `triality_coprod` and `coprod_miuraCoeff`. The theorem
`miuraCorrelator_add` derives the composition of the correlators from the coproduct.

## Recover the algebra

Take any vertex algebra with a linear functional, which defines correlators, and
with fields $U_s$ for $s\ge1$. Form the operators
$U(x)=\partial^\lambda+U_1(x)\partial^{\lambda-1}+\cdots$. Suppose that for
every $n$ the correlator of $n$ of them is normalized and commutes with
$H_n(c)$. Write $c=\beta(\beta-1)$ and assume that $\beta$ and $\beta-1$ are
units. Then the correlators are those of $W_{1+\infty}$ with the parameters
$(\varepsilon_1,\varepsilon_2,\varepsilon_3)=(\beta,1-\beta,-1)$ and
$\lambda=c\psi$. In the algebra that the $U_s$ generate, a null vector is a vector
$v$ such that the functional vanishes on $b_{(n)}v$ for all $b$ in this algebra and
all $n$. Correlators determine the products of the fields up to null vectors. So
the fields $U_s$ generate $W_{1+\infty}$, once the null vectors are divided out on
both sides.

Take a graded algebra without negative weights, with only the vacuum in weight
zero, and fields $U_s$ of weight $s$. Then the vacuum correlators are
[automatically normalized](../W1Infinity/Calogero/Reconstruction.lean), and only the
commutator is left as a condition. In general the normalization cannot be left out.
Let $F_n(c;t)$ be $F_n(c)$ with $\partial_i+t$ in place of $\partial_i$, for a
constant $t\ne0$. Then $F_n(c;t)F_n(c)^{-1}$ commutes with $H_n(c)$ as well. It is a
correlator in a tensor product, with $\lambda=0$. But for $\lambda=0$ the
correlators of $W_{1+\infty}$ are trivial. This example is not part of the library.

As an example, take two algebras with the same $\varepsilon_i$ and multiply their
Miura operators in the tensor product. The correlators compose, so the products
generate the algebra whose level is the sum of the levels, up to null vectors. This
argument does not need the formula for the coproduct.

```lean
import W1Infinity.Calogero.Reconstruction

open VertexAlgebraTools W1Infinity W1Inf Calogero
open scoped TensorProduct

example {R : Type*} [CommRing R] [Algebra ℚ R] {β : R}
    (h₀ : IsUnit β) (h₁ : IsUnit (β - 1)) (ψ χ : R)
    (ω : W1Inf R β (1 - β) ψ ⊗[R] W1Inf R β (1 - β) χ →ₗ[R] R)
    (hω : ∀ x y, ω (x ⊗ₜ y) = vacCoeff R β (1 - β) ψ x * vacCoeff R β (1 - β) χ y) :
    GeneratesSimpleQuotient β (1 - β) (ψ + χ) ω
      (operatorComposition (β * (β - 1) * ψ) (tgen β (1 - β) ψ) (tgen β (1 - β) χ)) := by
  have h := (hasCalogeroCorrelators_tgen β ψ).tensor (hasCalogeroCorrelators_tgen β χ) hω
  rw [← mul_add] at h
  exact h.generatesSimpleQuotient h₀ h₁
```

[Previous · Miura](Miura.md) · [Next · Degenerate fields](DegenerateFields.md)
