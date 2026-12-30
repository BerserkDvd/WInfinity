[WInfinity](../README.md) / 2 of 9

# The Miura construction and recognition

Why does a product of $N$ first-order operators lead to an algebra with
one generator at **every** positive spin? Two facts make this possible.
At fixed weight the finite algebras eventually have the same basis labels.
In those coordinates their products depend polynomially on $N$.

The realization of the W-algebra $W_N$ by such a product is due to Fateev and
Lukyanov, Int. J. Mod. Phys. A 3 (1988) 507. It is called the quantum Miura
transformation. Procházka, [arXiv:1411.7697](https://arxiv.org/abs/1411.7697),
§3, studied the operator products of the coefficients and their continuation
in $N$. Linshaw, [arXiv:1710.02275](https://arxiv.org/abs/1710.02275),
constructed the universal algebra with two parameters, without the current.
Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929),
§4, constructed it with the current, from Miura operators, for every matrix rank.
Here the matrix rank is one.

## Multiply two factors first

Let $\alpha$ be an element of a commutative $\mathbb Q$-algebra. Take
currents $J_i$ of level $1+\alpha$ whose mixed singular products vanish, and
put $D=\alpha\partial$. We place coefficients on the left, with
$Df=fD+\alpha\partial f$. Thus

$$
(D-J_0)(D-J_1)=D^2-(J_0+J_1)D+{}:J_0J_1:-\alpha\partial J_1 .
$$

The derivative falls on the current **to the right**. Write the product of
$N$ factors as $\sum_{s=0}^N(-1)^s U_s D^{N-s}$, with $U_0=\mathbf1$.
[`FiniteMiura.basis`](../W1Infinity/Construction/FiniteMiura.lean) consists
of ordered products of derivatives of $U_1,\ldots,U_N$. At weight two and
$N\geq2$ the labels give $\partial U_1$, $:U_1U_1:$ and $U_2$. At $N=1$
the last label is absent. Splitting the factors into two consecutive blocks
gives the coproduct of Procházka, §3.8. It is
[injective](../W1Infinity/Construction/FiniteCoproduct.lean).

Procházka's (67) has the coefficients on the left as well. Gaiotto, Rapčák
and Zhou take the same product of factors, but in their
[(3.4)](https://arxiv.org/html/2309.16929v3#S3.E4) the powers of $D$ stand
to the left of the coefficients $W^{(s)}$. Moving them to the right gives

$$
U_s=\sum_{j=0}^s(-1)^j\binom{N-s+j}{j}(\alpha\partial)^jW^{(s-j)},\qquad
W^{(0)}=\mathbf1 .
$$

For example $U_1=W^{(1)}$ and $U_2=W^{(2)}-(N-1)\alpha\partial W^{(1)}$.
The two families generate the same algebra.

## Continue the rank, then remove the denominators

Fix two basis words and a mode $n$. If their weights are $p,q$, the output
has weight $p+q-n-1$. For $N$ at least the maximum of these three weights
every relevant label fits. The [structure constants](../W1Infinity/Construction/Interpolation/Constants.lean)
are polynomials in $\alpha$ and the rank variable $\lambda$, evaluated at
$\lambda=N$. An identity between these polynomials that holds at every
sufficiently large integer rank holds identically. This is how the
[vertex identities](../W1Infinity/Construction/Interpolation/Continuation.lean)
survive continuation in the rank. For every matrix rank the polynomiality is
Proposition 4.4.3 of Gaiotto, Rapčák and Zhou, and the universal algebra is
their Theorem 6.

Write $\varepsilon_3=-\varepsilon_1-\varepsilon_2$. For units
$\varepsilon_1,\varepsilon_2$ set

$$
\alpha=\varepsilon_3/\varepsilon_1,\qquad
\lambda=-\varepsilon_1\varepsilon_2\psi,\qquad
u_s=\varepsilon_1^{s-1}\varepsilon_2^{-1} U_s\quad(s\geq1).
$$

For singular products of generators, [divisibility and symmetry](../W1Infinity/Integral/Normalized.lean)
allow denominators to be cleared by powers of either root separately.
In the polynomial ring the two variables are relatively prime. The
[integral form](../W1Infinity/Integral/Lattice.lean) therefore has polynomial
products. Base change gives [`W1Inf R ε₁ ε₂ ψ`](../W1Infinity/Definition.lean)
even if all parameters vanish. At such points one specializes the polynomial
answer, without evaluating the fractions above. Gaiotto, Rapčák and Zhou,
[§4.6](https://arxiv.org/html/2309.16929v3#S4.SS6), have an integral form for
every matrix rank. They rescale by $\varepsilon_1^{s-1}$ alone and use the
parameter $\lambda/\varepsilon_1=-\varepsilon_2\psi$. The form here also
divides by $\varepsilon_2$ and uses the level $\psi$.

## Go back to two bosons

At level $\psi=N\kappa_3$ with $\kappa_3=-1/(\varepsilon_1\varepsilon_2)$
and both roots units, `toFock` realizes the finite quotient in $N$ bosons of
level $\kappa_3$. In this normalization $J=u_1$ is their sum.
The index of `gen` starts at zero. Thus `gen … 2` is the Miura
coefficient $u_3$. At $N=2$ the operator has order two, so this
coefficient vanishes in the quotient.

```lean
import W1Infinity.Truncation

open VertexAlgebraTools W1Infinity W1Inf

example {R : Type*} [CommRing R] [Algebra ℚ R] (a b : Rˣ) :
    toFock a b 2 (gen (a : R) b _ 2) = 0 :=
  toFock_gen_eq_zero a b 2 le_rfl
```

In fact [`toFock_eq_zero_iff`](../W1Infinity/Truncation.lean) describes the
whole kernel in basis coordinates. It is spanned by words using a generator
of spin greater than $N$. The vanishing of $u_3$ still allows weight-three
states such as $\partial^2J$.

Three weight-three fields play different roles in the library.

* $u_3$ is the coefficient tested in the example.
* [`spin3`](../W1Infinity/Spin3.lean) is a corrected field $V$ with
  $J_{(1)}V=2T$. Together with $J,T$ it [generates the full algebra](../W1Infinity/Generation.lean)
  if we allow singular products. Strong generation uses derivatives and
  normally ordered products and requires the full tower.
* At a unit level, [`primaryW`](../W1Infinity/WInfty.lean) subtracts
  current terms from $V$ to give a primary field $W$ in the commutant.
  It is this $W$ that enters the comparison with Linshaw.

## Recognizing an algebra given in other coordinates

For a unit $\psi$, [decoupling](../W1Infinity/WInfty.lean) splits off
the Heisenberg algebra. The commutant $W_\infty$ has stress tensor
$T'=T-{}:JJ:/(2\psi)$, central charge $c'=c-1$ and a primary field $W$
of weight three. Here $c=-\sigma_2\psi-\sigma_3^2\psi^3$, with $\sigma_i$
the elementary symmetric polynomials in the three roots.

[`W1Inf_uniqueness`](../W1Infinity/UniquenessU1.lean) starts with an
abstract vertex algebra over an algebraically closed field of characteristic
zero. The inputs are a conformal vector $\omega$, a primary current $a$ at
nonzero level $\kappa$, and a primary $w$ of weight three commuting with $a$.
One needs a charge conjugation sending $(a,\omega,w)$ to $(-a,\omega,-w)$
and an ordered derivative-word basis on $a$, $\omega-{}:aa:/(2\kappa)$,
$w$, $w_{(1)}w$, $w_{(1)}(w_{(1)}w)$ and so on. Every list of
letters must occur among the basis labels up to permutation.

These hypotheses constrain the low products to the form
[`WInfinityOPE`](../W1Infinity/VertexAlgebra/WInfinityOPE.lean) with constants $\mu,\rho$.
If $\rho\ne0$, one solves for the parameters and rescales the current.
The OPE relations give the map and the basis gives the isomorphism.
For two members already in the family the question is different.
[Conformal equivalence](../Examples.md#which-parameters-determine-the-conformal-algebra)
uses $c'$, $\mu/\rho$ and the square class of the unit level. The ratio
still makes sense at $\mu=0$.

Linshaw, [arXiv:1710.02275](https://arxiv.org/abs/1710.02275), starts his
construction with the same charge conjugation and the same generators $w$,
$w_{(1)}w$ and so on, without the current (§5). He proves that the universal
algebra is unique (§1.2 and Theorem 5.1). His Theorem 5.2 recognizes its simple
quotients. They are the simple vertex algebras generated by a Virasoro field
and a primary field of weight three whose low operator products are those of
the universal algebra. In the theorem above the algebra also contains the
current, and a basis is assumed in place of simplicity and the given products.
Linshaw's parameter $\lambda$ corresponds to $\rho/\mu$ when $\mu$
is invertible. The [parameter dictionary](../Reference.md#linshaws-coordinate)
derives the principal curve and explains what happens at $\mu=0$.

[Previous · Free fields](FreeFields.md) · [Next · The Calogero Hamiltonian](Calogero.md)
