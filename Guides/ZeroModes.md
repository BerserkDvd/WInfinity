[WInfinity](../README.md) / Further reading after [plane partitions and corners](Boxes.md)

# Zero modes and corner highest weights

How can we tell whether a relation in the vacuum algebra holds on an
entire irreducible highest weight module? The answer for a corner uses
polynomials that can be read off on a single highest weight vector.

## A scalar from each state

Work over a field $K$ of characteristic zero. Fix $\varepsilon_1,\varepsilon_2,\psi$
in $K$ and a nonzero highest weight vector $v$. Let $\omega_s$ be the
eigenvalue of the zero mode of the generator $u_{s+1}$. In vertex algebra
indexing the zero mode of a state $x$ of weight $d$ is $x_{(d-1)}$.
Thus the current uses index $0$ and the stress tensor uses index $1$.

The [zero-mode polynomial](../W1Infinity/Yangian/Level/ZeroModes.lean)
$P_x$ satisfies

$$
x_{(d-1)}v=P_x(\omega)v,\qquad
\deg P_x\le d \quad\text{when }\deg\omega_s=s+1.
$$

The proof expands a word in the generators by the iterate formula.
Modes that lower degree kill $v$. A generator zero mode gives a factor
$\omega_s$, and commuting the remaining modes produces states of lower
weight. Induction gives the degree bound. In Lean, `zeroModePoly` returns
the polynomial and `zeroMode` evaluates it at $\omega$.

## Compute a double current

For $J=u_1$, normal ordering gives $P_{J_{(-1)}x}(\omega)=\omega_0 P_x(\omega)$.
Starting with the vacuum, the two current insertions below give
$P_{{:JJ:}}(\omega)=\omega_0^2$. This calculation works even at level zero.

```lean
import W1Infinity.Yangian.Level.ZeroModes

open VertexAlgebraTools W1Infinity W1Inf VertexSuperAlgebra

example {K : Type*} [Field K] [Algebra ℚ K] (a b ψ : K) (ω : ℕ → K) :
    zeroMode a b ψ ω
      (prod (𝕜 := K) (-1) (J a b ψ) (prod (𝕜 := K) (-1) (J a b ψ) (vac K))) =
        (ω 0) ^ 2 := by
  rw [zeroMode_modeJ, zeroMode_modeJ, zeroMode_vac, mul_one, pow_two]
```

## Does the module descend?

Now suppose $\varepsilon_1,\varepsilon_2$ are linearly independent over
$\mathbb Q$. Put $\varepsilon_3=-\varepsilon_1-\varepsilon_2$,
$\sigma_3=\varepsilon_1\varepsilon_2\varepsilon_3$, and choose
$N=(N_1,N_2,N_3)\in\mathbb N^3$ with
$\sigma_3\psi+\sum_i N_i\varepsilon_i=0$. Let $I_N$ be the kernel of
the corner map.

* For **any** highest weight module with vector $v$, if $I_N$ acts by zero,
  then $P_x(\omega)=0$ for every $x\in I_N$.
* For an **irreducible** module the converse holds
  (`boxIdeal_le_annihilator_iff_zeroMode`). A functional supported in
  degree zero detects the zero modes on $v$. The commutator formula
  moves modes past elements of $I_N$ while keeping the commutator
  inside the ideal. Irreducibility then gives annihilation on the module.

## Which polynomials come from the kernel?

To compare with the boson description, first convert the generator
weights $\omega_s$ to the Yangian eigenvalues $p_n$ using
[`highestPsi ε₁ ε₂ ψ ω n`](../W1Infinity/Yangian/HighestWeight/HighestModule.lean).
For example, $p_0=\psi$ and $p_1=\omega_0$. The series to factor is
$F(u)=1+\sigma_3\sum_{n\ge0}p_n u^{-n-1}$.

If **at least one $N_i$ is zero**, `exists_zeroModePoly_eq_iff` says
that the polynomials $P_x$ for $x\in I_N$ are exactly those vanishing
at every weight $\omega$ for which

$$
F(u)=\prod_{i=1}^3\prod_{j=1}^{N_i}
\frac{u-z_{ij}-\varepsilon_i}{u-z_{ij}},\qquad z_{ij}\in K.
$$

One implication uses Fock modules, and the converse uses interpolation
on diagrams with one infinite leg. This criterion uses positions in
$K$ itself. Over an algebraically closed field, the common zeros of the
kernel polynomials are the boson weights for **all** triples. Knowing
the common zeros alone does not establish the vanishing ideal equality
for three positive labels.

Import `W1Infinity.Boxes.Corners.ZeroModeIdeal` for the
[two criteria](../W1Infinity/Boxes/Corners/ZeroModeIdeal.lean). Procházka and Rapčák,
[arXiv:1808.08837](https://arxiv.org/abs/1808.08837),
[§4.1](https://arxiv.org/html/1808.08837v1#S4.SS1) and
[§4.3](https://arxiv.org/html/1808.08837v1#S4.SS3), explain how null states
restrict the highest weights of a corner. They conjecture in
[§4.4](https://arxiv.org/html/1808.08837v1#S4.SS4) that the product formula
for $F$ describes all of these weights. For independent
$\varepsilon_1,\varepsilon_2$ and algebraically closed $K$ this is the
statement on common zeros above.

The zero modes act on highest weight vectors through Zhu's algebra. Linshaw,
[arXiv:1710.02275](https://arxiv.org/abs/1710.02275), Theorem 5.4, proved that for
the universal $W_\infty$ it is a polynomial algebra, so it is commutative for every
quotient. Procházka and Rapčák use this in §4.1. Zhu's algebra is not defined in the
library, so the remark on it in the Lean file is not formalized.

[Parameter dictionary](../Reference.md) · [Corner modules](../Companion.md#corner-modules-and-asymptotic-diagrams)
