[WInfinity](../README.md) / 4 of 5

# Plane partitions and corner modules

A corner quotient can be specified by one forbidden box. Its first relation
occurs at a weight one can compute by counting boxes. The representation
theory explains why exactly those basis vectors disappear.

Modules with bases of plane partitions, also without a given box, were
constructed by Feigin, Jimbo, Miwa and Mukhin,
[arXiv:1110.5310](https://arxiv.org/abs/1110.5310), for the quantum toroidal
algebra of $\mathfrak{gl}_1$.

The corner algebras $Y_{L,M,N}$ are due to Gaiotto and Rapčák,
[arXiv:1703.00982](https://arxiv.org/abs/1703.00982), who define them by a
[BRST reduction](BRST.md). They conjecture that plane partitions without one
box count the states of the algebra (§9.3) and, with three asymptotic
diagrams, the states of its modules (§9.4). Procházka and Rapčák,
[arXiv:1711.06888](https://arxiv.org/abs/1711.06888), described the quotients of
$W_{1+\infty}$ by a forbidden box (§2.2) and conjectured that they are the corner
algebras (§2.3). In this guide a corner algebra is the image of $W_{1+\infty}$ in
free fields. The next guide compares the two definitions.

## A calculation without any fields

A [plane partition](../W1Infinity/Boxes/PlanePartition.lean) is a finite
lower set in $\mathbb N^3$ with the coordinatewise order. The first box is
$(0,0,0)$, often called $(1,1,1)$ in the literature. To include
$b=(L,M,N)$ we must include the entire cuboid below it, of volume
$(L+1)(M+1)(N+1)$. For example, excluding $(1,1,0)$ first removes a
partition of size four, the square in the bottom layer.

```lean
import W1Infinity.Boxes.PlanePartition

open W1Infinity PlanePartition

example {π : PlanePartition} {b : Box} (h : b ∈ π.boxes) :
    (b 0 + 1) * (b 1 + 1) * (b 2 + 1) ≤ π.size := by
  have bound : (cuboid b).size ≤ π.size :=
    Finset.card_le_card (cuboid_le_iff.mpr h)
  rwa [size_cuboid] at bound
```

## From box weights to a basis

For the remaining results fix a field $K$ containing $\mathbb Q$.
Suppose $\varepsilon_1,\varepsilon_2$ are linearly independent over
$\mathbb Q$ and $\varepsilon_3=-\varepsilon_1-\varepsilon_2$. Equivalently,
for $\varepsilon_1\ne0$ the ratio $\Psi=-\varepsilon_2/\varepsilon_1$
lies outside $\mathbb Q$. Set $\sigma_3=\varepsilon_1\varepsilon_2\varepsilon_3$.

For $b=(L,M,N)$ the spectral weight is
$h_b=L\varepsilon_1+M\varepsilon_2+N\varepsilon_3$.
Lean numbers the coordinates from zero, so `b 0` is $L$, `b 1` is $M$
and `b 2` is $N$. Adding $(1,1,1)$ preserves the weight because the
three roots sum to zero. Independence implies that these are the only
collisions. A lower set occupies an initial segment of each diagonal, so
the **multiset** of weights determines the partition. Compare this with the
conformal weight of a vacuum state, which is just the number of boxes.

At any level $\psi$ the [vacuum basis](../W1Infinity/Boxes/VacuumBasis.lean)
has one state $v_\pi$ for every plane partition. The eigenvalue of
$1+\sigma_3\sum_{j\ge0}\psi_j u^{-j-1}$ on this state is the expansion at
infinity of

$$
\frac{u+\sigma_3\psi}{u}
\prod_{b\in\pi}\prod_{i=1}^3
\frac{u-h_b+\varepsilon_i}{u-h_b-\varepsilon_i}.
$$

The raising operators add boxes and the lowering operators remove them.
The proof first constructs states where the addable residues do not vanish.
At algebraically independent parameters, comparing with the ordered word
basis gives MacMahon's count. Comparing dimensions with the simple quotient
then proves simplicity whenever all $\sigma_3\psi+h_b$ are nonzero.
A [change of level](../W1Infinity/Boxes/LevelChange.lean) intertwining the
raising operators transports the states even to exceptional levels.

## Why a box becomes forbidden

Set $\sigma_3\psi=-h_b$ for $b=(L,M,N)$. The removal amplitude at $b$
vanishes. Raising never removes $b$, so the states containing $b$ span an
invariant space.

Free bosons come in three kinds. One of kind $i$ has level
$-\varepsilon_i/\sigma_3$, so $\psi$ is now the sum of the levels of $L$, $M$
and $N$ bosons of the three kinds. Since $W_{1+\infty}$ is symmetric in the
three roots, it has a realization in bosons of each kind, and the
[coproduct](../W1Infinity/Corner.lean) combines the three. The image is
$Y_{L,M,N}$. The [ideal theorem](../W1Infinity/Boxes/Ideals.lean) and
[`ker_corner`](../W1Infinity/Boxes/CornerKernel.lean) identify the invariant
space with the kernel of this map. The surviving basis counts partitions
avoiding $b$. Our cuboid gives the unique first excluded state up to scale,
in the weight that Gaiotto and Rapčák expect (§9.2.3).

Shifting $b$ by $(1,1,1)$ leaves the level fixed but changes the ideal.
For example $Y_{0,0,0}$ and $Y_{1,1,1}$ both have level zero. The first
has only the vacuum, while the second loses its first state at weight eight.

[Finite strong generation](../W1Infinity/Boxes/StrongGenerators.lean)
holds precisely for $LMN=0$. Then the least number of strong generators is
$(L+1)(M+1)(N+1)-1$. Procházka and Rapčák,
[arXiv:1808.08837](https://arxiv.org/abs/1808.08837), §4.3, proposed this
number for all labels, assuming that the generator of the next spin has a
nonzero coefficient in the first relation. For a zero label and generic
$\Psi$ it is a theorem of Creutzig and Linshaw,
[arXiv:2005.10234](https://arxiv.org/abs/2005.10234), Theorems 6.1 and 7.1.
For three positive labels the coefficient of every generator $u_s$ in every
relation is zero, and no finite set of fields generates strongly. With all
products allowed, three fields generate every corner algebra.

## Three asymptotic diagrams

Thicken the three axes by Young diagrams $\Lambda_1,\Lambda_2,\Lambda_3$.
The resulting union of infinite legs contains $x$ when at least one of
$(x_2,x_3)\in\Lambda_1$, $(x_3,x_1)\in\Lambda_2$, $(x_1,x_2)\in\Lambda_3$
holds. A partition with these asymptotics adds only finitely many boxes.

For the corresponding [irreducible highest weight module](../W1Infinity/Boxes/DegenerateModules.lean),
the distance in conformal weight above the highest state counts the added
boxes. None of the added boxes may have weight $-\sigma_3\psi$.
[`exists_corner_module_iff`](../W1Infinity/Boxes/CornerModules.lean)
says this module descends to $Y_{L,M,N}$ exactly when $b$ lies outside the
legs. The basis excludes the first box on the whole diagonal of $b$ outside
the legs. For $LMN=0$ and admissible legs that box is $b$ itself, and the
states are counted as Gaiotto and Rapčák conjecture for the modules of
[line operators](BRST.md#modules-from-line-operators). For three
positive labels it can occur earlier. This explains why simply excluding
$b$ in the vacuum basis and passing to an irreducible module are different
operations.

The modules of Feigin, Jimbo, Miwa and Mukhin for the quantum toroidal algebra
have the same bases, with three asymptotic diagrams (Theorem 3.1) and without the
first box on a diagonal outside the legs (Proposition 3.2). Bershtein, Feigin and
Merzon, [arXiv:1512.08779](https://arxiv.org/abs/1512.08779), computed the
characters for a forbidden box with a zero coordinate. For the box action of the
affine Yangian see Procházka,
[arXiv:1512.07178](https://arxiv.org/abs/1512.07178), §§4.3–4.4. In §5.1 he
conjectured for generic parameters that $W_{1+\infty}$ has such modules for all
triples of diagrams, and that their characters are given, up to normalization, by
the topological vertex of Aganagic, Klemm, Mariño and Vafa,
[arXiv:hep-th/0305132](https://arxiv.org/abs/hep-th/0305132). Okounkov, Reshetikhin
and Vafa, [arXiv:hep-th/0309208](https://arxiv.org/abs/hep-th/0309208), §3, showed
that this vertex counts plane partitions with three asymptotic diagrams.

The free-field description of corners is in §3 of Procházka and
Rapčák, [arXiv:1808.08837](https://arxiv.org/abs/1808.08837). Algebras of this
kind had been defined earlier by screening operators. See
[where the results come from](../Reference.md#where-the-results-come-from).

[Examples](../Examples.md#what-determines-a-box-configuration) treats
the model and specialization in the level separately. To test whether
a highest weight module descends to a corner, see [zero modes](ZeroModes.md).

[Previous · Yangian](Yangian.md) · [Next · BRST and triality](BRST.md)
