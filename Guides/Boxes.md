[WInfinity](../README.md) / 6 of 9

# Plane partitions and corner modules

A corner quotient can be specified by one forbidden box. Its first relation
occurs at a weight one can compute by counting boxes. The representation
theory explains why exactly those basis vectors disappear.

The first sections describe the vacuum module and the corner algebras. Then infinite legs along the three axes give further
modules, and a theorem says which of them belong to a corner algebra. The last two sections are about the conjugates of
these modules, with the signs of $J$ and of the field of spin three changed: for which levels they are induced from the
[algebra of M2 branes](Yangian.md), and how many states the inducing modules have. The results on modules assume that
$\varepsilon_2/\varepsilon_1$ is irrational.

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

At any level $\psi$ the [vacuum basis](../W1Infinity/Boxes/Corners/VacuumBasis.lean)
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
A [change of level](../W1Infinity/Boxes/Annihilators/LevelChange.lean) intertwining the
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
$Y_{L,M,N}$. The [ideal theorem](../W1Infinity/Boxes/Annihilators/Ideals.lean) and
[`ker_corner`](../W1Infinity/Boxes/Corners/CornerKernel.lean) identify the invariant
space with the kernel of this map. The surviving basis counts partitions
avoiding $b$. Our cuboid gives the unique first excluded state up to scale,
in the weight that Gaiotto and Rapčák expect (§9.2.3).

Shifting $b$ by $(1,1,1)$ leaves the level fixed but changes the ideal.
For example $Y_{0,0,0}$ and $Y_{1,1,1}$ both have level zero. The first
has only the vacuum, while the second loses its first state at weight eight.

[Finite strong generation](../W1Infinity/Boxes/Corners/StrongGenerators.lean)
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

For the corresponding [irreducible highest weight module](../W1Infinity/Boxes/Modules/DegenerateModules.lean),
the distance in conformal weight above the highest state counts the added
boxes. None of the added boxes may have weight $-\sigma_3\psi$.
[`exists_corner_module_iff`](../W1Infinity/Boxes/Corners/CornerModules.lean)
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

## Conjugate modules and induction

Keep $\varepsilon_1,\varepsilon_2$ linearly independent over $\mathbb Q$. Let $P$ be an irreducible module of the last
section, with three diagrams and the level $\psi$. The algebra $W_{1+\infty}$ has the automorphism $J\mapsto-J$,
$T\mapsto T$, $V\mapsto-V$, where $V$ is the field of spin three. Compose the action on $P$ with it. The result is the
*conjugate* module $P^{\ast}$, on the same space. Gaiotto and Rapčák, [arXiv:2012.04118](https://arxiv.org/abs/2012.04118), §4,
call these modules anti-fundamental.

Put $\delta=\sigma_3\psi$ and $H=\mathbb Z\varepsilon_1+\mathbb Z\varepsilon_2$. Let $F(u)$ be the eigenvalue of
$1+\sigma_3\sum_{j\ge0}\psi_ju^{-j-1}$ on the highest weight vector $v$ of $P$. In $P^{\ast}$ the eigenvalue on $v$ is
$1/F(-u-\delta)$ ([DualModules](../W1Infinity/Boxes/Modules/DualModules.lean)). Gaberdiel, Li, Peng and Zhang proposed this
formula, [arXiv:1711.07449](https://arxiv.org/abs/1711.07449), (3.18). To evaluate it, cut the union of the legs into
infinite rows. Then $1/F(-u-\delta)$ is the function $(u+\delta)/u$ of the vacuum times a factor $1/R_i(-u-\delta-h)$ for each
row. Here $i$ is the direction of the row, $h$ is the weight of its first box, and

$$
 R_i(t)=\frac{t(t+\varepsilon_i)}{(t-\varepsilon_j)(t-\varepsilon_k)}
 \qquad (\lbrace i,j,k\rbrace=\lbrace 1,2,3\rbrace).
$$

So there are **two kinds of positions**. The weights of ordinary boxes lie in $H$. The zeros and poles of the factors of the
rows lie in $-\delta+H$. Gaberdiel, Li and Peng, [arXiv:1807.11304](https://arxiv.org/abs/1807.11304), §3, described the states of
$P^{\ast}$ by boxes at both kinds of positions for one row, and Gaiotto and Rapčák, §4.3, for three diagrams.

Let $\mathsf Y$ be the affine Yangian and $\mathsf A$ the algebra of M2 branes, as in [guide 5](Yangian.md). They act on
$P^{\ast}$. Let $U=\mathsf Av$ be the space that $\mathsf A$ generates from $v$. The map

$$
 \mathsf Y\otimes_{\mathsf A[\psi_0]}U\longrightarrow P^{\ast},\qquad y\otimes w\longmapsto yw
$$

is surjective. It is an isomorphism if and only if $\delta\notin H$
([`leg_induction`](../W1Infinity/Boxes/Induction/Theorems.lean)). So $P^{\ast}$ is induced from $U$ exactly if $\psi$ is not the
level of a corner algebra. Gaiotto and Rapčák suggested that such modules are induced from modules of $\mathsf A$
(§1.2, footnote 9). They also expected that the two kinds of boxes interact at the levels of the corner algebras (§4.4,
footnote 15).

The proof has two parts.

* Let $\delta\notin H$. Then the vacuum module of the level $\psi$ is irreducible, and $P^{\ast}$ is a submodule of its tensor
  product with the conjugate module for the same diagrams at the level zero. There the raising operators act on the
  first factor, up to terms of higher degree in the second one. So take words in the raising operators that create a basis
  from the vacuum, and apply them to a basis of $U$. The results are linearly independent. By the right basis of
  $\mathsf Y$ the induced module has no more states than that.
* Let $\delta\in H$. Then $\delta=-h_b$ for a box $b$ outside the legs. Take the first such box on its diagonal. The states
  of $P^{\ast}$ are counted by the configurations without $b$. In
  [some degree](../W1Infinity/Boxes/Induction/CornerDeficit.lean) there are fewer of them than states of the induced module.

**Example.** Take $\varepsilon_1=1$, $\varepsilon_2=\sqrt2$ and empty diagrams. Then $\sigma_3=-2-\sqrt2$, and $v$ spans $U$. At
the level $1/2$ the number $\delta=-1-\sqrt2/2$ lies outside $H$. At the level $1/(2+\sqrt2)$ one has $\delta=-1$, so the box
$(1,0,0)$ is forbidden. Of the three ways to add a second box to the first one, only $(0,1,0)$ and $(0,0,1)$ are left. So
$P^{\ast}$ has two states in degree two, and the induced module has three.

## The states of the inducing module

Measure the degree of a state of $U$ by its conformal weight minus the one of $v$. The number of states of degree $d$ is the
number of labelled box configurations of Pandharipande and Thomas, [arXiv:0709.3823](https://arxiv.org/abs/0709.3823), §2.5, of
length $d$, for the three diagrams ([`leg_pt_character`](../W1Infinity/Boxes/Induction/Theorems.lean)). In these
configurations a box that lies in all three legs can carry a label in $\mathbb P^1$, and labelled neighbours have the same
label. If the rules leave the label of a connected set of boxes free, this set gives a factor of two, the Euler
characteristic of $\mathbb P^1$ ([definition](../W1Infinity/Boxes/Counting/PTDiagrams.lean)). The theorem holds at every level, also at
the levels of the corner algebras. Gaiotto and Rapčák, §4.4, suggested that the configurations describe modules of
$\mathsf A$. For two or three nonempty diagrams the theorem compares only the numbers. The library does not construct a basis of
$U$ that is labelled by the configurations.

If $\delta\notin H$, the character of $P^{\ast}$ is the one of $U$ times the series $\prod_{d\geq1}(1-q^d)^{-d}$ of the
plane partitions, as Gaiotto and Rapčák state in (4.29). The library proves the identity between the two counts with
invariant subspaces of commuting triples over finite fields. The [reference](../Reference.md#the-three-leg-count) names the
geometric and combinatorial proofs.

Now let only one diagram $\Lambda$ be nonempty. Then $U$ has a basis labelled by the reverse plane partitions of the shape
$\Lambda$ ([`one_leg_basis`](../W1Infinity/Boxes/Induction/Theorems.lean)). These are the fillings of the cells with nonnegative
integers that increase weakly along rows and columns. The degree is the sum of the integers. Gaiotto and Oh,
[arXiv:1907.06495](https://arxiv.org/abs/1907.06495), §4.3, describe modules of $\mathsf A$ with such bases, with the eigenvalues
(4.18) and the highest weights (4.20). Each cell of hook length $h$ contributes the factor $(1-q^h)^{-1}$ to the character. This
formula for reverse plane partitions is due to R. P. Stanley, Stud. Appl. Math. 50 (1971) 259, Proposition 18.3, and A. P.
Hillman and R. M. Grassl, J. Combin. Theory Ser. A 21 (1976) 216, gave a bijective proof. For a row of two cells the character
is $1/((1-q)(1-q^2))$. The two fillings of degree two are $(0,2)$ and $(1,1)$.

At every level the action of $\mathsf A$ on $U$ factors through an action on functions of finitely many particles, by the
operators (2.15) of Gaiotto and Rapčák. There are as many particles of the kind $i$ as the diagram $\Lambda_i$ has cells
([`leg_particle_action`](../W1Infinity/Degenerate/PlanePartitions/LegParticleAction.lean)). They expected this (§§4.1 and 4.3).
The proof starts from tensor products of Fock modules. For suitable momenta the space that $\mathsf A$ generates from the
ground vector is a [proper subspace](../W1Infinity/Degenerate/ProperTensor.lean), on which $\mathsf A$ acts
[through such particles](../W1Infinity/Degenerate/TensorQuotient.lean). For a single boson it is the span of the basis
vectors for the Young diagrams [without one cell](../W1Infinity/Boxes/Fock/BosonCut.lean). For generic momenta the tensor
product is [irreducible](../W1Infinity/Boxes/Fock/BosonRestriction.lean) already as a module of $\mathsf A$.

[Previous · Yangian](Yangian.md) · [Next · BRST and triality](BRST.md)
