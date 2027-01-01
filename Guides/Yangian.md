[WInfinity](../README.md) / 5 of 9

# The affine Yangian and the M2 algebra

The affine Yangian $Y$ of $`\mathfrak{gl}_1`$ is an associative algebra that acts on every module of
$W_{1+\infty}$. The algebra $\mathsf A$ of M2 branes, or M2 algebra, is a smaller algebra. Both are given by
generators and relations over a commutative $\mathbb Q$-algebra $R$, with two parameters
$\sigma_2,\sigma_3\in R$. This guide explains how they are related to each other and to the modes of
$W_{1+\infty}$. The main theorems are these.

* There is an injective homomorphism $\mathsf A\to Y$. In both algebras ordered words in suitable generators
  are a basis. This holds for all $R$, $\sigma_2$ and $\sigma_3$.
* Two copies of $\mathsf A$ and a central element $\psi_0$ generate $Y$. On a module of $W_{1+\infty}$ the first
  copy contains the modes $J_0,J_1,J_2,\ldots$ of the current, and the second one $J_0,J_{-1},J_{-2},\ldots$
  Here $J_m$ is the contour integral of $x^mJ(x)$. So the first copy belongs to the pole $x=0$ of the sphere, where
  $x$ is regular, and the second one to the pole $x=\infty$, where $x^{-1}$ is regular. Beyond the common elements
  one relation links the two copies, $[J_1,J_{-1}]=\psi_0$.
* On a module of $W_{1+\infty}$ the element $\psi_0$ is a number, the level $z$ of the current. If $\sigma_2,\sigma_3$ come
  from $\varepsilon_1,\varepsilon_2\in R$, an element of $Y$ that acts by zero on all modules of the level $z$ is a multiple of
  $\psi_0-z$.
* Conversely, take a representation of $Y$ in which $\psi_0$ is the number $z$. Suppose that every vector is
  annihilated by all sufficiently long words in the lowering generators. Then the representation comes from exactly
  one module of $W_{1+\infty}$.
* The coproduct of $W_{1+\infty}$ gives an action of $Y$ on tensor products of modules. On $\mathsf A$ it is the
  mixed coproduct of Gaiotto and Rapčák.

For parameters in $\mathbb C[\varepsilon_1,\varepsilon_2]$ the injectivity, the bases and the description by two copies of
$\mathsf A$ are due to Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929), who treat matrices of
fields as well. For W-algebras of $\mathfrak{gl}_r$ the relation between representations of $Y$ and modules of the vertex
algebra is due to Schiffmann and Vasserot, [arXiv:1202.2756](https://arxiv.org/abs/1202.2756).

The M2 algebra is a version of the deformed double current algebra of
$\mathfrak{gl}_1$. N. Guay introduced such algebras for $\mathfrak{sl}_n$.
Costello, [arXiv:1705.02500](https://arxiv.org/abs/1705.02500), found algebras of
this kind as algebras of operators on M2 branes. Gaiotto and Rapčák,
[arXiv:2012.04118](https://arxiv.org/abs/2012.04118), call this one $\mathsf A$ and
map it to the affine Yangian. No physics is needed below. We start from generators
and relations.

## Start with generators and relations

Over a commutative ring $R$, take two arbitrary parameters
$\sigma_2,\sigma_3\in R$. For the vertex algebra they will be the
elementary symmetric polynomials of $\varepsilon_1,\varepsilon_2,\varepsilon_3$ with the sum zero, which are the
roots of $x^3+\sigma_2x-\sigma_3$. Here this polynomial need not have roots in $R$.
[`AffineYangian σ₂ σ₃`](../W1Infinity/Yangian/AffineYangian.lean) has
generators $e_j,f_j,\psi_j$ for $j\geq0$. For instance the $\psi_j$ commute,
$\psi_0$ is central and $[e_i,f_j]=\psi_{i+j}$. The relations are those of
Tsymbaliuk, [arXiv:1404.5240](https://arxiv.org/abs/1404.5240), §1.3.
To define a representation in an associative $R$-algebra, verify
[`Relations`](../W1Infinity/Yangian/Relations.lean) and apply
`AffineYangian.lift`. To compare two maps use `AffineYangian.hom_ext`.

We shift by omitting $e_0$. The [shifted algebra](../W1Infinity/Yangian/Shifted/Modes.lean)
is $T=R\langle e_{j+1},f_j,\psi_j\mid j\geq0\rangle$. In particular
$[e_{j+1},f_0]$ recovers every $\psi_{j+1}$. This calculation misses $\psi_0$.

Shifted affine Yangians of $\mathfrak{gl}_1$ come from Kodera and Nakajima,
[arXiv:1608.00875](https://arxiv.org/abs/1608.00875), §6(v), who use them for
quantized Coulomb branches. In their affine Yangian $\psi_0$ is zero. At this
value $T$ corresponds, up to rescaling, to the algebra $Y_1$ in their Remark 6.15,
with $e_j$ and $f_j$ exchanged.

## Construct the M2 map

Assume henceforth that $R$ is a commutative $\mathbb Q$-algebra.
The [M2 presentation](../W1Infinity/Yangian/Shifted/Presentation.lean)
has generators $t_{n,m}$, for nonnegative $n,m$. It is the one of Gaiotto,
Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929),
Lemma 2.0.7, at matrix rank one. An earlier presentation of the deformed double
current algebra is in Etingof, Kalinov and Rains,
[arXiv:2005.13604](https://arxiv.org/abs/2005.13604), §4.2. Let $E=[e_2,e_1]$. For
the proposed map $t_{n,m}\mapsto u_{n,m}$ to the affine Yangian put

$$
u_{0,0}=\psi_1,\qquad
u_{0,m+1}=-\frac{1}{m!}\mathrm{ad}_{f_1}^{m}f_0,\qquad
u_{n+1,m}=\frac{[E,u_{n,m+1}]}{2(m+1)} .
$$

In particular $t_{0,1}$ goes to $-f_0$, and $t_{2,0}$ goes to $E$.
By the recursion the values on $t_{0,m}$ and $t_{2,0}$ determine the map.
For existence one must still check the relations. The Serre relations
show that the $u_{0,m}$ commute. The recursion propagates the
low-degree brackets, and [`m2Mode_cubic`](../W1Infinity/Yangian/Shifted/Homomorphism.lean)
supplies the higher relation. This produces `m2ToYangian`.

The map is in §4 and Appendix A.7 of Gaiotto and Rapčák. Compare the values above
with their (4.1), (4.2) and (4.4). The M2 relation
$[[t_{2,0},t_{0,1}],t_{0,1}]=2t_{0,0}$ with $t_{0,0}\mapsto\psi_1$ fixes the sign of
the value on $t_{2,0}$, because $[[E,f_0],f_0]=2\psi_1$. Gaiotto, Rapčák and Zhou, (9.9), have the same map
with $e_j$ and $f_j$ exchanged, up to signs.

## Compare the images

Let $S$ be the range. [`shifted_eq_range_sup`](../W1Infinity/Yangian/Shifted/Image.lean)
proves $T=S[\psi_0]$. If $\psi_0$ acts by a scalar, adjoining it adds no
operators, since the image of an $R$-algebra map already contains scalars.
Here is the case of level zero, for any target algebra $B$.

```lean
import W1Infinity.Yangian.Shifted.Image

open W1Infinity.Yangian W1Infinity.Yangian.Shifted

example {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B] [Algebra R B]
    {a b : R} (φ : AffineYangian a b →ₐ[R] B)
    (h : φ (AffineYangian.psi a b 0) = 0) :
    (shifted a b).map φ = (φ.comp (m2ToYangian a b)).range :=
  map_shifted_of_level φ (p := 0) (by simpa using h)
```

Inside the Yangian $Y$, for $R$ nonzero, both inclusions $S\subset T\subset Y$
are strict. To detect the missing $\psi_0$, vary the level on the vacuum
line. Every M2 element acts there by a scalar independent of the level.
To detect $e_0$, use the coefficients of words in the current. The
[intersection calculation](../Examples.md#which-shifted-modes-come-from-m2)
makes these tests precise.

Gaiotto and Rapčák (Appendix A.7) and Gaiotto, Rapčák and Zhou
(Proposition 9.2.2) count every $\psi_j$ among the generators of the image.
If $\psi_0$ is a number, the image contains all of them. Inside $Y$ it is an
independent central element, and one has to adjoin it.

## Bases and the two poles

The map is [injective](../W1Infinity/Yangian/Gluing/Injection.lean) for **every** $R,\sigma_2,\sigma_3$ as
above. Over $\mathbb C[\varepsilon_1,\varepsilon_2]$, with $\sigma_2,\sigma_3$ the elementary symmetric polynomials of
$\varepsilon_1$, $\varepsilon_2$ and $-\varepsilon_1-\varepsilon_2$, this follows from
[Proposition 4.6.9](https://arxiv.org/html/2309.16929v3#S4.SS6.SSS9) of Gaiotto, Rapčák and Zhou. They also have the
bases below, for every matrix rank (Theorems 1 and 15).

Both bases are in [`ordered_bases`](../W1Infinity/Yangian/Basis/Descent.lean). Order the letters $t_{n,m}$ with
$n,m\geq0$ in any way. The ordered words, including the empty word, form an $R$-basis of $\mathsf A$. For $Y$ there is a
letter for every $n\ge0$ and every $m\in\mathbb Z$ ([`loopMode`](../W1Infinity/Yangian/Cuts/LoopWords.lean)). For $m\ge0$ it
is the image of $t_{n,m}$ up to terms of lower order. For $m<0$ it comes in the same way from the second copy of
$\mathsf A$. The products of a power of $\psi_0$ and an ordered word in these letters form an $R$-basis of $Y$.
In [`triangular_basis`](../W1Infinity/Yangian/Basis/PBW.lean) every letter is a raising, a diagonal or a lowering element, so
one can put them in three blocks. Over $\mathbb C$ the decomposition into three factors is Proposition 1.4 of Tsymbaliuk.

The proof starts in the polynomial ring on two roots. A filtration controls the
error when two letters change places. This part follows §§2, 6 and 7 of Gaiotto,
Rapčák and Zhou, whose Theorem 15 gives the basis of the glued algebra for every
matrix rank. To prove independence, apply successive commutators to a relation of maximal filtration degree and test it on a
highest weight vector with indeterminate eigenvalues. The leading coefficients
separate the ordered words. This proves the comparison with the glued algebra
before specialization. A free extension of the ring in which
$x^3+\sigma_2x-\sigma_3$ has three roots then gives the two bases for all $\sigma_2,\sigma_3$, also if these are
zero divisors.

Write $Y_0$ for $T$ and $Y_\infty$ for the chart omitting $f_0$ instead
of $e_0$. Then $Y_0=\mathsf A[\psi_0]$, and $Y$ is free as a right
$Y_0$-module ([`polynomialEquiv` and `right_basis`](../W1Infinity/Yangian/Induction/Right.lean)).
In particular take the one-dimensional module of $\mathsf A$ on which all $t_{n,m}$ act by zero, and let
$\psi_0$ act by a number. The module of $Y$ that is [induced](../W1Infinity/Yangian/Induction/Vacuum.lean) from it is
the vacuum module of $W_{1+\infty}$ at this level, also where the vacuum module is reducible.

Let $C$ be generated by all $\psi_j$ and by $e_j,f_j$ for $j\geq1$.
The [intersection and product theorems](../W1Infinity/Yangian/Gluing/Gluing.lean)
say that $C=Y_0\cap Y_\infty$ and that multiplication gives isomorphisms of
$R$-modules

$$
 Y_\infty\otimes_C Y_0 \longrightarrow Y,\qquad
 Y_0\otimes_C Y_\infty \longrightarrow Y.
$$

For maps out of the charts that agree on $C$, the bracket at the start
of this guide is [necessary and sufficient](../W1Infinity/Yangian/Shifted/SphereGluing.lean)
for a unique extension. In the presentation of Gaiotto, Rapčák and
Zhou (Definition 7.0.1, here for matrix rank one) one starts with two copies of $\mathsf A$ and a central element.
By their [Theorem 17](https://arxiv.org/abs/2309.16929) the result is the affine Yangian. [`GRZ.Relations`](../W1Infinity/Yangian/Gluing/RankOne.lean)
lists the identifications in these coordinates. `GRZ.lift_unique` proves
the universal property and `GRZ.equivalence` gives the isomorphism over
$\mathbb Q[\varepsilon_1,\varepsilon_2]$. Their central element goes to
$-\psi_0$ with our choice of the first chart.

```lean
import W1Infinity.Yangian.Gluing.Injection

open VertexAlgebraTools.GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.Shifted W1Infinity.YangianCharts

example (x y : M2 (0 : ℚ) 0)
    (h : m2ToYangian 0 0 x = m2ToYangian 0 0 y) : x = y :=
  m2ToYangian_injective _ _ h
```

## Where the vertex algebra enters

Choose $\varepsilon_1+\varepsilon_2+\varepsilon_3=0$ and take $\sigma_i$
to be their elementary symmetric polynomials. On any vertex module of
$W_{1+\infty}$ at level $\psi$, [`yangianAction`](../W1Infinity/Yangian/Modes/Action.lean)
has $e_0=J_{-1}$, $f_0=-J_1$, $\psi_0=\psi\thinspace\mathrm{id}$,
$\psi_1=J_0$, $\psi_2=2L_0$. These are the values of Procházka,
[arXiv:1512.07178](https://arxiv.org/abs/1512.07178), §5.4, and of Gaiotto and
Rapčák, Appendix A.5. The sign in $f_0$ makes the commutator $[e_0,f_0]$ equal
to the level, by the [oscillator calculation](FreeFields.md).
The higher modes come from commutators with a Hamiltonian $t$, for which
$\psi_3=6t+2\sigma_3\psi L_0$. For $\psi_3$ in terms of the fields of spin one, two
and three see Gaberdiel, Gopakumar, Li and Peng,
[arXiv:1702.05100](https://arxiv.org/abs/1702.05100), §3.1. Truncation on each
vector makes the infinite sum in it meaningful. The proof uses a conserved
coefficient of the inverse Miura operator. For one boson it is due to Nazarov and
Sklyanin, [arXiv:1309.6464](https://arxiv.org/abs/1309.6464), see also Procházka,
[arXiv:1903.10372](https://arxiv.org/abs/1903.10372), §4.3. A second calculation
with generators avoids dividing by $\varepsilon_1\varepsilon_2$.

## What the modes recover

Fix a level $z$, and let $\sigma_2,\sigma_3$ come from $\varepsilon_1,\varepsilon_2\in R$. In this section a
module of $W_{1+\infty}$ need not have a grading. Such modules are also called weak modules. A *completed mode* is a
family of operators, one on each module of the level $z$, with this property: for every finite list of vectors, also
from different modules, there is a polynomial in the modes of the fields that acts on the list in the same way. The
completed modes form an algebra, and $Y$ maps to it.

The kernel of this map is the ideal generated by $\psi_0-z$. Its image is
[dense](../W1Infinity/Yangian/Modes/ModeKernel.lean): for every completed mode and every finite list of vectors there
is an element of $Y$ that acts on the list in the same way. The element may depend on the list. Gaiotto, Rapčák and
Zhou proved that the map is injective with dense image if the level is a variable, over
$\mathbb C[\varepsilon_1,\varepsilon_2]$ with $\varepsilon_2$ inverted (Theorem 14 and Proposition 7.1.2).

Which representations of $Y$ come from modules of $W_{1+\infty}$? There are two answers.

* Let $\psi_0$ act by $z$, and for each vector let there be a number $d$ such that all words of length at least $d$ in
  the $f_j$ annihilate it. Then exactly one module of $W_{1+\infty}$ gives this action
  ([`symmetric_mode_criterion`](../W1Infinity/Yangian/Modes/AllModes.lean)).
* In general one computes from the action three series of operators, the candidates for the fields $J$, $T$ and $V$. The
  representation comes from a module exactly if $\psi_0$ acts by $z$, each series has finitely many singular terms on
  every vector, and every relation between $J$, $T$ and $V$ in the vertex algebra also holds for the three series
  ([`weak_criterion`](../W1Infinity/Yangian/Modes/WeakCriterion.lean)). This gives an equivalence of categories
  ([`weakEquivalence`](../W1Infinity/Yangian/Modes/WeakEquivalence.lean)).

Both hold for all $\sigma_2,\sigma_3\in R$. They are stated for [`W1Sym`](../W1Infinity/SymmetricForm.lean), the form of
$W_{1+\infty}$ that depends only on $\sigma_2$, $\sigma_3$ and the level. For the W-algebras of $\mathfrak{gl}_r$ Schiffmann
and Vasserot, [arXiv:1202.2756](https://arxiv.org/abs/1202.2756), Theorem B, proved a dense embedding and an equivalence of the
categories of admissible modules.

## Which coproduct acts on two modules?

Take two modules $M$ and $N$ of $W_{1+\infty}$, of the levels $z$ and $w$. Through the
[coproduct](../W1Infinity/Coproduct.lean) of $W_{1+\infty}$ the space $M\otimes N$ is a module of the level $z+w$, so $Y$
acts on it. On $\mathsf A$ this is the mixed coproduct (2.43) of Gaiotto and Rapčák. Write $E=t_{2,0}$. The modes of the
current add, and

$$
 \Delta E=E\otimes1+1\otimes E+
 2\sigma_3\sum_{m\geq0}(m+1)J_m\otimes J_{-m-2}.
$$

On a vector $x\otimes y$ the sum is finite, because $J_mx=0$ for large $m$. The term with $m=0$ contains the charge of $x$.
These formulas and $\Delta e_0=e_0\otimes1+1\otimes e_0$ [determine](../W1Infinity/Yangian/Coproduct/Mixed.lean) the
action of $Y$.

The first factor can also be a *particle*. Let $\varepsilon$ be one of $\varepsilon_1,\varepsilon_2,\varepsilon_3$, and
invertible. Then $\mathsf A$ acts on functions of one variable $x$ by $t_{0,m}\mapsto x^m/\varepsilon$ and
$E\mapsto\varepsilon\partial_x^2$. In the formula above $J_m$ in the first factor becomes the multiplication by
$x^m/\varepsilon$. The result acts on Laurent series in $x$ with coefficients in $N$, also with an additional factor
$x^s$, and every coefficient is a finite sum. [`particle_mixed`](../W1Infinity/Yangian/Particles/Mixed.lean) proves that
exactly one action of $\mathsf A$ has these formulas.

Back to two modules. Let $\Delta^Y_{z,w}$ be the map that sends an element of $Y$ to its action on all the $M\otimes N$, and
let $\Delta^W_{z,w}$ be the same map for the completed modes of the level $z+w$. Let $q_{z+w}$ fix $\psi_0$ at $z+w$, and let
$\iota_{z+w}$ embed that quotient in the completed modes. Then, by construction
([`levelDelta_comp`](../W1Infinity/Yangian/Modes/ModeKernel.lean)),

$$
 \Delta^Y_{z,w}=\Delta^W_{z,w}\circ\iota_{z+w}\circ q_{z+w}.
$$

For example, at roots $1,2,-3$ two modules at levels $2$ and $3$ see only
the central quotient at level $5$.

```lean
import W1Infinity.Yangian.Modes.ModeKernel

open W1Infinity.YangianCharts W1Infinity.Yangian.Coproduct

example :
    (levelDelta (1 : ℚ) 2 2 3).comp (Ideal.Quotient.mkₐ ℚ _) = delta 1 2 2 3 :=
  levelDelta_comp 1 2 2 3
```

The coproduct of the affine Yangian is due to Schiffmann and Vasserot (Theorem 7.9). Gaiotto, Rapčák and Zhou have it in the
form used here, with coassociativity and a counit (Proposition 7.3.2). On completed modes there is only one
[continuous extension](../W1Infinity/Yangian/Coproduct/Coproduct.lean). It is
[coassociative](../W1Infinity/Yangian/Coproduct/Coassociativity.lean) and has
[both counit identities](../W1Infinity/Yangian/Coproduct/Counitality.lean). Its values are families of operators, one on each
tensor product $M\otimes N$. So the infinite sum above makes sense, although it is not an element of an algebraic tensor product.

The affine Yangian of $\mathfrak{gl}_1$ and its action on modules of
W-algebras come from Schiffmann and Vasserot,
[arXiv:1202.2756](https://arxiv.org/abs/1202.2756), and Maulik and Okounkov,
[arXiv:1211.1287](https://arxiv.org/abs/1211.1287). The first presentation
in print is Theorem 3.2 of Arbesfeld and Schiffmann,
[arXiv:1209.0429](https://arxiv.org/abs/1209.0429). Tsymbaliuk found the one used
here with B. Feigin (Remark 1.2 of his paper). All sources are listed under
[where the results come from](../Reference.md#where-the-results-come-from).

[Previous · Degenerate fields](DegenerateFields.md) · [Next · Plane partitions](Boxes.md)
