[WInfinity](../README.md) / 7 of 9

# BRST reduction and triality

The free fields treat the three directions of a corner on equal terms.
The reduction chooses a gauge algebra and singles out a pair of labels.
To prove triality, compare the two constructions **with their stress
tensors**, then permute the free fields.

Gaiotto and Rapčák, [arXiv:1703.00982](https://arxiv.org/abs/1703.00982),
define the corner algebras $Y_{L,M,N}[\Psi]$ by such reductions (§5). Triality
permutes the three labels and changes $\Psi$ accordingly. It is their main
conjecture (§1.1). Creutzig and Linshaw,
[arXiv:2005.10234](https://arxiv.org/abs/2005.10234), Theorem 1.1 and
Corollary 1.1, proved it for one-parameter families, that is for generic
$\Psi$, if one label is zero. The library proves it for all labels and every
irrational $\Psi$. The isomorphisms respect the conformal vectors.

Two ideas of the proof are already in §1 of Creutzig and Linshaw. Algebras defined
by free fields have the symmetry by construction, so it is enough to identify them
with the reductions. For three nonzero labels one can use the invariant theory of
Sergeev, [arXiv:math/9810113](https://arxiv.org/abs/math/9810113), because limits
of the algebras consist of invariants in free fields. Gaiotto and Rapčák had
conjectured that such invariants label the states (§9.2.3). The library compares
the numbers of states in each weight. Explicit fields and maps to simpler algebras,
such as the Miura map, give a lower bound for the reductions. The invariants of
$\mathfrak{gl}(M|L)$ in free fields give the
[upper bound](../W1Infinity/BRST/LevelLimit.lean).

Work over a field $K$ containing $\mathbb Q$. The comparison requires
$\Psi\in K$ outside the image of $\mathbb Q$. Algebraic irrational values
are allowed. Use $(\varepsilon_1,\varepsilon_2,\varepsilon_3)=(1,-\Psi,\Psi-1)$,
so all three are units. Let $L,M,N$ be nonnegative integers.

## What the relative complex computes

For the [general cohomology theorem](../VertexAlgebraTools/GeneralLinear/Reduction.lean)
alone, import `VertexAlgebraTools.GeneralLinear.Reduction` and look up
`VertexAlgebraTools.GeneralLinear.brst_main`.
For $\mathfrak{gl}(M|L)$ write $d=M-L$. A current
algebra at level $k$ here uses the form

$$
(k-d)\thinspace\mathrm{str}(xy)+\mathrm{str}(x)\thinspace\mathrm{str}(y).
$$

Take a vertex superalgebra $A$ [graded](../VertexAlgebraTools/GeneralLinear/Gradings.lean)
by nonnegative half-integer weights with finite-dimensional pieces. The
currents have weight one, level $k\notin\mathbb Q$, and the diagonal matrix
units have diagonalizable zero modes with integral eigenvalues. Let $U$ have
nonzero vacuum and be generated from it by negative current modes at level
$-k$. Add one pair of ghosts for each matrix unit, with reversed parity.
On $A\otimes U\otimes\mathrm{ghosts}$ the BRST operator $Q$ raises ghost
number by one and satisfies $Q^2=0$.

For a selected set of matrix units impose the vanishing of both the
antighost zero modes and the total current zero modes. The map

$$
v\longmapsto [v\otimes\mathbf1\otimes\mathbf1]
$$

identifies the **commutant** of the currents in $A$ with degree-zero
cohomology. Negative cohomology vanishes for any selection. Vanishing
in every nonzero degree is proved for the **fully relative** complex,
where all matrix units are selected. One cannot infer positive-degree
vanishing for the absolute complex by dropping the zero-mode conditions.
For Lie algebras this BRST form of a coset goes back to Karabali and
Schnitzer, Nucl. Phys. B 329 (1990) 649, and Hwang and Rhedin,
[arXiv:hep-th/9305174](https://arxiv.org/abs/hep-th/9305174). The cohomology of
this complex is the super version of the relative semi-infinite cohomology of
Feigin and of I. Frenkel, Garland and Zuckerman, Proc. Natl. Acad. Sci. USA 83
(1986) 8442.

The [comparison proof](../VertexAlgebraTools/BRST/Commutant.lean) uses
local finiteness of the Sugawara operator and exclusion of eigenvalues
$-1/2,-1,-3/2,\ldots$. The finite weight filtration gives local finiteness.
The [irrational-level argument](../VertexAlgebraTools/GeneralLinear/IrrationalLevel.lean)
uses integrality of the Casimir on highest vectors to rule out the forbidden
eigenvalues. The general theorem can be imported without the corner construction.

## Which matter algebra?

[`brstCorner`](../W1Infinity/BRST/Hook/BRSTCorner.lean) follows the definition
of Gaiotto and Rapčák, [§5](https://arxiv.org/html/1703.00982v2#S5). There are
three cases. Write $V^k$ for the universal affine vertex superalgebra.

* For $N=M+n$, $n>0$, first reduce $V^\Psi(\mathfrak{gl}(N|L))$
  by Drinfeld–Sokolov reduction for a block of size $n$. The residual
  $\mathfrak{gl}(M|L)$ currents have level $\Psi-1$. The second factor
  is $V^{1-\Psi}(\mathfrak{gl}(M|L))$. For $n=1$ the first reduction
  leaves the original algebra.
* For $N=M$, tensor the affine algebra at level $\Psi$ with $N$ pairs
  of symplectic bosons and $L$ complex fermions. Their bilinear currents
  shift the level by $-1$. Use the same auxiliary level $1-\Psi$.
* For $N<M$, exchange $M,N$ and replace $\Psi$ by $1-\Psi$.

In each case $Y_{L,M,N}[\Psi]$ is the **degree-zero cohomology of the fully
relative complex**, with the odd matrix units selected as well. The paper
leaves two choices open. For three positive labels it does not fix the
treatment of the ghost zero modes
([§9.2](https://arxiv.org/html/1703.00982v2#S9.SS2)). For even $n$ only half of
the space of degree $1/2$ is constrained, and the paper does not say which half
(§4). In Lean `middleColumn` fixes this half. For irrational $\Psi$ every
selection of matrix units and both halves give isomorphic algebras.

The quantum Drinfeld–Sokolov reduction is due to Feigin and Frenkel for the
principal nilpotent element. De Boer and Tjin treated all nilpotent elements of
$\mathfrak{sl}_n$. For Lie superalgebras it was studied by Sevrin and Troost and by
Kac, Roan and Wakimoto. These papers, and those on the vanishing of the cohomology
outside degree zero, are listed under
[where the results come from](../Reference.md#where-the-results-come-from).

For irrational $\Psi$ the corner is a coset, the commutant of the
$\mathfrak{gl}(M|L)$ currents. Gaiotto and Rapčák write it in this form in §5.
Creutzig and Linshaw take this as the definition. In their papers the corner
algebras are called Y-algebras and are commutants in W-algebras of hook type. See
[arXiv:2005.10234](https://arxiv.org/abs/2005.10234), (1.2), for a zero label, and
Definition 2.1 of their paper with Kovalchuk, Song and Suh,
[arXiv:2612.08865](https://arxiv.org/abs/2612.08865).

The corner also agrees with the [free-field corner](Boxes.md).
`exists_YAlgebra_equiv_brstCorner` gives an isomorphism that maps the conformal
vector of the free fields to the class of the total stress tensor. So the corner
algebras are quotients of $W_{1+\infty}$, as Procházka and Rapčák conjectured,
[arXiv:1711.06888](https://arxiv.org/abs/1711.06888), §2.3. For generic $\Psi$
this is in Corollary 1.1 of Creutzig and Linshaw if a label is zero, and in
Theorem 6.2 of their paper with Kovalchuk, Song and Suh for all labels. The central
charge calculation `brstVirasoro_centralCharge` alone needs only $\Psi\ne0,1$.

## Exchange two labels

Swapping the first two roots takes $-\varepsilon_2/\varepsilon_1$ to
$1/\Psi$. Swapping the last two takes it to $1-\Psi$. These exchanges
generate all permutations. The second one can be read off from the
definition. The first one is the conjecture. For $L=M=0$ it contains the
duality of Feigin and Frenkel for $W_N$. Together the two exchanges give an
isomorphism from $Y_{0,0,N}$ to $Y_{N,0,0}$. This is the coset realization of
$W_N$, a theorem of Arakawa, Creutzig and Linshaw,
[arXiv:1801.03822](https://arxiv.org/abs/1801.03822).

On the free-field side $W_{1+\infty}$ is symmetric in the three roots. For
$W_\infty$ this symmetry was found by Gaberdiel and Gopakumar,
[arXiv:1205.2472](https://arxiv.org/abs/1205.2472), §2.2.
[Triality](../W1Infinity/BRST/Hook/Triality.lean) transports the resulting
isomorphisms through the comparison. The following example specializes the
first exchange to $Y_{0,1,N}$ and forgets the equality of conformal vectors.

```lean
import W1Infinity.BRST.Hook.Triality

open VertexAlgebraTools W1Infinity W1Infinity.BRST

example {K : Type*} [Field K] [Algebra ℚ K] {Ψ : K}
    (h : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (N : ℕ) :
    Nonempty (VertexAlgEquiv K (brstCorner 0 1 N Ψ).carrier
      (brstCorner 1 0 N Ψ⁻¹).carrier) :=
  (exists_brstCorner_equiv_inv h 0 1 N).nonempty
```

For $N\ge2$ the two sides are, up to a Heisenberg factor, the commutants of a
Heisenberg algebra in the subregular W-algebra of $\mathfrak{sl}_N$ and in the
principal W-superalgebra of $\mathfrak{sl}(N|1)$. Feigin and Semikhatov,
[arXiv:math/0401164](https://arxiv.org/abs/math/0401164), conjectured that these
commutants are isomorphic. Creutzig, Genra and Nakatsuka,
[arXiv:2005.10713](https://arxiv.org/abs/2005.10713), proved it, also by means of
free fields.

## Modules from line operators

The algebra theorem covers every triple. For modules one needs hypotheses.
Gaiotto and Rapčák, [§6.1](https://arxiv.org/html/1703.00982v2#S6.SS1), attach
modules to line operators on the three interfaces of a gauge theory. The
labels are weights of $\mathfrak{gl}(N|L)$, $\mathfrak{gl}(M|L)$ and
$\mathfrak{gl}(M|N)$. We write them as Young diagrams $l$, $m$ and $\nu$. For
$l$ and $m$ one replaces the affine algebras in the definition by Weyl modules.
For $\nu$ the paper gives no general reduction. It conjectures in
[§9.4](https://arxiv.org/html/1703.00982v2#S9.SS4) that plane partitions with
three asymptotic diagrams, without the box $b=(L,M,N)$, count the states of
the fusion product of three such modules.

The library does not treat fusion products. It defines a module by one
reduction with the labels $(\nu,l,m)$. For irrational $\Psi$ and under the
conditions below it is a *module of plane partitions*. This means that a
highest weight vector generates it, and that it has a basis labelled by the
plane partitions that avoid $b$ and have the
[legs](Boxes.md#three-asymptotic-diagrams) $(\nu,l,m^t)$. Here $m^t$ is the
transposed diagram, and $b$ lies outside the legs. So the module has the
conjectured number of states in every weight. It is irreducible exactly when
$b$ is the first box on its diagonal outside the legs.

* **One leg is empty.** Then every module of plane partitions is a reduction
  with two Weyl modules, for $Y_{L,M,N}[\Psi]$ itself or after an exchange of
  two labels. See [line operators](../W1Infinity/BRST/LineOperators/LineTriality.lean).
* **Three legs.** The diagram $\nu$ enters by a
  [spectral flow](../W1Infinity/BRST/SpectralFlow/FlowLineTriality.lean) in
  the Drinfeld–Sokolov reduction. It has to be narrow. For $M<N$ it has at
  most $N-M-1$ columns, or at most $N$ columns if $M=0$. For $N<M$ the same
  holds for its rows, with $M$ and $N$ exchanged. For $M=N$ it is empty. If
  $LMN=0$, every module of plane partitions arises in this way, up to
  triality.
* **One more column.** For $0<M<N$ and $\nu$ with exactly $N-M$ columns a
  [localization](../W1Infinity/BRST/SpectralFlow/Twist/TwistHypotheses.lean)
  enters the reduction. Each of two conditions is sufficient. Either $b$ is
  the first box on its diagonal outside the legs, or row $\alpha$ of $m$ is
  not longer than row $N-M-1$ of $l$. Here rows are counted from zero, and
  $\alpha$ is the length of the last column of $\nu$. For other labels
  [the theorem](../W1Infinity/BRST/SpectralFlow/Twist/TwistMissing.lean)
  assumes a finite condition on the legs at every step of an induction on the
  columns of $\nu$. The library verifies it for twenty labels.

To state such a theorem for explicit numbers $L,M,N$ over $\mathbb R$ or
$\mathbb C$, first write `attribute [local irreducible] brstCorner brstLine`.
Otherwise Lean unfolds the whole construction and exceeds its time limit.

For positive $L,M,N$ this does not cover all triples of diagrams. For
$L=M=0$ the reduction with spectral flow and its duality are in Arakawa and
Frenkel, [arXiv:1807.01536](https://arxiv.org/abs/1807.01536), §2.1 and
Theorem 2.2. The localization, modulo the original module, is a twisting functor.
Arkhipov, [arXiv:q-alg/9605043](https://arxiv.org/abs/q-alg/9605043), §5.4,
introduced such functors for affine Lie algebras. For their form as a localization
see Futorny and Křižka, [arXiv:2002.05586](https://arxiv.org/abs/2002.05586), §4.3.

For the BRST charge see Gaiotto and Rapčák,
[equation (4.1)](https://arxiv.org/html/1703.00982v2#S4.E8), which has the
number (8) in the HTML version. The central charges of the corners are in
[§9.1](https://arxiv.org/html/1703.00982v2#S9.SS1) and Appendix B.1 of the same
paper. All sources are listed under
[where the results come from](../Reference.md#where-the-results-come-from). The
[examples](../Examples.md#dual-letters-and-spectral-flow) continue with the
calculation on words.

[Previous · Plane partitions](Boxes.md) · [Next · Matrices of fields](Matrices.md)
