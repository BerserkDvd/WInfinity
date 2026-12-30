[WInfinity](../README.md) / 1 of 9

# From a field to a free boson

A boson is often introduced by an infinite collection of oscillators. To map its
vacuum algebra into a vertex algebra, it suffices to find **one state** with a
prescribed double pole. We will see how to read this statement in Lean and
why it still works when the coefficient of the pole vanishes.

## Reading a mode

Fix a commutative $\mathbb Q$-algebra $R$. In a vertex superalgebra over $R$,
the field of a state $a$ acts on a state $b$ by

$$
Y(a,z)b=\sum_{n\in\mathbb Z}a_{(n)}b\thinspace z^{-n-1}.
$$

The coefficient is `prod (𝕜 := R) n a b`. For fixed $a,b$ the terms with
large positive $n$ vanish. Thus $n=0,1$ give the simple and double poles,
and $n=-1$ gives the normally ordered product. The vacuum is `vac`.
The coefficients of $1$ and $z$ in $Y(a,z)\mathbf1$ recover $a$ and its
translate $\partial a$. In the [foundation](../VertexAlgebraTools/Basic/Definition.lean)
the operator `T` denotes translation. In formulas about conformal fields
we will write $T$ for the stress tensor and $\partial$ for translation.

```lean
import VertexAlgebraTools.Basic.Definition

open VertexAlgebraTools VertexSuperAlgebra

example {R V : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] (a : V) :
    prod (𝕜 := R) (-2) a (vac (𝕜 := R)) = T (𝕜 := R) a :=
  prod_neg_two_vac a
```

More generally the coefficient of $z^r$ is $\partial^r a/r!$
(`prod_neg_succ_vac`). Translation covariance gives the recurrence
$(r+1)a_{(-r-2)}\mathbf1=\partial(a_{(-r-1)}\mathbf1)$.
This is one place the rational scalars enter.

For a field of weight $h$, the conformal mode $a_m$ is $a_{(m+h-1)}$.
In particular $J_m=J_{(m)}$ for a current, whereas $L_m=T_{(m+1)}$.
The zero mode $L_0$ measures weight. The product $a_{(n)}b$ has weight
$h+k-n-1$ if $b$ has weight $k$ and the algebra has the corresponding
[grading](../VertexAlgebraTools/Conformal/Gradings.lean).

## A double pole determines the oscillator relations

Work in an even vertex algebra. The hypothesis [`IsCurrent a κ`](../VertexAlgebraTools/FreeBosons/CurrentModes.lean)
says $a_{(1)}a=\kappa\mathbf1$ and $a_{(n)}a=0$ for every other $n\geq0$.
In the commutator formula for $[a_m,a_n]$, only the binomial term with
index one remains. Its coefficient is $m$, and the vacuum acts only in
mode $-1$. Hence
$[a_m,a_n]=m\kappa\thinspace\delta_{m+n,0}\thinspace\mathrm{id}$.
Here is the case $m=1,n=-1$ on an arbitrary state.

```lean
import VertexAlgebraTools.FreeBosons.CurrentModes

open VertexAlgebraTools VertexSuperAlgebra

example {R V : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    {κ : R} {a : V} (ha : IsCurrent a κ) (x : V) :
    prod (𝕜 := R) 1 a (prod (𝕜 := R) (-1) a x) =
      prod (𝕜 := R) (-1) a (prod (𝕜 := R) 1 a x) + κ • x := by
  simpa using ha.comm_int 1 (-1) x
```

## Why the map is unique

Take $L$ such currents at the same level with all mixed singular products
zero. In the [polynomial model](../VertexAlgebraTools/FreeBosons/Definition.lean),
a creation mode $J^i_{(-1-r)}$ multiplies by the variable labelled $(i,r)$.
Thus creation words applied to the vacuum span. Their images under a
homomorphism are forced, since it must preserve the vacuum and every product.

Existence takes more work. The current commutators let us put a word into
creation order and reduce the other modes. The [Heisenberg proof](../VertexAlgebraTools/FreeBosons/UniversalProperty.lean)
uses `modeWord_boson_val` to identify the resulting words with monomials.
`bosonHomEquiv` gives the two inverse operations, evaluating a homomorphism
at the currents and extending a family of currents. For $L=1$ use
`heisenbergHom` and `heisenbergHom_J`. No division by $\kappa$ occurs.
At $\kappa=0$ the oscillator modes commute. Forming the Heisenberg stress
tensor $:aa:/(2\kappa)$ later requires an invertible level.

For the formal field convention see Kac, *Vertex Algebras for Beginners*,
Chapter 4. The polynomial model is a vertex algebra by the reconstruction
theorem for generating fields. See Frenkel, Kac, Radul and Wang,
[arXiv:hep-th/9405121](https://arxiv.org/abs/hep-th/9405121),
Proposition 3.1. The Miura construction in free bosons is due to
Fateev and Lukyanov, see the [next guide](Miura.md). The levels of the bosons
there are normalized as in Gaiotto, Rapčák and Zhou,
[arXiv:2309.16929](https://arxiv.org/abs/2309.16929), §3.
The [import diagrams](../Examples.md#choosing-an-import) locate
the other theories in the library.

[Next · The Miura construction and recognition](Miura.md)
