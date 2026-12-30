[WInfinity](../README.md) / 4 of 9

# Degenerate fields on the sphere

The integral kernel of a Miura operator is a product of two fields. In the
[previous guide](Calogero.md) these operators were inserted on the sphere, and a
Calogero Hamiltonian determined their correlators. We now insert the fields
themselves. There are two sorts, $\varphi^-$ and $\varphi^+$, and the correlators
satisfy an equation with two Hamiltonians, one for each sort. For pairs
$\varphi^-\varphi^+$ whose product begins with the identity this equation, together with
a normalization, again determines them. Conversely, the correlators determine the algebra
and the modules that the fields generate, up to null vectors.

Belavin, Polyakov and Zamolodchikov,
[Nucl. Phys. B 241 (1984) 333](https://doi.org/10.1016/0550-3213%2884%2990052-X),
derived differential equations for the correlators of degenerate fields of the
Virasoro algebra. Cardy,
[arXiv:hep-th/0310291](https://arxiv.org/abs/hep-th/0310291), found that the correlators
of $n$ fields $\phi_{2,1}$ on the boundary of a disc, with another field in the centre,
satisfy the eigenvalue equation of a Calogero–Sutherland model of $n$ particles, after
multiplication by a power of the differences. Estienne and Santachiara,
[arXiv:0906.1969](https://arxiv.org/abs/0906.1969), extended this to $W_N$. For fields of
two types, in the notation below $\varphi^-$ of one kind and $\varphi^+$ of another one,
Estienne, Bernevig and Santachiara, [arXiv:1005.3475](https://arxiv.org/abs/1005.3475),
(45), found an equation with two Calogero Hamiltonians, one for each type. Estienne,
Pasquier, Santachiara and Serban, [arXiv:1110.1101](https://arxiv.org/abs/1110.1101),
(6.2), extended it to all central charges.

Gaiotto and Rapčák, [arXiv:2012.04118](https://arxiv.org/abs/2012.04118), placed
degenerate fields and Miura operators on the same footing, (3.2), and wrote the Miura
operators of one boson as products of two degenerate fields, §3.4. Gaiotto and Zeng,
[arXiv:2603.08783](https://arxiv.org/abs/2603.08783), stated this for all three kinds,
(3.19)–(3.21). In §3.3 they used an equation with two Hamiltonians for the four-point
function of fields of one kind, and they expected analogous statements for any number
of fields of different types.

The four-point functions below are known for $W_N$, too. Fateev and Litvinov,
[arXiv:0709.3806](https://arxiv.org/abs/0709.3806), (2.35)–(2.41), expressed four-point
functions with a degenerate field by hypergeometric functions. Papadodimas and Raju,
[arXiv:1108.3077](https://arxiv.org/abs/1108.3077), §3.1, wrote out those that we meet
here for the minimal models.

## One boson

Take one free boson of the third kind, with $J(x)J(y)\sim-1/(\varepsilon_1\varepsilon_2(x-y)^2)$.
Its vertex operators of charge $\mp1/\varepsilon_1$ are called $\varphi_1^\mp$, those
of charge $\mp1/\varepsilon_2$ are called $\varphi_2^\mp$. For $n$ fields
$\varphi_1^-$ the correlator, with the total charge compensated at infinity, is

$$
\langle\varphi_1^-(x_1)\cdots\varphi_1^-(x_n)\rangle=\prod_{i<j}(x_i-x_j)^{\beta},
\qquad\beta=-\frac{\varepsilon_2}{\varepsilon_1}.
$$

It is annihilated by $\sum_i\partial_i^2-\beta(\beta-1)\sum_{i\ne j}(x_i-x_j)^{-2}$,
the Hamiltonian of the previous guide for the first direction. This is (2.32) in the
paper of Gaiotto and Rapčák, who take the fields $\varphi_1^+$. With $\varphi_1^-$ and
$\varphi_1^+$ together the picture changes. The two-point function is

$$
\langle\varphi_1^-(x)\varphi_1^+(x')\rangle=(x'-x)^{-1-\lambda_1},\qquad
\lambda_1=\frac{\varepsilon_3}{\varepsilon_1},
$$

up to a constant. There is no potential between $\varphi^-$ and $\varphi^+$. Instead
$\partial_x^2$ and $\partial_{x'}^2$ agree on this function.

## The equation

Let $k$ be one of the three directions, and let $\psi$ be any level. The two degenerate
fields $\varphi_k^\mp(x)$ of the kind $k$ have the charge $\mp1/\varepsilon_k$ and the
conformal weight $(1+\lambda_k)/2$, $\lambda_k=-\sigma_3\psi/\varepsilon_k$. They map one
module of $W_{1+\infty}$ to another. The field $V$ of weight three that triality fixes
has a mode $V_{(0)}$ that annihilates the vacuum. Its commutators with the two fields are

$$
[V_{(0)},\varphi_k^\mp(x)]=\mp\varepsilon_k\partial^2\varphi_k^\mp(x)
-\frac{\sigma_3}{\varepsilon_k}{:}\partial J(x)\varphi_k^\mp(x){:} .
$$

Insert this in a correlator and move the current to the other points, where it
measures the charges. Estienne and Santachiara proceed in the same way for $W_N$, with
the stress tensor in place of the current. Two fields $\varphi_k^-(x)$ and
$\varphi_l^-(y)$ contribute the potential
$-2\sigma_3/(\varepsilon_k\varepsilon_l(x-y)^2)$. Two fields $\varphi^+$ contribute the
same with the opposite sign. For $\varphi^-$ and $\varphi^+$ the two contributions
cancel. Let $x$ stand for the positions of all $\varphi^-$ and $x'$ for those of all
$\varphi^+$. For the correlator $G$ the result is

$$
H_x\thinspace G=H_{x'}\thinspace G,\qquad
H_x=-\sum_i\varepsilon_{k_i}\partial_i^2
-\sum_{i\ne j}\frac{\sigma_3}{\varepsilon_{k_i}\varepsilon_{k_j}}\frac{1}{(x_i-x_j)^2} .
$$

A Miura operator can stand between the fields. It is a pseudo-differential operator in
its position $x$. The terms of $H_x$ in this position multiply it from the left, and
those of $H_{x'}$ from the right.

In Lean all three sorts of insertions satisfy one condition, `IsInsertion`. It is
formulated with the operator $V_{(0)}+\sigma_3\sum_{m\ge0}(m+1)J_{-m-2}J_m$ instead of
$V_{(0)}$, which is equivalent because the commutators with the $J_n$ are part of the
condition. Products of insertions satisfy it again
([`IsInsertion.family`](../W1Infinity/Degenerate/InsertionProducts.lean)), and the
equation for correlators is
[`correlator_chainOp`](../W1Infinity/Degenerate/InverseSquare.lean).

## Pairs of fields

Suppose that the product of $\varphi_k^-$ and $\varphi_k^+$ begins with the identity. This
is the channel of the vacuum. Then the product is, up to a constant,

$$
\varphi_k^-(x)\varphi_k^+(x')=(x'-x)^{-1-\lambda_k}\sum_{d\ge0}W_d(x)(x'-x)^d,\qquad
W_d=\frac{U_d^{(k)}}{\lambda_k(\lambda_k-1)\cdots(\lambda_k-d+1)},
$$

with the coefficients $U_d^{(k)}$ of the Miura operator. The denominators appear because
the kernel of $\partial^\alpha$ is a multiple of $(x'-x)^{-1-\alpha}$. Gaiotto and
Rapčák find this for the vertex operators of one boson. In Lean it holds on every module
and at every level ([`fusion_eq_pairField`](../W1Infinity/Degenerate/PairFields.lean)).
We assume here that $1+\lambda_k$, twice the weight of the fields, is not one of the
numbers $0,1,2,\ldots$ Over a general base ring this means that all $1+\lambda_k-m$,
$m=0,1,2,\ldots$, are invertible.

Call a function of $n$ pairs of points *normalized* if it has the form

$$
G(x,x')=\prod_i(x_i'-x_i)^{-1-\lambda_{k_i}}\Bigl(1+\sum_{s\ne0}K_s(x)
\prod_i(x_i'-x_i)^{s_i}\Bigr),\qquad s\in\mathbb N^n,
$$

where $K_s$ is a homogeneous polynomial of degree $s_1+\cdots+s_n$ in the
$1/(x_i-x_j)$. The correlator of $n$ pairs, of any kinds $k_i$, is the only
normalized solution of $H_xG=H_{x'}G$. For one kind Gaiotto and Zeng state this for the
Miura operators, with the global conformal symmetry in place of the normalization. In
Lean `pairCorrelator` is made of the correlators of the $W_d$. It is the correlator of
the products of fields by
[`coeff_expand_pairCorrelator`](../W1Infinity/Degenerate/PairFields.lean).

```lean
import W1Infinity.Calogero.PairCorrelators

open VertexAlgebraTools W1Infinity Calogero

example {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {ε : Fin 3 → R}
    (hε : ∑ i, ε i = 0) {ψ : R} {kind : Fin n → Fin 3}
    (hk : ∀ i, IsUnit (ε (kind i)))
    (h₀ : ∀ i (m : ℕ), IsUnit (1 + exponent ε ψ (kind i) - m))
    {K : (Fin n → ℕ) → VertexAlgebraTools.ConfigRing n R}
    (hK : IsNormalizedPair K)
    (h : IsPairSolution (fun i => -ε (kind i))
      (fun i j => (∏ l, ε l) * Ring.inverse (ε (kind i) * ε (kind j)))
      (fun i => exponent ε ψ (kind i)) K) :
    K = pairCorrelator ε hε ψ kind :=
  (eq_pairCorrelator_iff hε hk h₀).mpr ⟨hK, h⟩
```

The proof goes back to operators. A function $G$ with $H_xG=H_{x'}G$ is the kernel of
an operator that commutes with $H$
([`commutesWith_ofFam_iff`](../VertexAlgebraTools/DifferentialOperators/CalogeroKernels.lean)), and there the
uniqueness theorem of the previous guide applies.

## Two pairs

For two pairs $G$ is the product of the two-point functions with a function $h$ of
the cross ratio

$$
\eta=\frac{(x_1'-x_1)(x_2'-x_2)}{(x_1-x_2)(x_1'-x_2')} .
$$

If the pairs have different kinds $k$ and $l$, and $j$ is the third direction, the
function is linear,

$$
h(\eta)=1-\frac{\eta}{\lambda_j} .
$$

If both have the kind $k$, it is a hypergeometric function,

$$
h(\eta)={}_2F_1\Bigl(-\frac{\varepsilon_{k+1}}{\varepsilon_k},
-\frac{\varepsilon_{k+2}}{\varepsilon_k};-\lambda_k;\eta\Bigr) .
$$

(The indices are taken modulo three.) See
[`pairCorrelator_two_ne`, `pairCorrelator_two_same`](../W1Infinity/Calogero/FourPoint.lean).
The unitary minimal models of $W_N$ are the cosets of $SU(N)$ with the levels $\kappa$ and
$1$. They have the parameters $\lambda_1=N$, $\lambda_2=N/(\kappa+N)$ and
$\lambda_3=-N/(\kappa+N+1)$. For these values and for the kinds $2$ and $3$ the functions
$h$ are, up to powers of the coordinate differences, the parts in the channel of the
identity in (3.6), (3.8) and (3.10) of Papadodimas and Raju, who call the mixed
correlator "remarkably simple". For two pairs of the same kind Gaiotto and Zeng
derive the hypergeometric differential equation for $f(\eta)=\eta^{-1-\lambda_k}h(\eta)$,
(3.31).

For equal particles the equation $H_xG=H_{x'}G$ becomes the recursion of the
hypergeometric series, $(m+1)(m-\lambda_k)h_{m+1}=(m+a)(m+1-a)h_m$ with
$a=-\varepsilon_{k+1}/\varepsilon_k$. For different kinds
$\varepsilon_k\lambda_k=\varepsilon_l\lambda_l$, the potential is
$-2\varepsilon_j(x_1-x_2)^{-2}$, and the function $1-\eta/\lambda_j$ already solves the
equation.

## Currents between two degenerate fields

Expand the second pair in $x_2'-x_2$. The coefficients are the correlators of the
currents $U_s$ with the first pair. For a current of another kind $l\ne k$ and
$s\ge1$

$$
\frac{\langle\varphi_k^-(x)\varphi_k^+(x')U_s^{(l)}(y)\rangle}{\langle\varphi_k^-(x)\varphi_k^+(x')\rangle}
=-\frac{\lambda_l(\lambda_l-1)\cdots(\lambda_l-s+1)}{\lambda_j}\thinspace
\frac{x'-x}{(x-y)(x'-y)^s} .
$$

The $U_s^{(l)}$ for one direction $l$ generate the algebra, so this covers a complete set
of generating currents
([`pairCorrelator_current_ne`](../W1Infinity/Calogero/FourPoint.lean)).
For the currents of the same kind $k$ there is a sum of $s$ terms, with the
coefficients $h_m$ of the hypergeometric function
([`crossFamily_column`](../VertexAlgebraTools/DifferentialOperators/TwoPairs.lean)),

$$
\frac{\lambda_k(\lambda_k-1)\cdots(\lambda_k-s+1)}{(x'-y)^s}
\sum_{m=1}^s\binom{s-1}{m-1}h_m\Bigl(\frac{x'-x}{x-y}\Bigr)^m .
$$

Expand the first pair as well, and the two-point functions of the currents come out.
Gaiotto and Zeng suggest this way from pairs to Miura operators before (3.32). For two
kinds $k\ne l$ and $s,t\ge1$
([`pairCorrelator_two_ne_succ`](../W1Infinity/Calogero/FourPoint.lean))

$$
\langle U_s^{(k)}(x)U_t^{(l)}(y)\rangle=(-1)^s\binom{s+t-2}{s-1}
\frac{\lambda_k\cdots(\lambda_k-s+1)\thinspace\lambda_l\cdots(\lambda_l-t+1)}
{\lambda_j\thinspace(x-y)^{s+t}} .
$$

## Recover the algebra

The argument of the previous guide works for pairs, too. Take a vertex algebra with
a linear functional, and suppose that two fields between its modules have a product
of the form above, with some fields $W_d$ and the exponent $\lambda=\beta(\beta-1)\psi$,
where $1+\lambda$ is not one of the numbers $0,1,2,\ldots$ Suppose that for every $n$ the
correlator of $n$ such products is normalized and satisfies $H_xG=H_{x'}G$ for equal
particles,

$$
H=\sum_i\partial_i^2-\beta(\beta-1)\sum_{i\ne j}\frac{1}{(x_i-x_j)^2} .
$$

Then the $W_d$ generate $W_{1+\infty}$ with the parameters $(\beta,1-\beta,-1)$ and
the level $\psi$, up to null vectors. So the equation with two Hamiltonians, with the
normalization, determines the algebra. The definition `HasPairCorrelators` contains
only the condition on the fields $W_d$. There is a related theorem of Bajnok,
[arXiv:hep-th/9907121](https://arxiv.org/abs/hep-th/9907121): the singular vectors of
the simplest degenerate representation of a W-algebra determine its commutation
relations.

```lean
import W1Infinity.Calogero.PairReconstruction

open VertexAlgebraTools W1Infinity W1Inf Calogero

example {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V]
    [Module R V] [VertexAlgebraTools.VertexAlgebra R V] {ω : V →ₗ[R] R} {W : ℕ → V} {β ψ : R}
    (h₀ : ∀ m : ℕ, IsUnit (1 + β * (β - 1) * ψ - m))
    (h : HasPairCorrelators ω W (β * (β - 1)) (β * (β - 1) * ψ)) :
    GeneratesSimpleQuotient β (1 - β) ψ ω
      (fun s => VertexAlgebraTools.descPoch (β * (β - 1) * ψ) s • W s) :=
  h.generatesSimpleQuotient h₀
```

## Recover the modules

A degenerate field creates a vector $\varphi_k^\mp(0)|0\rangle$ from the vacuum, and this
vector generates a module. The correlators determine this module as well, up to its null
vectors. Let $\chi$ be a linear functional on a module. A *null vector* is a vector $x$ with
$\chi(a_{(n)}x)=0$ for all $a$ and $n$. Such vectors do not contribute to correlators.

For any vertex algebra there is a general argument. Take a module that is generated by a
vector $v$, and fields $a,b,\ldots$ that generate the algebra. The numbers
$\chi(a_{(m)}b_{(n)}\cdots v)$ are the coefficients of the correlators
$\langle\chi|a(x)b(y)\cdots|v\rangle$. Two modules with the same numbers have isomorphic
quotients by the null vectors
([`VertexModule.exists_nullQuotient_equiv_of_sameMatrixElements`](../VertexAlgebraTools/Modules/NullVectors.lean)).
In the approach of Gaberdiel and Goddard,
[arXiv:hep-th/9810019](https://arxiv.org/abs/hep-th/9810019), §§8–9, representations are
defined by such correlators, which are called amplitudes there. In our case these are the
correlators of currents with one pair of degenerate fields, one field at $0$ and the other
one at $\infty$. One gets them from the correlators of pairs by expanding all pairs but one.
This last step is not proved in Lean, and the next argument does not need it.

If the algebra is known, one four-point function is enough. Put $\varphi_k^-$ or
$\varphi_k^+$ at $0$ and its partner at $\infty$. Take a second pair of another kind $l$ at
$x$ and $x'$, where $1+\lambda_l$ is not one of the numbers $0,1,2,\ldots$ Then the function
$1-\eta/\lambda_j$ becomes

$$
1+\frac{x'-x}{\lambda_j\thinspace x}\qquad\text{or}\qquad
1-\frac{x'-x}{\lambda_j\thinspace x'} .
$$

The coefficients of $x^{-d}(x'-x)^d$ are the eigenvalues of the zero modes of the fields
$W_d$ of the second pair on the vector $\varphi_k^\mp(0)|0\rangle$. Up to the factors in the
definition of $W_d$ these are its weights for the currents $U_d^{(l)}$. In the first case
the expansion stops at $d=1$: except for the charge, all these weights are zero.

An irreducible module with a highest weight vector $v$ is determined by the weights of $v$.
Consider the expectation value of $\varphi_l^-(x)\varphi_l^+(x')$ in $v$, without the power
of $x'-x$. The module is the one of $\varphi_k^-$ if and only if this is the first function,
and the one of $\varphi_k^+$ if and only if it is the second one
([`isEndVector_left_iff`, `isEndVector_right_iff`](../W1Infinity/Degenerate/ModuleReconstruction.lean)).
In Lean `IsEndVector` contains the equations of the vector $\varphi_k^\mp(0)|0\rangle$. The
modes $J_1,J_2,\ldots$ annihilate it, its charge and its conformal weight are given, and it
satisfies a linear relation at level two. Conversely, every vector $w$ of a module with these
properties is the vector $\varphi_k^\mp(0)|0\rangle$ of exactly one degenerate field from the
vacuum module to this module. On an element $a$ of the algebra this field is
$\varphi(x)a=e^{xL_{-1}}Y(a,-x)w$
([`bijOn_leftEnd`, `bijOn_rightEnd`](../W1Infinity/Degenerate/VacuumFields.lean)).

```lean
import W1Infinity.Degenerate.ModuleReconstruction

open VertexAlgebraTools W1Infinity GeneratingFunctions W1Infinity.W1Inf Calogero Degenerate

example {K : Type*} [Field K] [Algebra ℚ K] {ε : Fin 3 → K} (hε : ∑ i, ε i = 0)
    {ψ : K} {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K (ε 0) (ε 1) ψ) M] {ω : ℕ → K} {v : M}
    (hv : IsHighestWeight (ε 0) (ε 1) ψ M ω v)
    (hM : VertexModule.IsIrreducible K (W1Inf K (ε 0) (ε 1) ψ) M)
    {χ : M →ₗ[K] K} (hχ : χ v = 1) {k l j : Fin 3} (hkl : k ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hl : ε l ≠ 0) (h₀ : ∀ m : ℕ, 1 + exponent ε ψ l - m ≠ 0)
    (h : ∀ d : ℕ, χ (VertexModule.act (R := K) d (pairField ε hε ψ l (d + 1)) v) =
      if d = 0 then (exponent ε ψ j)⁻¹ else 0) :
    IsEndVector (ε 0) (ε 1) ψ (ε k) (ε k)⁻¹ (-(ε k)⁻¹) v :=
  (hv.isEndVector_left_iff hε hM hχ hkl hjk hjl hl h₀).mpr h
```

If no $\varepsilon_i$ is zero, these irreducible modules exist at every level, with the fields
from the vacuum module to them, and they are unique up to isomorphism. At generic levels they correspond to the simplest modules of
$W_\infty$, with the current added: the minimal representations of Gaberdiel and Gopakumar,
[arXiv:1205.2472](https://arxiv.org/abs/1205.2472), which have one state at level one.
(This comparison is not proved in Lean.) Hornfeck,
[arXiv:hep-th/9307170](https://arxiv.org/abs/hep-th/9307170), §3, computed the charges of
spin three, four and five of such modules. Gaberdiel and Gopakumar, §3.1 and Appendix B,
found that all charges are determined.

For irrational $\varepsilon_2/\varepsilon_1$ the irreducible module of $\varphi_k^-$ has a
basis labelled by plane partitions with one box at infinity in the direction $k$
([`IsEndVector.exists_basis`](../W1Infinity/Degenerate/PlanePartitions.lean)). Conversely, let
$M$ be the irreducible module with one box at infinity in the direction $k$, at any level. Then the
highest weight vector of $M$ is the vector $\varphi_k^-(0)|0\rangle$ of a degenerate field from the
vacuum module to $M$ (`IsHighestWeight.exists_leftEnd_iff` in the same file). Gaberdiel,
Gopakumar, Li and Peng, [arXiv:1702.05100](https://arxiv.org/abs/1702.05100), §2.1, describe
the minimal representations in this way. At generic levels all these plane partitions occur.
At special levels those that contain a certain box are left out. The module of
$\varphi_k^+$ is the conjugate one. [Guide 6](Boxes.md) is about the modules for all Young diagrams. That the
larger ones appear in products of several degenerate fields is not treated here.

## Fields of all three kinds

On one boson of the kind $j$, which has the level $-\varepsilon_j/\sigma_3$, the vertex
operators give the degenerate fields of the two other kinds $k$ and $l$. The Miura
operator of the kind $j$ has order one there,
$-\varepsilon_j\partial+\varepsilon_k\varepsilon_lJ(x)$. Let $S$ be a module of
$W_{1+\infty}$ at any level. On the tensor product with $S$ as the second factor
$\varphi_k^-\otimes1$ is a degenerate field again, and so is $1\otimes\varphi_k^+$ if $S$
is the first factor. The levels add up, so all levels occur
([`isInsertion_fieldLeft_tensor`](../W1Infinity/Degenerate/FockFields.lean)). The order
matters, because the coproduct is not symmetric.

Now take two bosons, the first one of the kind $j$ and the second one of another kind.
The second one has a field $\varphi_j^-$. Act on its position with the Miura operator of
the first boson,

$$
(-\varepsilon_j\partial+\varepsilon_k\varepsilon_lJ(x))\thinspace\varphi_j^-(x) .
$$

This is a degenerate field of the kind $j$ on the tensor product. Gaiotto and Rapčák give
it as an example, (3.38), of their general rule for compositions, (3.23). In Lean this is
proved for every Miura operator of finite order in the first factor and every field
$\varphi^-$ of the same kind in the second one
([`isInsertion_composeLeft`](../W1Infinity/Degenerate/LineComposition.lean)). For
$\varphi^+$ the two factors are exchanged.

So two bosons carry fields of all three kinds. The correlator with one field
$\varphi^-$ of each kind is, up to a constant,

$$
\frac{\varepsilon_1x_1+\varepsilon_2x_2+\varepsilon_3x_3}{(x_1-x_2)(x_1-x_3)(x_2-x_3)}
$$

([`threeKindsCorrelator_mul`](../W1Infinity/Degenerate/TwoBosons.lean)). It is
annihilated by the Hamiltonian with three kinds of particles. One boson does not
provide such a function, as Gaiotto and Rapčák remark after (2.34).

The equation with two Hamiltonians is one of infinitely many. The functions
$\sum_i\varepsilon_{k_i}^{-1}x_i^n$ and the operator $-H_x$ generate a representation
of the algebra of M2 branes, (2.15) in the same paper. Apply a product of degenerate
fields and Miura operators to the vacuum. For every element of the algebra the action
from the left, on the points and on the module, agrees with the action of the same
element from the right
([`leftHom_junction`](../W1Infinity/Degenerate/Junctions.lean)). Gaiotto and Rapčák state
this for one boson, (2.39), and conjecture such a formula for degenerate fields of all
three kinds, (4.28). Gaiotto, Rapčák and Zhou,
[arXiv:2309.16929](https://arxiv.org/abs/2309.16929), Corollary 8, proved it for Miura
operators of one kind, also for matrices of fields. The next guide introduces the
algebra.

[Previous · The Calogero Hamiltonian](Calogero.md) · [Next · The affine Yangian](Yangian.md)
