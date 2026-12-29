# From a product of currents to a forbidden box

[WInfinity](README.md) · [Parameter dictionary](Reference.md) · [Worked examples](WorkedExamples.md) · [Import explorer](README.md#choose-a-starting-point)

Why should the kernel of a homomorphism of vertex algebras be described
by a single box? Start with three numbers $L,M,N$. They first count
the factors in a product of free fields. They will reappear as the
coordinates of a box, and finally as the ranks in a BRST reduction.
The two routes to the corner meet in a conformal isomorphism.

Read the sections in order for the argument, or search the explorer for a
theorem. Each code link points to its Lean statement. Names below are relative
to the namespace `W1Infinity`. The literature links say where a definition, a
theorem or a conjecture comes from. The
[last table](Reference.md#where-the-results-come-from) of the reference
collects the sources.

## Currents and free fields

Work over a commutative $\mathbb Q$-algebra $R$. The coefficient
$a_{(n)}b$ multiplies $z^{-n-1}$ in $Y(a,z)b$. Write $\partial$ for
translation and $:ab:$ for $a_{(-1)}b$. A current $j$ of level $\kappa$
has just one possible singular term in its self-product,
$\kappa\mathbf1/z^2$. Substituting this in the mode commutator gives

$$
[j_m,j_n]=m\kappa\thinspace\delta_{m+n,0}\thinspace\mathrm{id}.
$$

In [`IsCurrent.comm_int`](W1Infinity/VertexAlgebra/Current.lean#L42) the binomial coefficient for the double pole
is $m$. In the vacuum representation negative modes multiply by
indeterminates, positive modes differentiate with the indicated factor
and the zero mode vanishes. This polynomial description keeps its meaning
at $\kappa=0$. Dividing by the level to construct a stress tensor would
lose that specialization. See [the first guide](Guides/FreeFields.md)
for the universal property and the oscillator calculation.

## Miura interpolation and generation

Write $\varepsilon_3=-\varepsilon_1-\varepsilon_2$,
$\sigma_2=\sum_{i<j}\varepsilon_i\varepsilon_j$ and
$\sigma_3=\varepsilon_1\varepsilon_2\varepsilon_3$. Let $\psi$ be the current
level. First take $\varepsilon_1,\varepsilon_2$ invertible, put
$\kappa_3=-1/(\varepsilon_1\varepsilon_2)$ and set $\psi=N\kappa_3$. Multiply
the $N$ first-order Miura factors in order. Moving derivatives past the next
current produces derivative corrections. The coefficient $U_s$ of spin $s$ has
leading symbol proportional to the elementary symmetric polynomial of degree
$s$ in the currents. This realization of $W_N$, the quantum Miura
transformation, is due to Fateev and Lukyanov,
Int. J. Mod. Phys. A 3 (1988) 507.

Why can one vary $N$? At fixed weight, increasing the rank eventually leaves
enough generators to distinguish all ordered monomials. From then on the
coordinates of their products are the values at $\lambda=N$ of polynomials in
$\alpha=\varepsilon_3/\varepsilon_1$ and
$\lambda=-\varepsilon_1\varepsilon_2\psi$
([`Construction.structure_constants_polynomial`](W1Infinity/Construction/Interpolation/Coordinates.lean#L376)). Infinitely many ranks
determine each polynomial ([`Fock.wInfStructConst_unique`](W1Infinity/Construction/Interpolation/Constants.lean#L52)). Procházka,
[arXiv:1411.7697](https://arxiv.org/abs/1411.7697), §3, studied these operator
products and their continuation in $N$. Linshaw,
[arXiv:1710.02275](https://arxiv.org/abs/1710.02275), Theorems 5.1 and 7.4,
constructed the universal algebra, without the current, and proved that the
structure constants of $W_N$ are rational functions of $N$ and the level.
Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929),
proved for every matrix rank that the structure constants are polynomials if the
coefficients of the Miura operators are taken as generators, and constructed the
universal algebra in this way (Proposition 4.4.3 and Theorem 6). The library
treats matrix rank one, with another proof of the polynomiality.

There is a second issue. Substitution in these polynomials introduces
denominators. After rescaling $U_s$ to
$u_s=\varepsilon_1^{s-1}\varepsilon_2^{-1}U_s$, a power of $\varepsilon_1$
clears them for singular products of generators
([`exists_pow_mul_normConst_mem`](W1Infinity/Integral/Normalized.lean#L249)). Symmetry gives the other denominator
bound. The two variables are relatively prime in the universal polynomial
ring. The resulting [`latticeVertexAlgebra`](W1Infinity/Integral/Lattice.lean#L364) can be specialized to **any**
$\varepsilon_1,\varepsilon_2,\psi$ in $R$. Gaiotto, Rapčák and Zhou have an
integral form for every matrix rank, with coproduct and counit
([§4.6](https://arxiv.org/html/2309.16929v3#S4.SS6)). They rescale by
$\varepsilon_1^{s-1}$ only and use the parameter $-\varepsilon_2\psi$.

In [`W1Inf`](W1Infinity/Definition.lean#L36), `gen s` denotes $u_{s+1}$. Ordered derivative words give a PBW
basis ([`W1Inf.basis_eq_derivWord`](W1Infinity/Definition.lean#L214)). In particular the vacuum character is
$\prod_{d\ge1}(1-q^d)^{-d}$, since in weight $d$ there is one letter from each
spin $1,\ldots,d$. This is the first hint of plane partitions. The current
$J=u_1$ has level $\psi$ ([`W1Inf.current_one`](W1Infinity/LowSpin.lean#L191)). The conformal vector in
[`W1Inf.virasoro`](W1Infinity/LowSpin.lean#L318) is

$$
T=u_2-\tfrac12\varepsilon_1\varepsilon_2:JJ:
-\tfrac12(\sigma_3\psi+\varepsilon_3)\partial J,\qquad
c=-\sigma_2\psi-\sigma_3^2\psi^3.
$$

Strong generation allows derivatives and normal products. Ordinary vertex
generation also allows singular products. With those products, $J,T$ and the
distinguished spin-three field $V$ suffice. In [`W1Inf.spin3_gen_coeff`](W1Infinity/Generation.lean#L209) the
new term in $V_{(1)}u_s$ is $(s+1)u_{s+1}$ beyond words of lower spin, so
induction applies ([`W1Inf.eq_top_of_mem`](W1Infinity/Generation.lean#L373)).

The permutations of $\varepsilon_1,\varepsilon_2,\varepsilon_3$ give
isomorphisms that fix $J,T,V$. This property determines them
([`W1Inf.triality_unique`](W1Infinity/Triality.lean#L456)), and they compose like the permutations
([`W1Inf.triality_comp`](W1Infinity/Triality.lean#L463)). No irrationality enters here. For $W_\infty$ this
triality was found by Gaberdiel and Gopakumar,
[arXiv:1205.2472](https://arxiv.org/abs/1205.2472), §2.2.

## Correlators and Calogero Hamiltonians

Let $\varepsilon_3$ be a unit and normalize the Miura operator so that it begins
with a power of $\partial$. Write $M(x)=\sum_sU_s(x)\partial^{\lambda-s}$ with
$U_0=\mathbf1$. The vacuum correlator of $M(x_1),\ldots,M(x_n)$ is an operator in
$n$ variables. For one boson Wick's theorem gives

$$
F_n(c)=\sum_{\mathrm{pairings}}\ \prod_{\mathrm{pairs}}\frac{c}{(x_i-x_j)^2}
\prod_{\mathrm{others}}\partial_k,\qquad c=-\sigma_3/\varepsilon_3^3 .
$$

At the level $\psi$ the correlator is $F_n(c)^\lambda$ with
$\lambda=-\varepsilon_1\varepsilon_2\psi$ ([`W1Inf.cor_tgen`](W1Infinity/Correlators/Miura.lean#L59),
[`W1Inf.sphereCor_eq_coeff`](W1Infinity/Correlators/Pseudo.lean#L443)). This is Corollary 9
of Gaiotto, Rapčák and Zhou,
[arXiv:2309.16929](https://arxiv.org/abs/2309.16929), at matrix rank one.

The same operator solves an equation. It commutes with the Calogero Hamiltonian
$\sum_i\partial_i^2-c\sum_{i\ne j}(x_i-x_j)^{-2}$, and no other normalized
operator with the exponent $\lambda$ does ([`Calogero.eq_wickPowerFactor_iff`](W1Infinity/Calogero/Powers.lean#L315)).
*Normalized* means that the leading coefficient is one and that a coefficient
with $s$ derivatives less is a homogeneous polynomial of degree $s$ in the
$1/(x_i-x_j)$. This is automatic for fields of the right weights
([`exists_rational_cor`](W1Infinity/Correlators/Rational.lean#L171)).

Triality gives a Miura operator $M^{(k)}$ for each $\varepsilon_k$, with the
exponent $\lambda_k=-\sigma_3\psi/\varepsilon_k$. Mix them freely, with the
direction $k_i$ at $x_i$. If the $\varepsilon_{k_i}$ are units, the correlator is
the only normalized operator with the exponents $\lambda_{k_i}$ that commutes with
the Hamiltonian

$$
\sum_i\varepsilon_{k_i}\partial_i^2
+\sum_{i\ne j}\frac{\sigma_3}{\varepsilon_{k_i}\varepsilon_{k_j}}\frac{1}{(x_i-x_j)^2}
$$

of Gaiotto and Rapčák, [arXiv:2012.04118](https://arxiv.org/abs/2012.04118),
(2.15) ([`Calogero.eq_miuraCorrelator_iff`](W1Infinity/Calogero/SphereCorrelators.lean#L138)).
The level does not occur in it. So solutions at the levels $\psi$ and $\chi$
compose to the solution at the level $\psi+\chi$
([`Calogero.miuraCorrelator_add`](W1Infinity/Calogero/Coproduct.lean#L242)). In the
algebra this is the coproduct, which composes two copies of $M^{(k)}$ for each $k$
([`Calogero.coprod_miuraCoeff`](W1Infinity/Calogero/Coproduct.lean#L160)) and commutes
with triality ([`Calogero.triality_coprod`](W1Infinity/Calogero/Coproduct.lean#L127)).

Conversely, start with fields $U_s$ in any vertex algebra with a linear
functional, take any exponent $\lambda$, and form $M(x)$ as above. If for every $n$
the correlators are normalized and commute with the Hamiltonian for equal particles
and $c=\beta(\beta-1)$, with $\beta$ and $\beta-1$ units, the fields generate
$W_{1+\infty}$ with the parameters $(\beta,1-\beta,-1)$ and the level $\lambda/c$,
up to null vectors
([`Calogero.HasCalogeroCorrelators.generatesSimpleQuotient`](W1Infinity/Calogero/Reconstruction.lean#L143)).
For one kind of particles Gaiotto and Zeng,
[arXiv:2603.08783](https://arxiv.org/abs/2603.08783), §3.3, had observed that the
correlators commute with the Hamiltonian, and that a larger symmetry determines
them. [Guide 3](Guides/Calogero.md) begins with two points.

## Degenerate fields and pairs

A Miura operator has an integral kernel. The kernel of $\partial^\alpha$ is a multiple
of $(x'-x)^{-1-\alpha}$, so the one of $M^{(k)}$ is, up to a constant,

$$
(x'-x)^{-1-\lambda_k}\sum_{d\ge0}W_d(x)(x'-x)^d,\qquad
W_d=\frac{U_d^{(k)}}{\lambda_k(\lambda_k-1)\cdots(\lambda_k-d+1)} .
$$

Gaiotto and Rapčák, [arXiv:2012.04118](https://arxiv.org/abs/2012.04118), §3.4,
recognize in it, for one free boson, the product of two degenerate fields
$\varphi_k^-(x)$ and $\varphi_k^+(x')$ of the charges $\mp1/\varepsilon_k$ and the weight
$(1+\lambda_k)/2$, in the channel of the vacuum. Gaiotto and Zeng,
[arXiv:2603.08783](https://arxiv.org/abs/2603.08783), (3.19)–(3.21), state this for all
three kinds. In Lean the fields are operators between modules at any level, with
prescribed commutators with $J$ and with the mode $V_{(0)}$ of the field $V$ of spin
three. If their product begins with the identity, it gives the Miura operator on every
module ([`Degenerate.fusion_eq_miuraField`](W1Infinity/Degenerate/MiuraPairs.lean#L424)),
and its coefficients are the fields $W_d$, if $1+\lambda_k$ is not one of the numbers
$0,1,2,\ldots$
([`Degenerate.fusion_eq_pairField`](W1Infinity/Degenerate/PairFields.lean#L49)).

Let $1+\lambda_k$ be different from $0,1,2,\ldots$ An operator commutes with the
Hamiltonian if and only if its kernel $G(x,x')$ satisfies $H_xG=H_{x'}G$, with one copy
of the Hamiltonian for each half of the points
([`Calogero.commutesWith_ofFam_iff`](W1Infinity/Calogero/PairKernel.lean#L289)). Call $G$
normalized if the operator is. The correlator of $n$ pairs of degenerate fields, of any
kinds, is the only normalized solution of this equation
([`Calogero.eq_pairCorrelator_iff`](W1Infinity/Calogero/PairCorrelators.lean#L138),
[`Degenerate.coeff_expand_pairCorrelator`](W1Infinity/Degenerate/PairFields.lean#L85)).
For two pairs it is an explicit function of the cross ratio
$\eta=(x_1'-x_1)(x_2'-x_2)/((x_1-x_2)(x_1'-x_2'))$, up to the two-point functions:

$$
{}_2F_1\Bigl(-\frac{\varepsilon_{k+1}}{\varepsilon_k},-\frac{\varepsilon_{k+2}}{\varepsilon_k};
-\lambda_k;\eta\Bigr)\quad\text{for equal kinds},\qquad
1-\frac{\eta}{\lambda_j}\quad\text{for different kinds},
$$

where $j$ is the direction that does not occur
([`Calogero.pairCorrelator_two_same`](W1Infinity/Calogero/FourPoint.lean#L95),
[`Calogero.pairCorrelator_two_ne`](W1Infinity/Calogero/FourPoint.lean#L124)). For $W_N$
such functions are known: Fateev and Litvinov,
[arXiv:0709.3806](https://arxiv.org/abs/0709.3806), (2.35)–(2.41), treat four-point
functions with a degenerate field at every central charge, and Papadodimas and Raju,
[arXiv:1108.3077](https://arxiv.org/abs/1108.3077), §3.1, give explicit formulas for the
minimal models. Gaiotto and Zeng, §3.3, derived the differential equation of the first
function from $H_xG=H_{x'}G$. The expansion of the second pair in $x_2'-x_2$ gives the
correlators of the currents $U_s^{(l)}$ between two degenerate fields.

The converse holds for pairs, too. Take the coefficients of the product of two fields
with the exponent $\lambda$, where $1+\lambda$ is not one of the numbers $0,1,2,\ldots$
Suppose that for every $n$ the correlator of $n$ such products is normalized and
satisfies $H_xG=H_{x'}G$ for equal particles and $c=\beta(\beta-1)$, with $\beta$ and
$\beta-1$ units. Then the coefficients generate $W_{1+\infty}$ with the parameters $(\beta,1-\beta,-1)$ and the
level $\lambda/c$, up to null vectors
([`Calogero.HasPairCorrelators.generatesSimpleQuotient`](W1Infinity/Calogero/PairReconstruction.lean#L99)).

The correlators also determine the modules that degenerate fields generate, up to null
vectors. For every vertex algebra, the matrix elements of products of generating fields
between a vector and a functional determine the module generated by the vector, up to the
vectors $x$ with $\chi(a_{(n)}x)=0$ for all $a$ and $n$, where $\chi$ is the functional
([`VertexModule.exists_equiv_nullQuotient`](W1Infinity/VertexAlgebra/ModuleRadical.lean#L149)).
For $W_{1+\infty}$ much less is enough. The modes $J_m$, $m>0$, annihilate the vector
$\varphi_k^\mp(0)|0\rangle$, it has the charge $\mp1/\varepsilon_k$, and it satisfies one
linear relation at level two. This implies that it is a highest weight vector for the
fields of all spins
([`Degenerate.IsEndVector.exists_isHighestWeight`](W1Infinity/Degenerate/HighestWeights.lean#L279)).
On $\varphi_k^-(0)|0\rangle$ all weights for the currents of another kind are zero, except
for the charge
([`Degenerate.IsEndVector.act_miuraField_left`](W1Infinity/Degenerate/CurrentWeights.lean#L361)).
The weights are the coefficients of four-point functions. Let $\varphi_l^-(x)\varphi_l^+(x')$
be a pair of another kind $l$ with $1+\lambda_l$ different from $0,1,2,\ldots$ In the
function $1-\eta/\lambda_j$ let the first point of the pair of the kind $k$ be $0$ and the
second one $\infty$. An irreducible module is the one of $\varphi_k^-$ if and only if this is
the expectation value of the product in its highest weight vector, without the power of
$x'-x$. With $0$ and $\infty$ exchanged the same is true for $\varphi_k^+$
([`W1Inf.IsHighestWeight.isEndVector_left_iff`](W1Infinity/Degenerate/ModuleReconstruction.lean#L232),
[`W1Inf.IsHighestWeight.isEndVector_right_iff`](W1Infinity/Degenerate/ModuleReconstruction.lean#L251)).
For irrational $\varepsilon_2/\varepsilon_1$ the irreducible module of $\varphi_k^-$ has a
basis labelled by plane partitions with one box at infinity in the direction $k$, at
generic levels by all of them
([`Degenerate.IsEndVector.exists_basis`](W1Infinity/Degenerate/PlanePartitions.lean#L127)).
Hornfeck, [arXiv:hep-th/9307170](https://arxiv.org/abs/hep-th/9307170), §3, computed the
charges of spin three, four and five of such modules. Gaberdiel and Gopakumar,
[arXiv:1205.2472](https://arxiv.org/abs/1205.2472), §3.1 and Appendix B, found for
$W_\infty$ that the null vectors determine all charges.

Degenerate fields need not come in pairs. For any product of fields $\varphi^-$,
$\varphi^+$ and Miura operators the commutator with $V_{(0)}$ is given by two
Hamiltonians, up to terms with the current that vanish between vacua. One acts on the
positions of the $\varphi^-$ and, from the left, on the Miura operators. The other one
acts on the positions of the $\varphi^+$ and, from the right, on the Miura operators
([`Degenerate.IsInsertion.family`](W1Infinity/Degenerate/InsertionProducts.lean#L162)).
For fields of two types in $W_N$ an equation with two Calogero Hamiltonians is due to
Estienne, Bernevig and Santachiara, [arXiv:1005.3475](https://arxiv.org/abs/1005.3475),
(45). The Hamiltonian belongs to a representation of the algebra of M2 branes. For
products applied to the vacuum the action from the left, on the points and on the module,
agrees with the action of the same element from the right, for the whole algebra
([`Degenerate.leftHom_junction`](W1Infinity/Degenerate/Junctions.lean#L724)). Gaiotto and
Rapčák conjecture such a formula for degenerate fields of all three kinds, (4.28).

The coproduct has a counterpart, too. Let a Miura operator of finite order in the first
tensor factor act on the position of a field $\varphi^-$ in the second one. The result is
a field $\varphi^-$ of the tensor product
([`Degenerate.isInsertion_composeLeft`](W1Infinity/Degenerate/LineComposition.lean#L340)).
For $\varphi^+$ the two factors are exchanged. This is a case of the composition (3.23) of
Gaiotto and Rapčák. [Guide 4](Guides/DegenerateFields.md) starts with one boson.

## The commutant and the recognition problem

When $\psi$ is a unit, [`W1Inf.decoupleU1`](W1Infinity/WInfty.lean#L81) splits off the Heisenberg algebra.
Its commutant $W_\infty$ has stress tensor
$T'=T-:JJ:/(2\psi)$ of charge $c-1$. Two separate questions arise.

**When are two commutants in this family conformally isomorphic?**
By [`W1Inf.wInfty_equiv_iff_ope`](W1Infinity/WInftyClassification.lean#L71), precisely when $c-1$ and $\mu/\rho$ agree
and $\psi'=s^2\psi$ for a unit $s$. Here $\mu,\rho$ are coefficients
in the primary operator products and $2\psi\rho=1$. This chart includes
$\mu=0$. At $\varepsilon_1=\varepsilon_2=0$ the two scalar coordinates
alone cannot distinguish $\psi$ from $-\psi$ over an ordered field
([`W1Inf.wInfty_zero_not_equiv_neg`](W1Infinity/WInftyClassification.lean#L89)). Over an algebraically closed field the
square condition is automatic and every pair occurs ([`W1Inf.exists_opeCoordinates`](W1Infinity/WInftyClassification.lean#L120)).

**How does one recognize the full algebra from abstract fields?**
Linshaw, [arXiv:1710.02275](https://arxiv.org/abs/1710.02275), answered this
question for the commutant. A universal algebra $\mathcal W(c,\lambda)$ with
two parameters exists and is unique
([Theorem 5.1](https://arxiv.org/html/1710.02275v5#S5.Thmthm1)). A simple
vertex algebra generated by a conformal vector and a primary field of weight
three, with the prescribed low operator products, is a simple quotient of it
([Theorem 5.2](https://arxiv.org/html/1710.02275v5#S5.Thmthm2)).

[`W1Inf.W1Inf_uniqueness`](W1Infinity/UniquenessU1.lean#L287) keeps the current. It assumes a basis and derives
the products of the field of weight three. Take an algebraically closed field
of characteristic zero. Assume a primary current $a$ of nonzero level
$\kappa$, a conformal vector $\omega$ of charge $c$, a primary $w$ of weight
three commuting with $a$, and a vertex endomorphism sending $(a,\omega,w)$ to
$(-a,\omega,-w)$. Require a basis of derivative words in

$$
a,\quad \omega-:aa:/(2\kappa),\quad w,\quad w_{(1)}w,\quad
w_{(1)}(w_{(1)}w),\ldots
$$

with every list of letters represented up to permutation. This is stronger
than generation. The proof removes the current, recovers the operator
products in the commutant, then restores the current. It produces
$\mu,\rho$ and, **if $\rho\ne0$**, an equivalence identifying the stress
tensor, $w$ and the current up to the stated rescaling of the current.
The implication makes no classification claim for $\rho=0$.

## Linshaw's normalization and the principal curve

To compare a fixed field with
[Linshaw, §5](https://arxiv.org/html/1710.02275v5#S5), choose $s$ with
$s^2\mu=1$. Rescaling the spin-three field by $s$ gives Linshaw's parameter
$\lambda=s^2\rho$, and $\lambda r=1$ for $r=\mu/\rho$
([`W1Inf.linshaw_rescale`](W1Infinity/WInftyClassification.lean#L153)). Conversely, for any charge and any $\lambda\ne0$
over an algebraically closed field of characteristic zero, one can choose
parameters realizing these normalized products ([`W1Inf.exists_linshaw_ope`](W1Infinity/WInftyClassification.lean#L166)).

What does finite Miura rank imply? Use the symmetric parameters
$\lambda_i=-\varepsilon_j\varepsilon_k\psi$, for distinct $i,j,k$, of
Procházka, [arXiv:1411.7697](https://arxiv.org/abs/1411.7697), (50)–(52). Here
$n=\lambda_3$ is the rank variable. Put $c'=c-1$. Then
$c'=\prod_i(\lambda_i-1)$ ([`W1Inf.centralCharge_eq_prod`](W1Infinity/Uniqueness.lean#L255)) and
$r=\prod_i(\lambda_i-2)$ ([`W1Inf.muOf_eq_prod`](W1Infinity/Uniqueness.lean#L261)). Eliminating $\lambda_1$ and
$\lambda_2$ gives

$$
(n-2)(3n^2-n-2+c'(n+2))=(n-1)(n+1)r.
$$

This holds even at $r=0$ ([`W1Inf.linshaw_principal_curve`](W1Infinity/WInftyClassification.lean#L177)). At integer rank
$N\ge3$, multiplying by $\lambda$ when $\lambda r=1$ gives equation (7.7) of
Linshaw ([`W1Inf.linshaw_polynomial`](W1Infinity/WInftyClassification.lean#L191)).
[Theorem 7.4](https://arxiv.org/html/1710.02275v5#S7.Thmthm4) there also
identifies the simple quotient on this curve with the principal W-algebra of
$\mathfrak{sl}_N$. The Lean statement is only the equation. It neither
identifies this quotient nor constructs an algebra over
$\mathbb C[c',\lambda]$.

## Affine Yangian and the M2 image

The affine Yangian of $\mathfrak{gl}_1$ and its action on modules of
W-algebras come from Schiffmann and Vasserot,
[arXiv:1202.2756](https://arxiv.org/abs/1202.2756), and Maulik and Okounkov,
[arXiv:1211.1287](https://arxiv.org/abs/1211.1287). Arbesfeld and Schiffmann,
[arXiv:1209.0429](https://arxiv.org/abs/1209.0429), and Tsymbaliuk,
[arXiv:1404.5240](https://arxiv.org/abs/1404.5240), §1.3, gave presentations.
The library uses the second one, with generators $e_j,f_j,\psi_j$ for $j\ge0$.

On a vertex module, [`W1Inf.yangian_relations`](W1Infinity/Yangian/Action.lean#L48) gives an affine Yangian action
with $e_0=J_{-1}$, $f_0=-J_1$, $\psi_0=\psi\thinspace\mathrm{id}$,
$\psi_1=J_0$ and $\psi_2=2L_0$, as in Procházka,
[arXiv:1512.07178](https://arxiv.org/abs/1512.07178), §5.4. Indeed
$[J_{-1},-J_1]=\psi\thinspace\mathrm{id}$. Higher generators come from
commutators with a Hamiltonian. The [Yangian guide](Guides/Yangian.md)
explains why the sums act on vectors.

The algebra of M2 branes, with generators $t_{n,m}$, is a version of the
deformed double current algebra of $\mathfrak{gl}_1$. N. Guay introduced such
algebras for $\mathfrak{sl}_n$. Costello,
[arXiv:1705.02500](https://arxiv.org/abs/1705.02500), found algebras of this kind
as algebras of operators on M2 branes. For $\mathfrak{gl}_1$ Etingof, Kalinov and
Rains, [arXiv:2005.13604](https://arxiv.org/abs/2005.13604), §4, gave generators
and relations. Gaiotto and Rapčák,
[arXiv:2012.04118](https://arxiv.org/abs/2012.04118), call the algebra $\mathsf A$
and map it to the affine Yangian in
[§4](https://arxiv.org/html/2012.04118v1#S4) and
[Appendix A.7](https://arxiv.org/html/2012.04118v1#A1.SS7).

[`Yangian.Shifted.m2ToYangian`](W1Infinity/Yangian/Shifted/Homomorphism.lean#L63) is this map, up to one sign, for **arbitrary**
$\sigma_2,\sigma_3\in R$. It sends $t_{0,0}$ to $\psi_1$, $t_{0,m+1}$ to
$-(\mathrm{ad}\thinspace f_1)^mf_0/m!$ and $t_{2,0}$ to $[e_2,e_1]$. Recursion
constructs the other modes. Checking the cubic relations is the main step in
[`Yangian.Shifted.m2Relations`](W1Infinity/Yangian/Shifted/Homomorphism.lean#L59). Compare their (4.4), which is
(167) in the HTML version. The relation
$[[t_{2,0},t_{0,1}],t_{0,1}]=2t_{0,0}$ and the first two values determine the
sign of the third one. Gaiotto, Rapčák and Zhou, (9.9), have the same map with
$e_j$ and $f_j$ exchanged, up to signs.

Both papers list all $\psi_j$ among the generators of the image, in
Appendix A.7 and in Proposition 9.2.2. If $\psi_0$ is a number, the image
contains all of them. Inside the Yangian $\psi_0$ is an independent central
element, and the image does not contain it. Write $S$ for this image and $D$ for the
subalgebra generated by all the standard generators except $e_0$. Shifted affine
Yangians of $\mathfrak{gl}_1$ come from Kodera and Nakajima,
[arXiv:1608.00875](https://arxiv.org/abs/1608.00875), §6(v). In their affine
Yangian $\psi_0$ is zero. At this value $D$ corresponds, up to rescaling, to the
algebra $Y_1$ in their Remark 6.15, with $e_j$ and $f_j$ exchanged. Inside the Yangian $Y$ one has

$$
S\subsetneq D=S[\psi_0]\subsetneq Y\qquad (R\ne0).
$$

See [`Yangian.Shifted.shifted_eq_range_sup`](W1Infinity/Yangian/Shifted/Image.lean#L112),
[`Yangian.Shifted.m2_range_lt_shifted`](W1Infinity/Yangian/M2Vacuum.lean#L146) and
[`Yangian.Shifted.shifted_lt_top`](W1Infinity/Yangian/MissingMode.lean#L248). In every representation with scalar
$\psi_0$, including zero, $D$ and $S$ have the same image
([`Yangian.Shifted.map_shifted_of_level`](W1Infinity/Yangian/Shifted/Image.lean#L123)). To test a vertex module map one
must still check the extra creation mode ([`W1Inf.isHom_iff_m2`](W1Infinity/Yangian/M2Action.lean#L92)). The
[vacuum projection](WorkedExamples.md) witnesses the obstruction
([`W1Inf.exists_m2_endomorphism_not_isHom`](W1Infinity/Yangian/VacuumLine.lean#L94)).

The library does not prove that `m2ToYangian` is injective. Over
$\mathbb C[\varepsilon_1,\varepsilon_2]$ this follows from
[Proposition 4.6.9](https://arxiv.org/html/2309.16929v3#S4.SS6.SSS9) of
Gaiotto, Rapčák and Zhou. They prove that the map from the M2 algebra to the
modes of $W_{1+\infty}$ is injective, and this map factors through the
Yangian.

## Highest weights and rational functions

Let $K$ be a field of characteristic zero. No independence of the
parameters is required yet. On a nonzero highest weight vector let
$p_n$ be the eigenvalue of $\psi_n$. Every sequence with $p_0=\psi$
occurs ([`W1Inf.exists_irreducible_of_psi`](W1Infinity/Yangian/Existence.lean#L219)). Two irreducible highest weight
modules at this level are isomorphic exactly when the sequences agree
([`W1Inf.IsHighestWeight.exists_linearEquiv_iff_highestPsi`](W1Infinity/Yangian/Classification.lean#L76)).

A module is quasi-finite if it is a sum of finite-dimensional
$L_0$-eigenspaces. Kac and Radul,
[arXiv:hep-th/9308153](https://arxiv.org/abs/hep-th/9308153), introduced this
notion and gave a criterion for $\sigma_3=0$, with another generating
function. For the affine Yangian the criterion is in Procházka,
[arXiv:1512.07178](https://arxiv.org/html/1512.07178v2#S4.SS1), §§4.1–4.2, and
Tsymbaliuk, [arXiv:1404.5240](https://arxiv.org/abs/1404.5240),
Proposition 4.11. For an **irreducible** module with a nonzero highest weight
vector, quasi-finiteness is equivalent to rationality of
$P(u)=\sum_{n\ge0}p_n u^{-n-1}$ ([`W1Inf.isQuasiFinite_iff_rational`](W1Infinity/Yangian/QuasiFinite.lean#L266)). The
Lean theorem uses $\sum_{n\ge0}p_n y^n$. Substituting $y=u^{-1}$ and
multiplying by $u^{-1}$ gives $P(u)$ and preserves rationality. To see why
this test works, consider the first excited space. A dependence between the
creation operators on the highest vector, tested against the lowering
operators, gives a linear recurrence for the $p_n$. A denominator for the
series gives a recurrence in return. Irreducibility and the mode relations
propagate the bound to higher spaces.

Frequently one uses $F(u)=1+\sigma_3P(u)$ instead. At $\sigma_3=0$
this sends **every** sequence to $1$, even two with different $p_1$.
It cannot classify the modules on that locus.

## Plane partitions and ideals

Assume now that $\varepsilon_1,\varepsilon_2$ are linearly independent
over $\mathbb Q$. Equivalently, $\varepsilon_1\ne0$ and
$\Psi=-\varepsilon_2/\varepsilon_1$ lies outside the image of $\mathbb Q$.
All three roots are then nonzero. The level $\psi$ may still vanish.
For a box $b=(i,j,k)$ with
nonnegative coordinates put

$$
h_b=i\varepsilon_1+j\varepsilon_2+k\varepsilon_3,\qquad
v_b=(i+1)(j+1)(k+1).
$$

A plane partition is a finite lower set of boxes. The vacuum has a basis
indexed by **all** such partitions, at every level ([`W1Inf.boxBasis`](W1Infinity/Boxes/VacuumBasis.lean#L404)). The
Yangian raises by adding a box and lowers by deleting a removable one. In
[`W1Inf.exists_yangianF_boxState`](W1Infinity/Boxes/VacuumBasis.lean#L366) the coefficient for $f_r$ has the form
$h_b^r C(\pi,b)$, where $C(\pi,b)=0$ exactly when $\sigma_3\psi+h_b=0$. Use
$r=0$ to test deletion even at height zero. Modules with such bases were
constructed by Feigin, Jimbo, Miwa and Mukhin,
[arXiv:1110.5310](https://arxiv.org/abs/1110.5310), §3, for the quantum
toroidal algebra of $\mathfrak{gl}_1$. For the affine Yangian see Procházka,
[arXiv:1512.07178](https://arxiv.org/html/1512.07178v2#S4.SS3), §§4.3–4.4.

When deletion of $b$ is blocked, the span $I_b$ of partitions
**containing** it is stable. Conversely one separates joint eigenvectors
and uses addition and deletion to classify the ideals ([`W1Inf.isIdeal_iff`](W1Infinity/Boxes/Ideals.lean#L223)).
Equal heights imply that the coordinates differ by a common integer,
since $h_b=(i-k)\varepsilon_1+(j-k)\varepsilon_2$. If no box solves
$\sigma_3\psi+h_b=0$, the algebra is simple. Otherwise all solutions lie
on one diagonal. Moving outward shrinks the ideal. The first box on this
diagonal has a zero coordinate and gives the
radical ([`W1Inf.rad_eq_boxIdeal`](W1Infinity/Boxes/Ideals.lean#L258)).

## Corners and the first relation

Gaiotto and Rapčák, [arXiv:1703.00982](https://arxiv.org/abs/1703.00982),
defined the corner algebras $Y_{L,M,N}[\Psi]$ by the reduction in the
[last section](#brst-cohomology-and-triality). They conjectured that the plane
partitions which avoid one box count the states (§9.3), and suggested a
relation to $W_{1+\infty}$ (§1.4). Procházka and Rapčák,
[arXiv:1711.06888](https://arxiv.org/abs/1711.06888), §2.3, conjectured that
the algebras are truncations of $W_{1+\infty}$. In
[arXiv:1808.08837](https://arxiv.org/abs/1808.08837), §3, they proposed a
description by free fields and Miura operators. Such free-field algebras had been
studied before, by Bershtein, Feigin and Merzon,
[arXiv:1512.08779](https://arxiv.org/abs/1512.08779), §5.5, through the action of
the quantum toroidal algebra on Fock modules, and by Litvinov and Spodyneiko,
[arXiv:1609.06271](https://arxiv.org/abs/1609.06271), through screening operators.

We begin with the free fields. Take $b=(L,M,N)$ and choose the level by
$\sigma_3\psi=-h_b$, the truncation curve (2.14) of arXiv:1711.06888. This
says precisely that $\psi$ is the sum of the levels of $L,M,N$ bosons of the
three kinds ([`W1Inf.sigma₃_mul_cornerLevel_add`](W1Infinity/Boxes/CornerKernel.lean#L229)). Their ordered free-field
construction has image $Y_{L,M,N}$. The kernel is exactly $I_b$
([`W1Inf.ker_corner`](W1Infinity/Boxes/CornerKernel.lean#L238)). Hence the quotient counts partitions **avoiding** $b$
in each weight ([`W1Inf.finrank_corner`](W1Infinity/Boxes/CornerKernel.lean#L252)). The smallest partition containing
it is its lower set, the full cuboid. This explains injectivity below weight
$v_b$ ([`W1Inf.corner_injOn_wt`](W1Infinity/Boxes/CornerKernel.lean#L267)) and the single line of relations there
([`W1Inf.ker_corner_inf_wt`](W1Infinity/Boxes/CornerKernel.lean#L279)). Gaiotto and Rapčák expect the first relation in
this weight (§9.2.3).

Every proper nonzero ideal arises from exactly one such triple
([`W1Inf.IsIdeal.existsUnique_corner`](W1Infinity/Boxes/CornerQuotients.lean#L230)). There are surjections
$Y_{L+r,M+r,N+r}\to Y_{L,M,N}$ for $r\ge0$ ([`W1Inf.exists_corner_tower`](W1Infinity/Boxes/CornerQuotients.lean#L207)).
The corner is simple exactly when $LMN=0$
([`W1Inf.isSimpleVertexAlgebra_YAlgebra_iff`](W1Infinity/Boxes/CornerQuotients.lean#L250)). Finite strong generation has
the same criterion ([`W1Inf.exists_strongGenerators_iff`](W1Infinity/Boxes/StrongGenerators.lean#L546)). In this case the
minimum number of strong generators is $v_b-1$
([`W1Inf.isLeast_card_strongGenerators`](W1Infinity/Boxes/StrongGenerators.lean#L536)).

For a zero label and generic $\Psi$, Creutzig and Linshaw,
[arXiv:2005.10234](https://arxiv.org/abs/2005.10234), proved that the algebra
defined by reduction is a simple quotient of $W_{1+\infty}$ on the truncation
curve (Corollary 1.1) and has this number of strong generators (Theorems 6.1
and 7.1). For all labels, again at generic $\Psi$, the quotient statement is
Theorem 6.2 of Creutzig, Kovalchuk, Linshaw, Song and Suh,
[arXiv:2612.08865](https://arxiv.org/abs/2612.08865). Procházka and Rapčák,
[arXiv:1808.08837](https://arxiv.org/html/1808.08837v1#S4.SS3), §4.3, had
proposed $v_b-1$ generators for all labels, assuming that the generator of spin
$v_b$ has a nonzero coefficient in the first relation. For three positive labels
this coefficient is zero ([`W1Inf.coeff_gen_eq_zero_of_corner_eq_zero`](W1Infinity/Boxes/StrongGenerators.lean#L437)), and
no finite set of fields generates strongly. With all products allowed, the
images of $J,T,V$ generate every corner.

For the labels $(1,1,1)$ compare Gaiotto and Rapčák,
[§7.3](https://arxiv.org/html/1703.00982v2#S7.SS3). The
[small cases](WorkedExamples.md) show how a nontrivial corner of charge zero
can have a one-dimensional simple quotient.

## Determinant and special levels

Which conclusions survive when heights collide? Work first over the universal
polynomial ring. Remove the common polynomial content in
$\varepsilon_1,\varepsilon_2$ from $\sigma_3\psi+h_b$ to obtain $f_b$. In
weight $d$, [`W1Inf.exists_vacDet_eq`](W1Infinity/KacDeterminant/Factorization.lean#L273) factors the vacuum determinant as a
nonzero rational scalar times a product of these $f_b$. Its multiset has
support **exactly** the boxes with a zero coordinate and $v_b\le d$. The proof
finds the roots over a function field, controls the leading coefficient and
uses triality to exclude extra parameter factors. The multiplicities and
scalar are left existential. Procházka,
[arXiv:1411.7697](https://arxiv.org/abs/1411.7697), §4.2, computed the
determinant up to weight eight and found these factors, with their
multiplicities.

After specialization to a characteristic-zero field with $\sigma_3\ne0$, the
radical in weight $d$ is nonzero precisely when one of those boxes satisfies
$\sigma_3\psi+h_b=0$ ([`W1Inf.rad_inf_wt_eq_bot_iff`](W1Infinity/KacDeterminant/NullVectors.lean#L79)). This works at rational
$\Psi$ too. For example, take $(1,1,-2)$ and $\psi=1/2$. Both $(1,0,0)$ and
$(0,1,0)$ meet the equation in weight two. The criterion detects a zero.
Counting these boxes does not determine the dimension of the kernel.

At $(a,-a,0)$ with $a\ne0$ put $c=a^2\psi$. For $c=N\ge0$ integral the first
null has weight $N+1$, while for $c=-N$ with $N>0$ integral it has weight
$(N+1)^2$. The respective boxes are $(0,0,N)$ and $(N,N,0)$. Other charges
have no nulls ([`W1Inf.rad_inf_wt_eq_bot_iff_of_eps₃_eq_zero`](W1Infinity/KacDeterminant/LinearLimit.lean#L53)). In the
literature this linear case is the vertex algebra of the central extension of
the differential operators on the circle, and these facts are known. For
positive integral charge the null vector is in Kac and Radul,
[arXiv:hep-th/9308153](https://arxiv.org/abs/hep-th/9308153), §5.2. Awata,
Fukuma, Matsuo and Odake found both weights,
[arXiv:hep-th/9402001](https://arxiv.org/abs/hep-th/9402001), and they follow
from the determinant and the characters in
[arXiv:hep-th/9405093](https://arxiv.org/abs/hep-th/9405093). See also
Frenkel, Kac, Radul and Wang,
[arXiv:hep-th/9405121](https://arxiv.org/abs/hep-th/9405121), for the charge $N$,
and, for the charge $-N$, Kac and Radul,
[arXiv:hep-th/9512150](https://arxiv.org/abs/hep-th/9512150), and Linshaw,
[arXiv:0811.4067](https://arxiv.org/abs/0811.4067).

At the origin in the two parameters and $\psi\ne0$ the first null has weight
six ([`W1Inf.rad_inf_wt_eq_bot_iff_of_eps_eq_zero`](W1Infinity/KacDeterminant/LinearLimit.lean#L144)). Specialize the factors
**after** removing their content.

## Corner modules and asymptotic diagrams

Return to rationally independent parameters. For $b=(N_1,N_2,N_3)$
consider the rational functions

$$
F(u)=\prod_{i=1}^3\prod_{r=1}^{N_i}
\frac{u-x_{ir}-\varepsilon_i}{u-x_{ir}},\qquad x_{ir}\in K.
$$

The coefficient of $u^{-1}$ is $-h_b=\sigma_3\psi$, as required. Procházka and
Rapčák, [arXiv:1808.08837](https://arxiv.org/html/1808.08837v1#S4.SS4), §4.4,
conjectured that these functions parametrize the highest weights of the corner
modules. Every such function occurs in an irreducible highest weight corner
module ([`W1Inf.exists_corner_module_of_bosons`](W1Infinity/Boxes/CornerWeights.lean#L336)). Over an **algebraically
closed** field the converse holds ([`W1Inf.exists_bosons_of_corner_module`](W1Infinity/Boxes/CornerWeights.lean#L359)).
The invariant is the function. For instance, three consecutive shifts by the
three roots telescope to $1$ because their sum is zero. Cancelling factors can
change how many bosons are needed. Over an algebraically closed field the least
triple determines the annihilator
([`W1Inf.annihilator_eq_boxIdeal_iff`](W1Infinity/Boxes/CornerWeights.lean#L281)).

A triple of Young diagrams fixes three infinite legs. For the associated
highest weight, a corner module exists exactly when $b$ is outside the legs
([`exists_corner_module_iff`](W1Infinity/Boxes/CornerModules.lean#L184)). Count only boxes added to the legs. For the
irreducible module exclude the **first** nonnegative box on the diagonal of
$b$ outside the legs ([`exists_basis_corner_module`](W1Infinity/Boxes/CornerModules.lean#L128)). When a coordinate of
$b$ is zero this is $b$ itself. This qualification is essential already for
three empty diagrams at $b=(1,1,1)$. For the quantum toroidal algebra these
bases are due to Feigin, Jimbo, Miwa and Mukhin,
[Theorem 3.1 and Proposition 3.2](https://arxiv.org/abs/1110.5310). For generic
parameters, where no box is forbidden, Procházka,
[arXiv:1512.07178](https://arxiv.org/abs/1512.07178), §5.1, conjectured that
$W_{1+\infty}$ has such modules for all triples of diagrams. Bershtein,
Feigin and Merzon, [arXiv:1512.08779](https://arxiv.org/abs/1512.08779),
computed the characters for a forbidden box with a zero coordinate.

## Zero modes and polynomial equations

There is also a test in the original generator eigenvalues $\omega_s$. For a
state $x$ of weight $d$, the eigenvalue of $x_{(d-1)}$ on the highest vector
is the value of a polynomial $P_x$ of weighted degree at most $d$
([`W1Inf.zeroModePoly`](W1Infinity/Yangian/ZeroModes.lean#L186)). For example, inserting a current by normal ordering
multiplies the value by $\omega_0$ ([`W1Inf.zeroMode_modeJ`](W1Infinity/Yangian/ZeroModes.lean#L240)). Compare the
zero modes of null states in Procházka and Rapčák,
[arXiv:1808.08837](https://arxiv.org/html/1808.08837v1#S4.SS3), §4.3.

Over the original field $K$, with the independence and level conditions
above, an irreducible highest weight module
descends precisely when all $P_x$ for $x\in I_b$ vanish at its weights
([`W1Inf.boxIdeal_le_annihilator_iff_zeroMode`](W1Infinity/Boxes/ZeroModeIdeal.lean#L94)).
If a coordinate of $b$ vanishes, the polynomials obtained this way
give the full vanishing ideal of the weights from bosons over $K$
([`W1Inf.exists_zeroModePoly_eq_iff`](W1Infinity/Boxes/ZeroModeIdeal.lean#L140)).
See [zero modes](Guides/ZeroModes.md) for the proof and a calculation.

## BRST cohomology and triality

A coset can be written as a BRST cohomology relative to the zero modes of the
ghosts. For Lie algebras this goes back to Karabali and Schnitzer,
Nucl. Phys. B 329 (1990) 649, and to Hwang and Rhedin,
[arXiv:hep-th/9305174](https://arxiv.org/abs/hep-th/9305174). It is the relative
semi-infinite cohomology of Feigin and of I. Frenkel, Garland and Zuckerman,
Proc. Natl. Acad. Sci. USA 83 (1986) 8442.

For $\mathfrak{gl}(M|L)$ let $d=M-L$. At parameter $k$ the invariant form is

$$
(k-d)\thinspace\mathrm{str}(xy)+\mathrm{str}(x)\thinspace\mathrm{str}(y).
$$

Take $k\notin\mathbb Q$, a vertex superalgebra $A$ with these currents, and a
nonzero auxiliary algebra generated from its vacuum by negative current modes
at parameter $-k$. Assume the
[grading](W1Infinity/BRST/Cohomology/Graded.lean) on $A$ by nonnegative
half-integers with finite-dimensional pieces, weight-one currents and integral
diagonal zero-mode weights.

In [`BRST.Cohomology.GlSuper.brst_main`](W1Infinity/BRST/Cohomology/Main.lean#L67) the map
$v\mapsto[v\otimes\mathbf1\otimes\mathbf1]$ identifies the commutant in $A$
with ghost-number-zero cohomology for every choice of relative matrix units.
The comparison uses local finiteness and a spectral bound for the Sugawara
operator. Negative ghost numbers vanish for every choice. Vanishing in **all**
nonzero degrees is asserted for the fully relative complex.

Now let $L,M,N$ be nonnegative integers. Gaiotto and Rapčák,
[§5](https://arxiv.org/html/1703.00982v2#S5), define $Y_{L,M,N}[\Psi]$ by such
a reduction with $k=\Psi-1$. The auxiliary algebra is the affine algebra of
$\mathfrak{gl}(M|L)$ at parameter $1-\Psi$, and $A$ depends on the labels.

* For $N=M+n$ with $n>0$ take the affine algebra of $\mathfrak{gl}(N|L)$ at
  parameter $\Psi$. Then $A$ is its Drinfeld–Sokolov reduction for one Jordan
  block of size $n$. For $n=1$ nothing is reduced.
* For $N=M$ tensor the affine algebra of $\mathfrak{gl}(N|L)$ at parameter
  $\Psi$ with $N$ pairs of symplectic bosons and $L$ complex fermions.
* For $N<M$ exchange $M$ and $N$ everywhere and replace $\Psi$ by $1-\Psi$.

The Drinfeld–Sokolov reduction is due to Feigin and Frenkel, Phys. Lett. B 246
(1990) 75, for the principal nilpotent. For every nilpotent element of
$\mathfrak{sl}_n$ see de Boer and Tjin,
[arXiv:hep-th/9302006](https://arxiv.org/abs/hep-th/9302006). For Lie
superalgebras see Sevrin and Troost,
[arXiv:hep-th/9306033](https://arxiv.org/abs/hep-th/9306033), and Kac, Roan and
Wakimoto, [arXiv:math-ph/0302015](https://arxiv.org/abs/math-ph/0302015). Kac and
Wakimoto, [arXiv:math-ph/0304011](https://arxiv.org/abs/math-ph/0304011),
Theorem 4.1(c), proved that the cohomology vanishes outside degree zero, for
simple Lie superalgebras and good gradings.

The Lean definition [`BRST.brstCorner`](W1Infinity/BRST/Hook/BRSTCorner.lean#L124) is the ghost-number-zero cohomology
of the fully relative complex. For three positive labels Gaiotto and Rapčák
leave the zero modes of the ghosts open
([§9.2](https://arxiv.org/html/1703.00982v2#S9.SS2)). For irrational $\Psi$ the
theorem above shows that every choice gives the same algebra. The
[BRST guide](Guides/BRST.md) has more on the construction.

For every nonnegative triple and irrational
$\Psi=-\varepsilon_2/\varepsilon_1$ there is an isomorphism with the
free-field corner that preserves the conformal vector
([`BRST.exists_YAlgebra_equiv_brstCorner`](W1Infinity/BRST/Hook/Triality.lean#L106)). So the algebra defined by
reduction is a truncation of $W_{1+\infty}$, and the plane partitions that
avoid $(L,M,N)$ count its states. Up to isomorphism the free-field side does
not change when the pairs $(L,\varepsilon_1)$, $(M,\varepsilon_2)$,
$(N,\varepsilon_3)$ are permuted. The exchanges of two neighbours give
isomorphisms from $Y_{L,M,N}[\Psi]$ to the following algebras, again with the
conformal vectors.

| Labels | Parameter | Statement |
| --- | --- | --- |
| $(M,L,N)$ | $1/\Psi$ | [`BRST.exists_brstCorner_equiv_inv`](W1Infinity/BRST/Hook/Triality.lean#L167) |
| $(L,N,M)$ | $1-\Psi$ | [`BRST.exists_brstCorner_equiv_one_sub`](W1Infinity/BRST/Hook/Triality.lean#L182) |

These two exchanges generate all permutations. The first one is the main
conjecture of Gaiotto and Rapčák
([§1.1](https://arxiv.org/html/1703.00982v2#S1.SS1)). The second one can be
read off from their definition. For a zero label and generic $\Psi$ triality
is a theorem of Creutzig and Linshaw
([Theorem 1.1](https://arxiv.org/html/2005.10234v4#S1.Thmthm1)). For $L=M=0$
it contains Feigin–Frenkel duality. It also contains the coset realization of
$W_N$, a theorem of Arakawa, Creutzig and Linshaw,
[arXiv:1801.03822](https://arxiv.org/abs/1801.03822), and for the labels $0,1,N$
the duality that Feigin and Semikhatov conjectured and Creutzig, Genra and
Nakatsuka, [arXiv:2005.10713](https://arxiv.org/abs/2005.10713), proved.

The charge formula ([`BRST.brstVirasoro_centralCharge`](W1Infinity/BRST/Hook/BRSTCorner.lean#L167)) is that of Gaiotto
and Rapčák, [§9.1](https://arxiv.org/html/1703.00982v2#S9.SS1) and
Appendix B.1. It needs only $\Psi\ne0,1$. Equality of charges would be
insufficient for the isomorphisms.

Line operators give modules of the corner algebras
([§6.1](https://arxiv.org/html/1703.00982v2#S6.SS1)). Gaiotto and Rapčák label
them by three diagrams and conjecture that the plane partitions with these legs
that avoid $(L,M,N)$ count the states
([§9.4](https://arxiv.org/html/1703.00982v2#S9.SS4)). For irrational $\Psi$ the
library obtains modules with such bases by reduction.

* If one of the diagrams is empty, take coefficients in Weyl modules, as
  suggested in §6.1, and permute the labels if necessary
  ([`BRST.exists_brstLine_of_legs`](W1Infinity/BRST/LineOperators/LineTriality.lean#L196)).
* For three diagrams add a spectral flow to the Drinfeld–Sokolov reduction.
  For $L=M=0$ this construction and its duality are in Arakawa and Frenkel,
  [arXiv:1807.01536](https://arxiv.org/abs/1807.01536), §2.1 and Theorem 2.2.
  The diagram of the first leg has to be
  [narrow](Guides/BRST.md#modules-from-line-operators). Triality permutes the
  labels if this holds before and after
  ([`BRST.exists_brstFlowLine_equiv_permute`](W1Infinity/BRST/SpectralFlow/FlowLineTriality.lean#L173)). When $LMN=0$ one obtains
  every module of plane partitions, up to triality
  ([`BRST.exists_brstFlowLine_of_mul_eq_zero`](W1Infinity/BRST/SpectralFlow/FlowLineTriality.lean#L384)).
* If $M<N$ and the diagram of the first leg has at most $N-M$ columns, one can
  also apply a twisting functor to this reduction, as Futorny and Křižka,
  [arXiv:2002.05586](https://arxiv.org/abs/2002.05586), §4.3, do for affine
  Lie algebras. It gives the expected module if $(L,M,N)$ is the first box on
  its diagonal outside the legs
  ([`BRST.isCornerPlanePartitionModule_twistFlowLine_of_tight`](W1Infinity/BRST/SpectralFlow/Twist/TwistHypotheses.lean#L195)), or under one
  inequality between the other two diagrams
  ([`BRST.isCornerPlanePartitionModule_twistFlowLine_of_rowLen`](W1Infinity/BRST/SpectralFlow/Twist/TwistHypotheses.lean#L205)). Otherwise
  the theorem assumes a condition at every step of an induction on the columns
  ([`BRST.isCornerPlanePartitionModule_twistFlowLine_of_cuts`](W1Infinity/BRST/SpectralFlow/Twist/TwistMissing.lean#L424)). The library
  checks this condition for twenty labels.

For three positive labels this does not realize all triples of diagrams.
Gaiotto and Rapčák describe a module with three labels as a fusion product. The
library does not construct fusion products.
