[WInfinity](../README.md) / 8 of 9

# From one field to a matrix

The coefficients of a product of $L$ operators $\alpha\partial-j$ generate a quotient
of $W_{1+\infty}$, and $W_{1+\infty}$ itself appears when the number $L$ is replaced by a
parameter. What changes if $j$ becomes a matrix of currents?
Two things are different. The algebra becomes *easier* to construct, because
matrix indices do part of the work. And of the six permutations of the
parameters $\varepsilon_1,\varepsilon_2,\varepsilon_3$ only one exchange survives.

Let $I$ be a finite set of $K\ge2$ matrix indices and $R$ a commutative
$\mathbb Q$-algebra. The library `RectangularW` constructs a vertex algebra over
$R$ for every choice of three elements $\varepsilon_1,\varepsilon_3,\mathsf c$ of
$R$. Its generators are $K\times K$ matrices $u_0,u_1,u_2,\dots$, and the entries
$u_s^{ab}$ have weight $s+1$. The library `W1Infinity` treats one generator in every
weight. Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929),
constructed the algebra with matrices, which Creutzig and Hikida, [arXiv:1812.07149](https://arxiv.org/abs/1812.07149),
had expected. Eberhardt and Procházka, [arXiv:1910.00041](https://arxiv.org/abs/1910.00041),
studied its operator products and symmetries.

## The matrix Miura operator

The currents $J^{ab}$ of $\mathfrak{gl}_K$ have the operator products

$$
J^{ab}(z)J^{cd}(w)\sim\frac{\alpha\thinspace\delta_{ad}\delta_{cb}+\delta_{ab}\delta_{cd}}{(z-w)^2}
+\frac{\delta_{cb}J^{ad}(w)-\delta_{ad}J^{cb}(w)}{z-w}.
$$

The second term of the double pole ties the level of the current $\mathrm{tr}\thinspace J$ to the level $\alpha$ of
$\mathfrak{sl}_K$: it is $K(\alpha+K)$. With this choice the coefficients of

$$
(\alpha\partial-J_{L-1})\cdots(\alpha\partial-J_0)=\sum_{s=0}^{L}(-1)^sU_s(\alpha\partial)^{L-s}
$$

close under operator products. Here $J_0,\dots,J_{L-1}$ are commuting copies, a product of matrices
is understood, and the coefficients stand to the left of the derivatives. Arakawa and Molev,
[arXiv:1403.1017](https://arxiv.org/abs/1403.1017), showed, for another form on the centre of $`\mathfrak{gl}_{KL}`$, that they are the images of
generators of a W-algebra under the Miura map (Corollary 3.2). The classical version of this product is in Bilal,
[arXiv:hep-th/9403197](https://arxiv.org/abs/hep-th/9403197). The form used here is that of Gaiotto, Rapčák and Zhou, §3. With

$$
u_s=\varepsilon_1^s\thinspace U_{s+1},\qquad \varepsilon_3=\varepsilon_1\alpha,\qquad \varepsilon_1\mathsf c=L
$$

the products are polynomial in $\varepsilon_1,\varepsilon_3,\mathsf c$. The third parameter is
$\varepsilon_2=-K\varepsilon_1-\varepsilon_3$. The size $K$ enters only here.

## Two operator products are enough

The products of the currents $u_0$ with all fields are

$$
u_0^{ab}(z)u_s^{cd}(w)\sim\sum_{r<s}\frac{(-\varepsilon_3)^{s-r-1}(\varepsilon_1\mathsf c-r-1)\cdots(\varepsilon_1\mathsf c-s)
\big(\varepsilon_3\delta_{ad}u_r^{cb}+\varepsilon_1\delta_{ab}u_r^{cd}\big)}{(z-w)^{s-r+1}}
+\frac{\delta_{cb}u_s^{ad}-\delta_{ad}u_s^{cb}}{z-w}+\text{(central term)}.
$$

The second one is the simple pole of $u_1^{ab}$ for $a\ne b$ with all fields. It raises the weight:

$$
u_1^{ab}(z)u_s^{cd}(w)\sim\cdots+\frac{\delta_{cb}u_{s+1}^{ad}-\delta_{ad}u_{s+1}^{cb}+\cdots}{z-w}.
$$

So for $a\ne b$ the operator $`(u_1^{ab})_{(0)}`$ is a raising operator, and a derivation of all
products. If $\varepsilon_3$ is invertible, an induction on the weight shows that *all* operator products of the $u_s$ are determined
by these two and close on normally ordered words. For $K=1$ there is no such entry, and one needs the field
of weight three. The list of the two products is
`MatrixOPE`, and the theorem is the universal property: for invertible $\varepsilon_3$ such a family in any vertex algebra is the same as a
homomorphism. (It is enough that multiplication by $\varepsilon_3$ is injective on $R$ and on the target.)

```lean
import RectangularW.Presentation

open VertexAlgebraTools RectangularW

/-- Matrices of vectors with the two operator products define a homomorphism. -/
noncomputable example {R W I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup W] [Module R W]
    [VertexAlgebra R W] [DecidableEq I] [Fintype I] [Nontrivial I] {ε₁ ε₃ c : R} (h : IsUnit ε₃)
    (u : ℕ → I → I → W) (H : MatrixOPE ε₁ ε₃ c u) :
    VertexAlgHom R (MatW1Inf I R ε₁ ε₃ c) W :=
  (MatW1Inf.eval_isVertexHom_of_isUnit h H).toHom
```

The ordered words in the derivatives of the $u_s^{ab}$ are a basis for all parameters. So the numbers of
basis vectors of weight $d$ are the coefficients of $\prod_{n\ge1}(1-q^n)^{-K^2n}$. At $\varepsilon_1\mathsf c=L$ the words that contain a field of
weight greater than $L$ span an ideal. The quotient is the *rectangular W-algebra* of length $L$, with the
character $\prod_{n\ge1}(1-q^n)^{-K^2\min(n,L)}$. Over a field it is the quantum Drinfeld–Sokolov reduction of $`\mathfrak{gl}_{KL}`$ with the form
$k\thinspace\mathrm{tr}(xy)+\mathrm{tr}(x)\thinspace\mathrm{tr}(y)$, $k=\alpha+K-KL$, for a nilpotent matrix with $K$ Jordan blocks of size $L$, at every level $k$ of $`\mathfrak{sl}_{KL}`$, the critical one included
(`Reduction.rectReduction_main`). Over $\mathbb C$ this goes back to Arakawa and Molev, and for the vanishing of the other
cohomology to de Boer and Tjin, [arXiv:hep-th/9302006](https://arxiv.org/abs/hep-th/9302006), (2.14), and to Kac and Wakimoto,
[arXiv:math-ph/0304011](https://arxiv.org/abs/math-ph/0304011).

## What the matrix indices do

The formulas of the last section contain neither $K$ nor a sum over indices. So the entries with indices in a subset of $I$ with at
least two elements form the algebra for this subset, with the same $\varepsilon_1,\varepsilon_3,\mathsf c$ and another $\varepsilon_2$.

A product of two generators can only contract indices: $u_s^{ab}(z)u_r^{cd}(w)$ contains normally ordered products of the
entries $(a,b),(c,d)$ or $(a,d),(c,b)$, single fields with one Kronecker symbol, and the vacuum. *Proof:* add one more index $e$ to $I$.
The zero mode $D$ of $u_0^{ea}$ is a derivation that replaces a row index $a$ by $e$. Let $N$ be the largest number of letters with
the row $a$ in a word of the product. Then $D^N$ maps the words with $N$ such letters to $N!$ times different words and kills the
others. By the Leibniz rule $D^N$ kills the product if the two factors together have fewer than $N$ letters with the row $a$. The
columns are treated in the same way with $u_0^{ae}$, and the zero mode of $u_0^{aa}$ counts the rows $a$ minus the columns $a$, so the same
indices are removed from rows and columns. In particular the operator products contain no word of three fields. Eberhardt and Procházka, §3.1, observed for low weights
that $K$ does not occur in the operator products and that these are at most quadratic.

The subset may even have one element. If $\varepsilon_2'=-\varepsilon_1-\varepsilon_3$ is invertible, the entries $u_s^{aa}$ with a fixed $a$ generate the algebra
$W_{1+\infty}$ of the library `W1Infinity`. Its parameters are $\varepsilon_1$, $\varepsilon_2'$ and
$\psi=-\mathsf c/\varepsilon_2'$, and $u_s^{aa}/\varepsilon_2'$ is its generator of weight $s+1$. This is
less obvious than it sounds, since the products $J^{ae}J^{ea}$ with $e\ne a$ in the Miura fields leave the diagonal entry and return to it. *Proof:* let the
current $J_i^{ae}$ of the copy $i$ have the charge $i$, and $J_i^{ea}$ the charge $-i$. In a product of
Miura factors the index leaves at a later copy than the one where it returns, so all charges are
nonnegative. Operator products preserve charge, and the part of charge zero is the Miura operator of one free boson in every factor. This
compares the two algebras at $\varepsilon_1\mathsf c=L$. The coefficients of the operator products are polynomials in the parameters, so the statement holds for all of them.
Eberhardt and Procházka, §3.8, have these embeddings, as the first factor of a block decomposition.

```lean
import RectangularW.RankOne

open VertexAlgebraTools RectangularW W1Infinity

/-- The algebra with one generator in every weight, inside two by two matrices. -/
noncomputable example {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ ψ : R} (ε₂ : Rˣ)
    (h : ε₁ + ε₂ + ε₃ = 0) :
    VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (MatW1Inf (Fin 2) R ε₁ ε₃ (-(ε₂ * ψ))) :=
  MatW1Inf.ofRankOne 0 ε₂ h rfl
```

## Correlators as a sum over permutations

Put $t_0=1$, $t_{s+1}=\varepsilon_1u_s$ and $\lambda=\varepsilon_1\mathsf c$. All vacuum correlators of these fields at $n$ points come from one matrix of
differential operators,

$$
\mathcal D_n=\sum_{\sigma\in S_n}\ \prod_{\text{cycles }z\text{ of }\sigma}w(z),
$$

with the weights $w(i)=-\varepsilon_3\partial_i$ for a fixed point,

$$
w(i\thinspace j)=\frac{\varepsilon_1\varepsilon_3P_{ij}+\varepsilon_1^2}{(x_i-x_j)^2},\qquad
w(z)=-\varepsilon_1^{\ell-1}\varepsilon_3\thinspace P_z\prod_{i\in z}\frac1{x_{z(i)}-x_i}\quad\text{for length }\ell\ge3.
$$

Here $P_z$ permutes the matrix indices of the points of the cycle: its matrix elements are $\prod_{i\in z}\delta(a_i,b_{z(i)})$, where $a_i$ is the row index and
$b_i$ the column index of the field at $x_i$. The correlator
$\langle t_{s_{n-1}}^{a_{n-1}b_{n-1}}(x_{n-1})\cdots t_{s_0}^{a_0b_0}(x_0)\rangle$ is the coefficient, to the left of the derivatives, of
$\prod_i(-\varepsilon_3\partial_i)^{\lambda-s_i}$ in the matrix element $(a,b)$ of $\mathcal D_n^\lambda$ (`MatW1Inf.cor_tgen`). For a natural number $\lambda$ this is the usual
power. Its coefficients are polynomials in $\lambda$, and this defines them for every $\lambda$.

The reason is short. For one factor $\varepsilon_1J-\varepsilon_3\partial$ at every point, choose the current or the derivative; the points with a
derivative are the fixed points of $\sigma$, and the formula of Frenkel and Zhu for the correlators of currents (Duke Math. J. 66 (1992), 123) gives the other cycles. Different factors contain commuting copies, so $L$ factors
give $\mathcal D_n^L$. Finally both sides are polynomials in the parameters. The last two steps are those of Gaiotto, Rapčák and Zhou, §4.1 (Propositions 4.1.2 and 4.1.3). For every $K$ they write
the correlators in Corollary 9 as a power of a product of Dunkl operators, for the algebra with $\varepsilon_2$ and $\varepsilon_3$ exchanged and with the derivatives to the left of the fields.
For $K=1$ the cycles of length three or more cancel in the sum. What remains is
the sum over sets of disjoint pairs of points, with a derivative at every point without a partner.

Another description of $\mathcal D_n^\lambda$ needs no sum. Let $\varepsilon_3$ be invertible, and let $P_{ij}$ exchange the matrix indices at $x_i$ and $x_j$. The operator
commutes with the rational spin Calogero Hamiltonian

$$
H=\varepsilon_3\sum_i\partial_i^2-\sum_{i\ne j}\frac{\varepsilon_1^2/\varepsilon_3+\varepsilon_1P_{ij}}{(x_i-x_j)^2},
$$

and, up to a constant factor, it is the only normalized operator with the exponents $\lambda$ that does (`eq_spherePow_iff`). The [next guide](MatrixSphere.md) explains this statement. It is about two kinds of Miura
operators, about degenerate fields with matrix indices, and about the modules that they generate.

## Exchanging two parameters

For $K=1$ the algebra is symmetric in $\varepsilon_1,\varepsilon_2,\varepsilon_3$. For $K\ge2$ the level of
$\mathfrak{sl}_K$ is $\varepsilon_3\mathsf c$, and an isomorphism that preserves the conformal weights has to preserve it. Put

$$
\lambda_1=\varepsilon_3\mathsf c,\qquad \lambda_2=\frac{\varepsilon_1\varepsilon_3\mathsf c}{\varepsilon_2},\qquad \lambda_3=\varepsilon_1\mathsf c,
\qquad\frac K{\lambda_1}+\frac1{\lambda_2}+\frac1{\lambda_3}=0 .
$$

The central charge is $K\lambda_1+\lambda_2+\lambda_3+K\lambda_1\lambda_2\lambda_3$. This suggests that $\lambda_2$ and
$\lambda_3$ can be exchanged; Creutzig and Hikida, §4.1, and Eberhardt and Procházka, §3, state the duality in this way. Gaiotto, Rapčák and Zhou proved the exchange of
$\varepsilon_2$ and $\varepsilon_3$ for the deformed double current algebra $\mathsf A^{(K)}$ of $`\mathfrak{gl}_K`$ (for $K=1$ the M2 algebra of [guide 5](Yangian.md)) and for a
larger algebra $\mathsf Y^{(K)}$, which is embedded into the modes of the vertex algebra (Proposition 2.4.1, §7).
Their Corollary 5, the duality isomorphism of $W_\infty$, is another statement: the second algebra there is the first one with $\varepsilon_2$ and
$\varepsilon_3$ renamed, at the same $\varepsilon_1\mathsf c$, and the isomorphism extends $J\mapsto-J^{\mathsf T}$. For the vertex algebra the exchange is `MatW1Inf.dualEquiv`, if $\varepsilon_2$ and $\varepsilon_3$ are invertible. The isomorphism is not obvious on the generators. In weight one it is

$$
u_0\longmapsto\tilde u_0+\frac{\varepsilon_1}{\varepsilon_3}\thinspace\mathrm{tr}\thinspace\tilde u_0\cdot 1,
$$

and in weight two it already contains the square of the matrix $\tilde u_0$. The proof uses a second kind of Miura factor. In
one copy of the currents with $\beta=-\alpha-K$ in place of $\alpha$, put $V_0=1$ and

$$
Y_{m+1}=JV_m+\alpha\partial V_m,\qquad V_{m+1}=Y_{m+1}+\frac{1}{\alpha(m+1)}\thinspace\mathrm{tr}\thinspace Y_{m+1}\cdot1 .
$$

These infinitely many fields have the operator products of a Miura operator of the order $\beta/\alpha$. The fields of weight one and two of this realization
are in Rapčák, [arXiv:1910.00031](https://arxiv.org/abs/1910.00031), §5.3, who conjectured that it continues to all weights (Conjecture 3, for the factor of type y). Multiplying $L$ such factors and
comparing with $L$ factors of the first kind at the level $\beta$ gives the isomorphism.

```lean
import RectangularW.Duality

open VertexAlgebraTools RectangularW

/-- Two by two matrices with `ε₁ = 1`, `ε₂ = -3`, `ε₃ = 1`. -/
noncomputable example (c : ℚ) :
    VertexAlgEquiv ℚ (MatW1Inf (Fin 2) ℚ 1 1 (-3 * c)) (MatW1Inf (Fin 2) ℚ 1 (-3) c) :=
  MatW1Inf.dualEquiv (Fin 2) (ε₂ := -3) (ε₃ := 1) (κ := 1) (κ' := -1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by ring)
```

## An application: two lengths at one point

At $\lambda_3=L$ the algebra has a quotient of length $L$. After the exchange of $\lambda_2$ and $\lambda_3$ it has a second one, of length $M$,
if also $\lambda_2=M$. With $\varepsilon_1=1$ this means $\alpha+\beta+K=0$ and $\alpha L=\beta M$, so

$$
\alpha=-\frac{KM}{L+M},\qquad \beta=-\frac{KL}{L+M}.
$$

The algebra of $L$ factors $\alpha\partial-J$ and the algebra of $M$ factors $\beta\partial-J$ are quotients of the same algebra. So they become isomorphic after one
divides by the null vectors. The library proves this for all $L,M\ge1$ and all $K\ge2$
(`miuraW.nonempty_simpleQuotient_equiv_of_lengths`), and also that these quotients are the only simple quotients of the two algebras
(`miuraW.simpleQuotient_simple`, `miuraW.le_rad`). For $K=1$ the corresponding statement is the level-rank duality of minimal models, Altschuler, Bauer and
Saleur, J. Phys. A 23 (1990), L789. Xie and Yan, [arXiv:1902.02838](https://arxiv.org/abs/1902.02838), (3.15) and (3.19), conjecture such equivalences also for other nilpotent matrices.
For $n_1=k-1$ their (3.15) is the case $M=1$ here, for $L\ge K$, with $K$ and $L+1$ coprime.

Take $K=2$, $L=2$, $M=1$. The W-algebra of $\mathfrak{gl}_4$ for two Jordan blocks of size two has four fields of weight one and four of weight two. At
$\alpha=-\frac23$ its central charge is

$$
KL\thinspace\frac{1+\alpha K-(L^2-1)\alpha^2}{\alpha+K}=4\cdot\frac{1-\frac43-\frac43}{\frac43}=-5 .
$$

The second algebra is the affine vertex algebra of $\mathfrak{gl}_2$ at the level $\beta=-\frac43$ of $`\mathfrak{sl}_2`$, with the central charge
$\frac{3\beta}{\beta+2}+1=-6+1=-5$. So up to null vectors the four fields of weight two are bilinears and derivatives of the currents. In the literature such a level is called
collapsing. For $M=1$ and all $K,L\ge2$ this is, up to the trace current, the first of three families in a theorem of Adamović, Möseneder Frajria and Papi,
[arXiv:2203.08497](https://arxiv.org/abs/2203.08497), Theorem 10.2; the level of $`\mathfrak{sl}_{KL}`$ is
$\alpha+K-KL=-\frac{KL^2}{L+1}$. For $K=2$ and even $L$ see also Arakawa, van Ekeren and Moreau,
[arXiv:2102.13462](https://arxiv.org/abs/2102.13462), Theorem 8.8 (2).

```lean
import RectangularW.Coincidences

open VertexAlgebraTools RectangularW

/-- `K = 2`, `L = 2`, `α = -2/3`: two and one Miura factors. -/
example : Nonempty (VertexAlgEquiv ℚ (miuraW.SimpleQuotient (Fin 2) (-2 / 3 : ℚ) 2)
    (miuraW.SimpleQuotient (Fin 2) (-4 / 3 : ℚ) 1)) :=
  miuraW.nonempty_simpleQuotient_equiv (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Up to null vectors the algebra with two factors is generated by its currents. -/
example : vertexClosure ℚ (Set.range fun p : Fin 2 × Fin 2 =>
    miuraW.quotCurrent (Fin 2) (-2 / 3 : ℚ) 2 p.1 p.2) = ⊤ :=
  miuraW.vertexClosure_currents (by norm_num) (by norm_num)
```

## Dictionary

| Here | $K=1$ in this package | arXiv:2309.16929 | arXiv:1910.00041 |
|---|---|---|---|
| $\varepsilon_1,\varepsilon_3$, $\varepsilon_2=-K\varepsilon_1-\varepsilon_3$ | the same | the same | $\kappa=\varepsilon_3/\varepsilon_1$, $m=K$ |
| $\mathsf c$ | $-\varepsilon_2\psi$ | $\mathsf c$ | $n/\varepsilon_1$ |
| $u_s^{ab}$ | $\varepsilon_2u_{s+1}$, that is $\varepsilon_2$ `gen` $s$ | see below | $\varepsilon_1^{s}\thinspace U_{(s+1)}{}^a{}_b$ |
| `rightGen` $s\thinspace a\thinspace b=(-1)^{s+1}\mathrm{conj}(u_s^{ba})$, the coefficients to the right of the derivatives | | $\mathbb W^{a(s+1)}_b$ | |
| `ofRankOne`: $u_s^{aa}$ | $\varepsilon_2'u_{s+1}$, $\varepsilon_2'=-\varepsilon_1-\varepsilon_3$ | | §3.8 |
| `dualEquiv` ($K\ge2$), the exchange of $\varepsilon_2$ and $\varepsilon_3$ | for $K=1$ the formulas for the fields of weight one and two are those of a transposition in `triality`, composed with the involution `duality` (not a theorem of the library) | | §3, stated from the level and the central charge |
| `conj`, the involution that extends $J\mapsto-J^{\mathsf T}$ | `duality`, the involution that extends $J\mapsto-J$; it is not an exchange of parameters | | §3.7 |

## What else is proved

* *Coproduct.* The product of two Miura operators gives a homomorphism from the algebra with the parameter $\mathsf c_1+\mathsf c_2$ to the tensor product of those with
  $\mathsf c_1$ and $\mathsf c_2$, for all parameters. It is coassociative and injective (`MatW1Inf.coprod`, `MatW1Inf.coprod_coassoc`, `MatW1Inf.coprod_injective`). Eberhardt and Procházka, §3.1, and
  Rapčák, §5.1, described the coproduct, and Gaiotto, Rapčák and Zhou constructed it (Theorem 6). For integral lengths it is the parabolic induction of Genra,
  [arXiv:1806.04417](https://arxiv.org/abs/1806.04417), Theorem 6.1; see also Kodera and Ueda, [arXiv:2107.00780](https://arxiv.org/abs/2107.00780), §5.
* *Conjugation.* For all parameters $J\mapsto-J^{\mathsf T}$ extends to an involution (`MatW1Inf.conj`).
* *Conformal vector.* If $\varepsilon_2$ is invertible, there is a conformal vector with the central charge above, and $u_s$ has the weight $s+1$ (`MatW1Inf.virasoro`).
* *Generation.* If $\varepsilon_3$ is invertible, $u_0$ and $u_1$ generate the algebra (`MatW1Inf.vertexClosure_lowGen`). For length $L$ this is a theorem of Ueda,
  [arXiv:2002.03479](https://arxiv.org/abs/2002.03479), Theorem 3.17.
* *Free fields.* At $\varepsilon_1=0$ the operator products are linear in the fields. For $\varepsilon_3\mathsf c=N$ the algebra has a realization in $N$ copies of $K$ pairs of free fermions, for
  $\varepsilon_3\mathsf c=-N$ in symplectic bosons (`fermionHom`, `symplecticBosonHom`). Linear algebras with matrices and their realizations in free fields go back to
  Bakas and Kiritsis, Mod. Phys. Lett. A 5 (1990) 2039, for the weights from two on, and to Odake and Sano, Phys. Lett. B 258 (1991) 369, with the currents; in the form used
  here see Gaiotto, Rapčák and Zhou, Theorem 8.
* *Null vectors.* Over a field the algebra is simple, if $\varepsilon_3/\varepsilon_1$ and $\varepsilon_1\mathsf c$ are algebraically independent over $\mathbb Q$ (`MatW1Inf.isSimple_of_algebraicIndependent`).

## Even and odd indices

Let the matrix indices have parities, $K_1$ even and $K_2$ odd ones, with $\mathfrak{gl}(K_1|K_2)$ in the place of $`\mathfrak{gl}_K`$. Then the algebra is
a vertex superalgebra, and $u_s^{ab}$ has the parity $|a|+|b|$, where $|a|$ is $0$ for an even and $1$ for an odd index $a$. Rapčák, [arXiv:1910.00031](https://arxiv.org/abs/1910.00031), §4, who calls it $`\mathcal W_{K_1|K_2\times\infty}`$, wrote down its first operator
products and conjectured that it exists for all parameters (Conjecture 1). Gaiotto, Rapčák and Zhou expect in their introduction that their construction extends
to this case. Procházka and Rapčák, [arXiv:1711.06888](https://arxiv.org/abs/1711.06888), §§1.2 and 5.3, had proposed such algebras with two parameters before. The algebra is `Super.MatW1Inf p R ε₁ ε₃ c` for the parities `p`, and it exists for all $K_1+K_2\ge2$, so also for $\mathfrak{gl}(1|1)$. For the corresponding W-superalgebras of $`\mathfrak{gl}(K_1L|K_2L)`$ with $K_1\ne K_2$ see Ueda,
[arXiv:2002.03479](https://arxiv.org/abs/2002.03479): Theorem 3.11 gives free generators, and by Theorem 3.17 those of the weights one and two generate the algebra, if $\alpha\ne0$.

The formulas hardly change. Let $E_{ab}$ be the currents of $\mathfrak{gl}(K_1|K_2)$ with the form $\alpha\thinspace\mathrm{str}(xy)+\mathrm{str}(x)\thinspace\mathrm{str}(y)$, and take the currents
$`J^{ab}=(-1)^{|b|}E_{ab}`$. Then products of matrices have no signs, and the $U_s$ are the coefficients of the same product of operators $\alpha\partial-J$. In the operator products only one
sign of three indices occurs,

$$
\sigma(a,b,c)=(-1)^{|a||b|+|b||c|+|c||a|},
$$

for example in $`(u_0^{ab})_{(0)}u_s^{cd}=\sigma(a,b,c)\big(\delta_{cb}u_s^{ad}-\delta_{ad}u_s^{cb}\big)`$. The coefficients are the same polynomials in
$\varepsilon_1,\varepsilon_3,\mathsf c$, and the sizes $K_1$, $K_2$ do not occur in them. (Rapčák states after Conjecture 1 that the structure constants are those for even indices up to signs; see also the end of §3.1 of Eberhardt and Procházka,
[arXiv:1910.00041](https://arxiv.org/abs/1910.00041).) The sizes enter in $\varepsilon_2=-(K_1-K_2)\varepsilon_1-\varepsilon_3$.

One step of the proof fails. For ordinary matrices the operator $`(u_1^{ab})_{(0)}`$, $a\ne b$, maps $u_s^{bb}-u_s^{aa}$ to $2u_{s+1}^{ab}$ and known terms, and this is how one gets from $u_s$ to
$u_{s+1}$. In general the factor is $(-1)^{|a|}+(-1)^{|b|}$ and not $2$. For one even and one odd index it is zero, and in $\mathfrak{gl}(1|1)$ there are no other indices. The proof
in the library is a different induction, which does not look at the parities ([Closure](../RectangularW/Super/Closure.lean)). So for invertible $\varepsilon_3$ the two operator products of the list
`Super.MatrixOPE` still determine all others.

```lean
import RectangularW.Super.Presentation

open VertexAlgebraTools RectangularW

/-- One even and one odd index: vectors with the two operator products define a homomorphism. -/
noncomputable example {W : Type*} [AddCommGroup W] [Module ℚ W] [VertexSuperAlgebra ℚ W] {ε₁ ε₃ c : ℚ} (h : ε₃ ≠ 0)
    (u : ℕ → Fin 2 → Fin 2 → W) (H : Super.MatrixOPE ![.even, .odd] ε₁ ε₃ c u) :
    VertexAlgHom ℚ (Super.MatW1Inf ![.even, .odd] ℚ ε₁ ε₃ c) W :=
  Super.MatW1Inf.evalHom (.of_ne_zero h) (.of_ne_zero h) H
```

The square of an odd creation operator is half of an anticommutator. So the basis consists of the ordered words in which no odd letter is repeated, and the character is (Procházka and Rapčák, (5.22) with $\rho_i=0$)

$$
\prod_{n\ge1}\frac{(1+q^n)^{2K_1K_2\thinspace n}}{(1-q^n)^{(K_1^2+K_2^2)\thinspace n}}.
$$

There is one more exchange, which ordinary matrices do not have. If all parities are changed, $\sigma$ changes its sign, and $u_s^{ab}\mapsto-u_s^{ab}$ is an isomorphism from the algebra at
$(\varepsilon_1,\varepsilon_3,\mathsf c)$ to the one with the opposite parities at $(-\varepsilon_1,\varepsilon_3,-\mathsf c)$ (`Super.MatW1Inf.parityShift`). For $K_1=K_2$ it
relates different members of the same family. If $\varepsilon_3$ is invertible, the duality below, followed by this exchange, leads from $(\varepsilon_1,\varepsilon_3,\mathsf c)$ to
$(-\varepsilon_1,-\varepsilon_3,\mathsf c)$ (`Super.MatW1Inf.dualEquiv`, `Super.MatW1Inf.exchangeEquiv`), and the map $u_s\mapsto(-1)^su_s$, which the library does not state, leads from there to
$(\varepsilon_1,\varepsilon_3,-\mathsf c)$. For one even and one odd index this is (5.17) of Procházka and Rapčák, for $\rho_i=0$. One more isomorphism is expected in this case, their (5.18), which replaces
$\varepsilon_3/\varepsilon_1$ by its inverse; see also Creutzig, Kovalchuk, Linshaw, Song and Suh, [arXiv:2612.08865](https://arxiv.org/abs/2612.08865), (2.27). It is not in the library.

The other constructions of this guide have the same formulas, if the matrices are read as supermatrices.

* The *coproduct* comes from the product of two Miura operators, so its formula contains no signs. The signs are in the
  tensor product of the two algebras (`Super.MatW1Inf.coprod`). For integral lengths, $K_1\ne K_2$ and $K_1,K_2\ge2$ it is the parabolic induction of Kodera and Ueda, [arXiv:2107.00780](https://arxiv.org/abs/2107.00780), §12.
* The *conjugation* extends $J\mapsto-J^{\mathsf T}$ with the transposed matrix $(J^{\mathsf T})^{ab}=(-1)^{|a|(1+|b|)}J^{ba}$. This transposition reverses products of matrices, and its
  square changes the sign of the odd entries. So the square of the conjugation is the parity automorphism (`Super.MatW1Inf.conj_conj`).
* In the *conformal vector* and in the *duality* the traces become supertraces, and $K$ becomes $K_1-K_2$ (`Super.MatW1Inf.virasoro`, `Super.MatW1Inf.dualEquiv`). The second Miura
  factor for even and odd indices is due to Rapčák, §5.3, who found its first two fields and conjectured that it exists (Conjecture 3).
  For $K_1=K_2$ one has $\varepsilon_2=-\varepsilon_3$, and the central charge is zero for all parameters. The
  current $\sum_a(-1)^{|a|}u_0^{aa}$ then has the level zero.

The correlators and the spin Calogero Hamiltonian for even and odd indices are in the [next guide](MatrixSphere.md#even-and-odd-indices).

The names are those of the table below with the prefix `Super`, and the files are in the directory `RectangularW/Super`. For the correlators see
`Super.MatW1Inf.famCor_miuraSeq` ([FirstKind](../RectangularW/Super/Sphere/FirstKind.lean)). If all indices are even, one gets the algebra of the sections above (`Super.MatW1Inf.evenEquiv`).
For even and odd indices the library does not have

* the theorem that the reduction is the algebra of the Miura operator. It has the vanishing of the cohomology, the generators, and a representative of the class of the conformal vector
  (`Reduction.rectCohomology_subsingleton`, `Reduction.rectClosed_eq_span`, `Reduction.rectClass_stressLift`);
* all products of the fields of weight two, and the theorem that the products are at most quadratic;
* the comparison of one diagonal entry with $W_{1+\infty}$, and the decoupling of the trace current;
* the counit, the injectivity of the coproduct, and the coefficients to the right of the derivatives;
* the simplicity for generic parameters, the theorem on the simple quotients of the algebras of length $L$ (`miuraW.le_rad`), and their coincidences for two lengths;
* the theorem on the submatrices of the Miura operator with $L$ factors (`miuraW.blockEquiv`), and the case $\varepsilon_1=0$.

## Where the theorems are

The names are in the namespace `RectangularW`. Every file begins with a summary of its results, and [RectangularW](../RectangularW.lean) imports all files.

| Statement | Lean | Conditions |
|---|---|---|
| The algebra with its basis of ordered words; change of the parameters and of the base ring | `MatW1Inf.basis` ([Definition](../RectangularW/Definition.lean)), `MatW1Inf.map` ([ParameterChange](../RectangularW/ParameterChange.lean)) | |
| The two operator products; the universal property | `MatrixOPE` ([MatrixOPE](../RectangularW/MatrixOPE.lean)), `MatW1Inf.homEquiv` ([Presentation](../RectangularW/Presentation.lean)) | $\varepsilon_3$ invertible for the second |
| The algebra of length $L$, its basis, and the map from the universal algebra; the characters | `miuraWBasis`, `MatW1Inf.truncation` ([Truncation](../RectangularW/Truncation.lean)), `matCharacter_mul_prod`, `miuraCharacter_mul_prod` ([Character](../RectangularW/Character.lean)) | $\varepsilon_1$ invertible for the map |
| The Drinfeld–Sokolov reduction, and its conformal vector | `Reduction.rectReduction_main` ([Main](../RectangularW/Reduction/Main.lean)), `Reduction.reductionVirasoro` ([StressRepresentative](../RectangularW/Reduction/StressRepresentative.lean)) | a field; $\alpha+K\ne0$ for the second |
| Smaller matrices; products are at most quadratic; one diagonal entry | `MatW1Inf.indexMap` ([IndexMap](../RectangularW/IndexMap.lean)), `MatW1Inf.exists_contraction` ([Quadratic](../RectangularW/Quadratic.lean)), `MatW1Inf.rankOneEquiv` ([RankOne](../RectangularW/RankOne.lean)) | $\varepsilon_1+\varepsilon_3$ invertible for the last |
| All products of the fields of weight two | `MatW1Inf.gen_one_prod` ([SecondRow](../RectangularW/SecondRow.lean)) | |
| Generation by the fields of weight one and two | `MatW1Inf.vertexClosure_lowGen` ([Generation](../RectangularW/Generation.lean)) | $\varepsilon_3$ invertible |
| Coproduct; counit; conjugation; the coefficients to the right of the derivatives | `MatW1Inf.coprod` ([Coproduct](../RectangularW/Coproduct.lean)), `MatW1Inf.counit` ([Counit](../RectangularW/Counit.lean)), `MatW1Inf.conj` ([Conjugation](../RectangularW/Conjugation.lean)), `MatW1Inf.rightGen` ([RightCoefficients](../RectangularW/RightCoefficients.lean)) | $\mathsf c=0$ for the counit |
| Conformal vector and central charge | `MatW1Inf.virasoro`, `MatW1Inf.virasoro_centralCharge` ([Stress](../RectangularW/Stress.lean)) | $\varepsilon_2$ invertible |
| Correlators; the spin Calogero Hamiltonian | `MatW1Inf.cor_tgen` ([Universal](../RectangularW/Correlators/Universal.lean)), `eq_spherePow_iff` ([FirstKind](../RectangularW/Sphere/FirstKind.lean)) | $\varepsilon_3$ invertible for the second |
| The second kind of Miura factor; the duality | `dualFactor_rows` ([DualFactor](../RectangularW/Miura/DualFactor.lean)), `MatW1Inf.dualEquiv` ([Duality](../RectangularW/Duality.lean)) | $\alpha$ invertible; $\varepsilon_2$ and $\varepsilon_3$ invertible for the second |
| The simple quotient; no null vectors for generic parameters | `MatW1Inf.simpleQuotient_simple`, `MatW1Inf.isSimple_of_algebraicIndependent` ([NullVectors](../RectangularW/NullVectors.lean)) | a field |
| Two lengths with the same simple quotient | `miuraW.exists_simpleQuotient_equiv` ([Coincidences](../RectangularW/Coincidences.lean)) | a field |
| The affine subalgebra; the trace current decouples | `MatW1Inf.glHom_injective` ([Currents](../RectangularW/Currents.lean)), `MatW1Inf.decoupleU1` ([Decoupling](../RectangularW/Decoupling.lean)) | $K\mathsf c\thinspace\varepsilon_2$ invertible for the second |
| The case $\varepsilon_1=0$: products linear in the fields; free fermions and symplectic bosons | `MatW1Inf.gen_hasLinearProducts` ([Linear](../RectangularW/Linear.lean)), `fermionHom`, `symplecticBosonHom` ([FreeFermions](../RectangularW/FreeFermions.lean)) | $\varepsilon_3\mathsf c=N$ or $-N$ for the free fields |

## What is not proved

There is no theorem here that the weights of the generators and associativity determine the algebra for $K\ge2$, and no comparison with the affine Yangian of $\mathfrak{sl}_K$.
The first statement is conjectured by Rapčák, Conjecture 1, and by Creutzig, Kovalchuk and Linshaw, [arXiv:2512.19508](https://arxiv.org/abs/2512.19508), Conjecture 3.1; Eberhardt and
Procházka, §3.2, found that some products from the Miura transformation, as initial data, and associativity determine the products of $U_j$ and $U_k$ with $j+k\le16$. For the affine Yangian and $K\ge3$ see
Kodera and Ueda, and Gaiotto, Rapčák and Zhou, §9. For even and odd indices, $K_1,K_2\ge2$, $K_1\ne K_2$ and $L\ge2$, Ueda, [arXiv:2002.03479](https://arxiv.org/abs/2002.03479), Theorem 1.1, constructs a homomorphism from the affine super Yangian to the modes of the W-superalgebra. For the operator products of two
fields of arbitrary weight there is a closed formula only at $\varepsilon_1=0$ (`MatW1Inf.gen_hasLinearProducts`). For arbitrary parameters there is one if one of the two fields has the weight one or two
(`MatW1Inf.gen_matrixOPE`, `MatW1Inf.gen_one_prod`). Eberhardt and Procházka, §3.3, conjecture a formula for all weights. That no other permutation of the parameters gives an isomorphism is an argument of this guide, not a theorem of the
library. Realizations as cosets, which Creutzig and Hikida, §1.1, conjecture, a list of all parameters with null vectors (the library has only cases: $\varepsilon_2=0$ in
`MatW1Inf.not_isSimple`, $\varepsilon_1=0$ with $\varepsilon_3\mathsf c=N$ in `fermionHom_eq_zero_iff`, $\varepsilon_1\mathsf c=L$, where the fields of weight greater than $L$ are null
because the projection to the algebra of length $L$ preserves the vacuum expectation value, `copiesVacExp_truncation`, and the pairs of lengths above),
and nilpotent matrices with blocks of different sizes are not treated either. What is missing for even and odd indices is listed at the end of the section on [these indices](#even-and-odd-indices).

[Previous · BRST and triality](BRST.md) · [Two Miura factors](WorkedMatrices.md) · [Next · Matrices on the sphere](MatrixSphere.md)
