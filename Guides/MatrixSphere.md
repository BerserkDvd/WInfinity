[WInfinity](../README.md) / 9 of 9

# Matrices on the sphere

Put a matrix Miura operator at each of $n$ points and take the vacuum expectation
value. The result acts on functions of $n$ variables with values in
$(\mathbb C^K)^{\otimes n}$: there is a particle with a spin at every point. The
operator commutes with the Hamiltonian of a Calogero model in which the interaction
exchanges the spins. For $K\ge2$ more is true. It commutes with operators of the *first*
order, and these alone determine it.

There are two kinds of matrix Miura operators, and for each kind two degenerate
fields. The spins of the second kind belong to the dual space. This guide goes through
the results of the guides on the [Calogero Hamiltonian](Calogero.md) and on
[degenerate fields](DegenerateFields.md) again, now for matrices. The algebra is the
one of the [previous guide](Matrices.md), with $K\varepsilon_1+\varepsilon_2+\varepsilon_3=0$.

Gaiotto, Rapčák and Zhou, [arXiv:2309.16929](https://arxiv.org/abs/2309.16929), §8,
computed the correlators of matrix Miura operators of one kind and showed that they
commute with a spin Calogero Hamiltonian. Eberhardt and Procházka,
[arXiv:1910.00041](https://arxiv.org/abs/1910.00041), §3, explained that only the
exchange of two parameters remains of the triality of the case $K=1$. Fields of two kinds
with matrix indices were studied before in connection with cosets, see Estienne and Bernevig,
[arXiv:1107.2534](https://arxiv.org/abs/1107.2534), §4, and Creutzig and Hikida,
[arXiv:1906.05868](https://arxiv.org/abs/1906.05868), §3. The second kind of matrix Miura
factor is due to Rapčák, [arXiv:1910.00031](https://arxiv.org/abs/1910.00031), §5.3. Gaiotto
and Zeng, [arXiv:2603.08783](https://arxiv.org/abs/2603.08783), §3.4, define matrix Miura
operators of both kinds as products of degenerate fields.

## Start with two points

Take $\varepsilon_1\mathsf c=1$. Then the algebra has a quotient with one copy of the
currents, and the Miura operator is $M(x)=-\varepsilon_3\partial+\varepsilon_1J(x)$, a
$K\times K$ matrix. With the double pole of the previous guide the correlator is

$$
\langle M(x_1)M(x_2)\rangle=\varepsilon_3^2\thinspace\partial_1\partial_2
+\frac{\varepsilon_1^2+\varepsilon_1\varepsilon_3P}{(x_1-x_2)^2} .
$$

Here $P$ exchanges the two spins. It comes from $\delta_{ad}\delta_{cb}$ in the operator
product of $J^{ab}$ and $J^{cd}$: the row index at one point is the column index at the
other one. Compare this with

$$
H=\varepsilon_3(\partial_1^2+\partial_2^2)-\frac{2(\varepsilon_1^2/\varepsilon_3+\varepsilon_1P)}{(x_1-x_2)^2}
=\varepsilon_3(\partial_1+\partial_2)^2-\frac2{\varepsilon_3}\langle M(x_1)M(x_2)\rangle .
$$

As for one boson, the two-point function commutes with $H$ because it is invariant under
translations. For three points this argument does not help any more.

## Two kinds of spins

The [duality](Matrices.md#exchanging-two-parameters) of the previous guide, composed with the
conjugation, is an isomorphism from the algebra with $\varepsilon_2$ and
$\varepsilon_3$ exchanged. So every matrix algebra contains the coefficients of a second
Miura operator, if $\varepsilon_2$ and $\varepsilon_3$ are invertible. We number the two operators by the direction
of the parameters,

$$
M^{(k)}(x)=\sum_{s\ge0}t^{(k)}_s(x)\thinspace(-\varepsilon_k\partial)^{\lambda_k-s},\qquad k=3,2,\qquad
\lambda_3=\varepsilon_1\mathsf c,\quad\lambda_2=\frac{\varepsilon_1\varepsilon_3\mathsf c}{\varepsilon_2},
$$

with $t_0^{(k)}=1$ and $t^{(3)}_{s+1}=\varepsilon_1u_s$. In Lean the kind is `true` for
$k=3$ and `false` for $k=2$. The modes of the currents act on both by constant matrices,

$$
[J^{ab}_n,M^{(k)}(x)]=x^nX_k^{ab}M^{(k)}(x)-M^{(k)}(x)\thinspace X_k^{ab}x^n,\qquad
X_3^{ab}=E_{ba}+\frac{\varepsilon_1}{\varepsilon_3}\delta_{ab},\qquad X_2^{ab}=-E_{ab} ,
$$

where $E_{ab}$ are the matrix units, and the derivatives in $M^{(k)}(x)$ act on the factor $x^n$ to
the right of it. The formulas show the difference of the two kinds.
The row of $M^{(3)}$ transforms like a vector, the row of $M^{(2)}$ like a covector. The
commutator with the operator $`(u_1^{ab})_{(0)}`$, $a\ne b$, has the same form for both kinds
as well, with the mass $\varepsilon_k$ in front of the derivative
([`MatW1Inf.isMatrixMiura_miuraField`](../RectangularW/Sphere/MiuraOperators.lean)).

## Particles with spin

Choose a kind $k_i$ at every point $x_i$. The correlator of the operators
$M^{(k_i)}(x_i)$ commutes with

$$
H=\sum_i\varepsilon_{k_i}\partial_i^2-\sum_{i\ne j}\frac{W_{ij}}{(x_i-x_j)^2},\qquad
W_{ij}=\frac{\varepsilon_1^2}{\varepsilon_{k_i}}+\varepsilon_1P_{ij}\quad(k_i=k_j),\qquad
W_{ij}=-\varepsilon_1P_{ij}^{\mathsf t}\quad(k_i\ne k_j).
$$

The matrix $P^{\mathsf t}$ is the exchange of the spins, transposed in one of the two
factors. It maps $v\otimes w$ to $\sum_av_aw_a$ times $\sum_ae_a\otimes e_a$, so it is $K$ times a projection:
particles of different kinds interact only if their spins form an invariant.

Call an operator *normalized* if it has the form
$\sum_{s\in\mathbb N^n}J_s(x)\prod_i(-\varepsilon_{k_i}\partial_i)^{\lambda_{k_i}-s_i}$, where
$J_0$ is the identity matrix and the entries of $J_s$ are homogeneous polynomials of
degree $s_1+\cdots+s_n$ in the functions $1/(x_i-x_j)$. The correlator is normalized, and

* it is the only normalized operator that commutes with $H$;
* it is also the only normalized operator that commutes with the operators

$$
Q^{ab}=\sum_i\varepsilon_{k_i}e_{ab}^{(i)}\partial_i
+\varepsilon_1\sum_{i\ne j}\frac1{x_i-x_j}\sum_ce_{ac}^{(i)}e_{cb}^{(j)},\qquad a\ne b,
$$

where $e_{ab}^{(i)}$ acts on the spin at $x_i$, by $E_{ab}$ for the kind 3 and by
$-E_{ba}$ for the kind 2. The parameter $\mathsf c$ enters neither in $H$ nor in
$Q^{ab}$. It is only in the exponents.

```lean
import RectangularW.Sphere.Correlators

open VertexAlgebraTools RectangularW MatW1Inf

/-- Two by two matrices, any number of points and any kinds: first-order equations determine the correlator. -/
example {n : ℕ} (ε₁ c : ℚ) (ε₂ ε₃ : ℚˣ) (hε : (Fintype.card (Fin 2) : ℚ) * ε₁ + ε₂ + ε₃ = 0) (k : Fin n → Bool)
    {A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) (MultivarPsiDO n ℚ)} (hA : IsNormalizedMatrix A)
    (h : ∀ a b, a ≠ b → MatrixCommutesWith (twoKindCharge (fun i => (kindMass ε₂ ε₃ (k i) : ℚ)) ε₁ k a b)
      (fun i => kindExponent ε₁ ε₂ ε₃ c (k i)) A) :
    A = miuraCorrelator ε₁ ε₂ ε₃ hε c k :=
  (eq_miuraCorrelator_iff_charge ε₁ ε₂ ε₃ hε c k).mpr ⟨hA, h⟩
```

*Why first order is enough.* The operator $`(u_1^{ab})_{(0)}`$ annihilates the vacuum, and it raises
the energy by one, so no vector in its image has a component along the vacuum. For $a\ne b$ it
acts on $M^{(k)}(x)$ by the derivative and by normally ordered products with the currents. In a correlator one moves the
currents to the other points, and the result is the commutator with $Q^{ab}$. Now take the difference of two solutions, and let
$C=J_s$ be one of its coefficients with the smallest $s_1+\cdots+s_n$. The terms of the highest order in the commutators
with the $Q^{ab}$ show, by an induction on $s_i$, that $C$ commutes with the matrices $e_{ab}^{(i)}$ at every point. So $C$ is a
function times the identity matrix. Multiply the terms of the next order by $e_{ba}^{(i)}$, take the trace, and add the same
equation with $a$ and $b$ exchanged. Only $\partial_iC$ remains, multiplied by $2\varepsilon_{k_i}K^{n-1}$. So $C$ is constant, and a constant that is a
homogeneous polynomial of positive degree in the $1/(x_i-x_j)$ vanishes. For $K=1$ there are no
operators $Q^{ab}$, and one needs the field of weight three and the Hamiltonian.

*Why the equation with the Hamiltonian follows.* $H$ commutes with the $Q^{ab}$. This is a calculation with matrices at two
and three points. For two points of different kinds it uses that $P^{\mathsf t}$ has the square $KP^{\mathsf t}$, and the terms with
$(x_i-x_j)^{-3}$ cancel only for masses with $K\varepsilon_1+\varepsilon_2+\varepsilon_3=0$. So the commutator of $H$ with the
correlator commutes with the $Q^{ab}$ as well, and by the argument above it vanishes
([`MatrixCommutesWith.twoKindCalogero`](../VertexAlgebraTools/DifferentialOperators/TwoKinds.lean)).

*Sources.* The Hamiltonian with exchange of spins is in Ha and Haldane,
[arXiv:cond-mat/9204017](https://arxiv.org/abs/cond-mat/9204017), (2.1), with a trigonometric potential, and in Minahan and
Polychronakos, [arXiv:hep-th/9206046](https://arxiv.org/abs/hep-th/9206046), (11). For one kind the operators $Q^{ab}$ are, up to
a factor, the rational limit of the operators $T_1^{ab}$ of Bernard, Gaudin, Haldane and Pasquier, [arXiv:hep-th/9301084](https://arxiv.org/abs/hep-th/9301084),
(2.6), (3.12) and (3.13), which commute with the Hamiltonian. In this form they are the $J_1^{ab}$ of Bernard, Hikami and Wadati,
[arXiv:hep-th/9412194](https://arxiv.org/abs/hep-th/9412194), (5) and (10); see also Hikami and Wadati, J. Phys. Soc. Jpn. 62 (1993) 4203. For $K=1$ the operator for several kinds of particles is (2.15) of Gaiotto and Rapčák,
[arXiv:2012.04118](https://arxiv.org/abs/2012.04118). Hamiltonians for two types of particles with spin are in Feigin, Vasilev and
Vrabec, [arXiv:2509.14099](https://arxiv.org/abs/2509.14099), (3.12), at the couplings $1/k$. For $k=K-1$ their operator is $H$ at
$\varepsilon_1:\varepsilon_2:\varepsilon_3=-1:1:K-1$. For all parameters $H$ can be obtained from the meromorphic coproduct of
Gaiotto, Rapčák and Zhou, Proposition 5.0.2, applied to the element $t_{2,0}$ of their algebra, in their representations
(2.23) and (2.33).

## What follows from uniqueness

* *Composition.* The operators of the algebras with the parameters $\mathsf c_1$ and $\mathsf c_2$
  compose to those for $\mathsf c_1+\mathsf c_2$
  ([`MatW1Inf.miuraCorrelator_add`](../RectangularW/Sphere/Correlators.lean)). In the algebra this is
  the coproduct, $\Delta M^{(k)}(x)=M^{(k)}(x)\thinspace M^{(k)}(x)$, with a product of matrices and of
  operators ([`MatW1Inf.coprod_miuraField`](../RectangularW/Sphere/Coproduct.lean)).
* *Exchange.* The exchange of $\varepsilon_2$ and $\varepsilon_3$ exchanges the two kinds and
  changes nothing else ([`MatW1Inf.miuraCorrelator_exchange`](../RectangularW/Sphere/Correlators.lean)).
* *A power.* If all operators are of the kind 3, the correlator is the power
  $\mathcal D_n^\lambda$ of the previous guide
  ([`MatW1Inf.miuraCorrelator_const_true`](../RectangularW/Sphere/Correlators.lean)). For any combination of the two
  kinds the correlator for $x\mathsf c$ is the power with the exponent $x$ of the one for
  $\mathsf c$, given by a binomial series that is finite for every coefficient. So the
  coefficients are polynomials in $\mathsf c$
  ([`MatW1Inf.coeffFam_miuraCorrelator_mul`](../RectangularW/Sphere/Powers.lean)).
* *Recover the algebra.* Take matrices of fields $U_s$ in any vertex algebra with a linear
  functional. Suppose that for every $n$ the correlator of $n$ operators
  $\sum_sU_s(x)(-\varepsilon_3\partial)^{\lambda-s}$ is normalized and commutes with $H$ for particles of
  one kind. If $\varepsilon_1$ and $\varepsilon_3$ are invertible, the $U_s$ generate the matrix algebra
  with $\varepsilon_1\mathsf c=\lambda$, up to null vectors. The Miura operator of the other
  kind is then determined by its correlators with any number of the first ones
  (`HasSpinCalogeroCorrelators.of_at_most_one`).

```lean
import RectangularW.Sphere.Reconstruction

open VertexAlgebraTools RectangularW

/-- An algebra without null vectors that is generated by such fields is a quotient of the matrix algebra. -/
example {V : Type*} [AddCommGroup V] [Module ℚ V] [VertexAlgebra ℚ V] {ω : V →ₗ[ℚ] ℚ} {ε₁ c : ℚ} {ε₃ : ℚˣ}
    {U : ℕ → Fin 3 → Fin 3 → V} (hε₁ : IsUnit ε₁)
    (h : HasSpinCalogeroCorrelators ω ε₁ (fun _ : Unit => true) (fun _ => ε₃) (fun _ => ε₁ * c) fun _ => U)
    (hV : vertexClosure ℚ (Set.range (matGen U)) = ⊤) (hω : ∀ y ∈ rad ω, y = 0) :
    ∃ φ : VertexAlgHom ℚ (MatW1Inf (Fin 3) ℚ ε₁ ε₃ c) V, Function.Surjective φ :=
  let ⟨φ, hφ⟩ := h.existsUnique_hom hε₁ hV hω
  ⟨φ, hφ.2.1⟩
```

## Pairs of degenerate fields

The kernel of a Miura operator is again a product of two fields. For each kind there is a column of fields
$\varphi^-_a(x)$ and a row of fields $\varphi^{+b}(x')$, and in the channel of the vacuum

$$
\varphi^-_a(x)\varphi^{+b}(x')=(x'-x)^{-1-\lambda_k}\sum_{d\ge0}W^{ab}_d(x)(x'-x)^d,\qquad
W_d=\frac{t^{(k)}_d}{(-\varepsilon_k)^d\lambda_k(\lambda_k-1)\cdots(\lambda_k-d+1)} .
$$

We assume that $1+\lambda_k$ is not one of the numbers $0,1,2,\ldots$ The correlator $G(x,x')$ of $n$
pairs is a matrix: its rows are the indices of the fields $\varphi^-$, its columns those of the fields
$\varphi^+$. It satisfies

$$
H_x\thinspace G=G\thinspace H_{x'} ,
$$

where $H_x$ acts on the variables $x_i$ and on the rows, and $H_{x'}$ on the variables $x_i'$ and on the columns, and it is the only normalized
solution ([`MatW1Inf.eq_pairCorrelator_iff`](../RectangularW/Sphere/PairCorrelators.lean)). The same is true for the
operators $Q^{ab}$ in place of $H$, that is, $`Q^{ab}_xG=GQ^{ab}_{x'}`$. Here a derivative $\partial_i$ that acts from the right is
$-\partial/\partial x_i'$; for $H$ the sign does not matter. The proof goes back to operators, as for $K=1$.

For two pairs $G$ is the product of the two-point functions with a matrix $h(\eta)$ of functions of the cross ratio

$$
\eta=\frac{(x_1'-x_1)(x_2'-x_2)}{(x_1-x_2)(x_1'-x_2')} .
$$

For pairs of different kinds it is linear, and for two pairs of the kind $k$ there are two hypergeometric functions. Let
$g=\varepsilon_1/\varepsilon_k=\lambda_k/\lambda_1$ with $\lambda_1=\varepsilon_3\mathsf c$. Then

$$
h(\eta)=1-\frac\eta{\lambda_1}P^{\mathsf t}\qquad\text{and}\qquad
h(\eta)={}_2F_1(g,-g;-\lambda_k;\eta)+\frac\eta{\lambda_1}\thinspace{}_2F_1(1+g,1-g;1-\lambda_k;\eta)\thinspace P
$$

([`MatW1Inf.pairCorrelator_two_ne`, `MatW1Inf.pairCorrelator_two_same`](../RectangularW/Sphere/FourPoint.lean)). The number $K$ does not occur in these
formulas. Put $P=1$: the sum of the two series is ${}_2F_1(1+g,-g;-\lambda_k;\eta)$, and this is the function for $K=1$.

For one copy of the currents the second function is the four-point function of Knizhnik and Zamolodchikov,
[Nucl. Phys. B 247 (1984) 83](https://doi.org/10.1016/0550-3213%2884%2990374-2). For $K=1$ both functions are in Papadodimas and Raju,
[arXiv:1108.3077](https://arxiv.org/abs/1108.3077), (3.6)–(3.10), and for $K=2$ the second one is in Estienne and Bernevig,
[arXiv:1107.2534](https://arxiv.org/abs/1107.2534), (44), (45). They also state as a conjecture that eigenfunctions of the spin
Calogero–Sutherland operator are correlators of a coset. The equation of Knizhnik and Zamolodchikov with an arbitrary number in place of the rank was
studied by Etingof, Motorin, Varchenko and Zhu, [arXiv:2504.02266](https://arxiv.org/abs/2504.02266).

If one pair is expanded, one obtains the correlators of the currents with a pair, and from both pairs the two-point functions of the fields $W_s$
(`MatW1Inf.pairCorrelator_current_same`, `MatW1Inf.pairCorrelator_two_same_succ` and the corresponding statements for different kinds). As for $K=1$ the pairs determine the algebra
up to null vectors ([`HasSpinPairCorrelators.exists_equiv_generated`](../RectangularW/Sphere/PairReconstruction.lean)).

The two-point functions of the generators are polynomials in the parameters. So they are known for all values, also if the exponents are
excluded above or if $\varepsilon_2$ is not invertible. With $\lambda=\varepsilon_1\mathsf c$ and
$[x]_r=x(x-1)\cdots(x-r+1)$,

```math
\begin{aligned}
\langle u_p^{ab}(x)u_q^{a'b'}(y)\rangle=\frac{(-1)^q\thinspace\mathsf c}{(x-y)^{p+q+2}}\sum_{m=0}^{\min(p,q)}
&\frac{(p+q-m)!\thinspace\varepsilon_3^{p+q-2m}}{m!\thinspace(m+1)!\thinspace(p-m)!\thinspace(q-m)!}
[\lambda-1]_m[\lambda-m-1]_{p-m}[\lambda-m-1]_{q-m}\\
&\times\prod_{j=1}^m(j^2\varepsilon_3^2-\varepsilon_1^2)\thinspace
\bigl(\varepsilon_1\delta_{ab}\delta_{a'b'}+(m+1)\varepsilon_3\delta_{ab'}\delta_{a'b}\bigr)
\end{aligned}
```

([`MatW1Inf.vacExp_prod_gen_gen`](../RectangularW/Sphere/TwoPoint.lean)). In another form this is (3.9) and (3.10) of Eberhardt
and Procházka. For $K=1$ see Procházka, [arXiv:1411.7697](https://arxiv.org/abs/1411.7697), (134) and (143).

## Degenerate fields as operators

So far the fields $\varphi^\mp$ were functions of the points. They are also operators between modules. Begin with one copy
of the currents, $\varepsilon_1\mathsf c=1$. Every module of the currents of $`\mathfrak{gl}_K`$ with the double pole
$(\varepsilon_3/\varepsilon_1)\delta_{ad}\delta_{cb}+\delta_{ab}\delta_{cd}$ is a module of our algebra, on which
$u_1,u_2,\ldots$ act by zero. Take a primary field of these currents in the dual of the fundamental representation,
$`[J^{ab}_n,\varphi_f(x)]=-\delta_{fa}x^n\varphi_b(x)`$. Translations act on it by the derivative, and this gives the
equation of Knizhnik and Zamolodchikov

$$
\varepsilon_2\thinspace\partial\varphi_f(x)=\varepsilon_1\sum_h{:}J^{hf}(x)\varphi_h(x){:} .
$$

This is a field $\varphi^-$ of the kind 2. A primary field in the fundamental representation is a field $\varphi^+$.

For the other modules the derivative of the field is not known. But the commutators with the operators $`(u_1^{ab})_{(0)}`$,
$a\ne b$, are. On any module put

$$
\mathcal E^{ab}=(u_1^{ab})_{(0)}-\varepsilon_1\sum_{m\ge0}\sum_cJ^{ac}_{-1-m}J^{cb}_m .
$$

A *degenerate field* $\varphi^-$ of the kind $k$ is a column of series in $x$, whose coefficients are linear maps from a module
$N$ to a module $M$, such that translations act by the derivative and

$$
[J^{ab}_n,\varphi(x)]=x^nX_k^{ab}\varphi(x),\qquad
[\mathcal E^{ab},\varphi(x)]=-\varepsilon_kX_k^{ab}\partial\varphi(x)
+\varepsilon_1\sum_{m\ge0}\sum_cx^m\bigl(J^{cb}_{-1-m}X_k^{ac}-J^{ac}_{-1-m}X_k^{cb}\bigr)\varphi(x)\quad(a\ne b).
$$

The Miura operator $M^{(k)}(x)$ satisfies the same equations with additional terms, in which the matrices, the powers of $x$ and
the derivative stand to the right of $M^{(k)}(x)$
([`MatW1Inf.isInsertion_miuraField`](../RectangularW/Degenerate/MiuraInsertions.lean)). For a row $\varphi^+$ only these additional
terms are present, and the derivative, which acts from the right, is $-\partial$. In Lean one definition covers the three cases
([`leftEnd`, `rightEnd`, `crossing`](../RectangularW/Degenerate/Lines.lean)).

*Correlators.* In a product of such operators at different points the commutators with $\mathcal E^{ab}$ add up, if one moves
the modes $J_{-1-m}$ to the left and the modes $J_m$ to the right. On the way they produce the terms with $1/(x_i-x_j)$. The
operator $\mathcal E^{ab}$ annihilates the vacuum, and the vacuum expectation value vanishes on its image. So every vacuum correlator $G$
of Miura operators and degenerate fields, in any order and of any kinds, satisfies

$$
Q^{ab}_L\thinspace G=G\thinspace Q^{ab}_R\qquad(a\ne b),
$$

where $Q_L^{ab}$ contains the points of the fields $\varphi^-$ and of the Miura operators, and $Q_R^{ab}$ those of the
fields $\varphi^+$ and again of the Miura operators
([`MatW1Inf.correlator_charge`](../RectangularW/Degenerate/LineCorrelators.lean)). As in the section on pairs, a derivative acts from the
right as $-\partial$.

*Products.* On a module $M$ let the product of two degenerate fields of the kind $k$, with any module between them, have the form
$\varphi^-(x)\varphi^+(x')=(x-x')^{-1-\lambda_k}(1+O(x'-x))$. Then the fields $W_d(x)$ in the expansion in powers of $x'-x$
satisfy, for all values of the parameters,

$$
(-\varepsilon_k)^d\lambda_k(\lambda_k-1)\cdots(\lambda_k-d+1)\thinspace W_d(x)=t^{(k)}_d(x)
$$

([`fusion_eq_miuraField`](../RectangularW/Degenerate/Fusion.lean)). If $\lambda_k$ is not one of the numbers $0,1,2,\ldots$, the
product is therefore the integral kernel of the Miura operator on $M$ (`fusion_eq_pairField` in the same file). Gaiotto and Zeng use this product as the definition of
the matrix Miura operators and expect that it agrees with the other definitions. *Proof.* The operator with this kernel
satisfies the equations of a Miura operator. Up to a homomorphism between the modules there is only one operator with these
equations and with the exponents $\lambda_k,\lambda_k-1,\ldots$
([`MatW1Inf.exists_leading_of_kind`](../RectangularW/Degenerate/MiuraUniqueness.lean), and `MatW1Inf.eq_miuraOp_iff` for the leading
coefficient $1$). The argument is the one for correlators above:
the first coefficient commutes with all matrices, the next order gives its derivative, and then the exponent is fixed. So the
vacuum correlators of such products are the functions $G$ of the last section
([`coeff_expand_pairCorrelator`](../RectangularW/Degenerate/Fusion.lean)).

*Such pairs exist at every level.* If the numbers $\lambda_k,\lambda_k-1,\lambda_k-2,\ldots$ are invertible, there are a module $M$ and
fields $\varphi^+$ from the vacuum module to $M$ and $\varphi^-$ from $M$ back to the vacuum module, whose product is the integral
kernel of the Miura operator ([`exists_isDegeneratePair`](../RectangularW/Degenerate/PairExistence.lean)). *The idea of the
proof.* Apply the kernel to an element $v$ of the algebra and expand it in the powers of $x'$. The coefficients are functions of $x$ with values
in the algebra, and $M$ is the space that all these functions span. So $\varphi^-(x)$ is the evaluation of such a function at $x$. To see that $M$
is a module one uses a general statement. Let $\varphi(x)$ be fields from a space $M$ to a module of a vertex algebra which separate the
vectors of $M$. Call a field $A(z)$ on $M$ a partner of the element $a$ if $a(z)\varphi(x)$ and $\varphi(x)A(z)$ agree after multiplication by a power
of $z-x$. If generators of the algebra have partners, then all elements have them, and $M$ is a module
([`moduleOfPartners`](../VertexAlgebraTools/Modules/ModulesFromOperators.lean)). The commutators of the Miura operator give the partners of
the currents and an operator on $M$ for $`(u_1^{ab})_{(0)}`$, $a\ne b$, and this is enough.

For special levels the pairs are well known fields. For one copy of the currents, if $\lambda_2=\varepsilon_3/\varepsilon_2$ is not one of the numbers
$0,1,2,\ldots$, the primary field $\varphi^+$ maps the vacuum module to the module that is induced from the fundamental
representation, and the primary field $\varphi^-$ maps it back
([`exists_isDegeneratePair_current`](../RectangularW/Degenerate/CurrentFields.lean)). The field $\varphi^-$ is
given by the solution of the equation of Knizhnik and Zamolodchikov
([`existsUnique_dualField`](../VertexAlgebraTools/WeylModules/FundamentalFields.lean)). The exchange of $\varepsilon_2$ and $\varepsilon_3$
turns this pair into one of the kind 3, for another level
([`isDegeneratePair_exchange_iff`](../RectangularW/Degenerate/ExchangeLines.lean)). At $\varepsilon_1=0$ free fermions
are an example ([`isDegeneratePair_chi_psi`](../RectangularW/Degenerate/FermionFields.lean)).

*Tensor products.* As for $K=1$, a field $\varphi^-$ on the first factor of a tensor product of modules is a degenerate field again,
and so is a field $\varphi^+$ on the second factor. The parameters $\mathsf c$ of the two factors add up. If a Miura operator on the
first factor has finite order, it can act on the position of a field $\varphi^-$ of the same kind on the second factor. The product of the matrix and
the column is a degenerate field on the tensor product
([`MatW1Inf.isInsertion_miuraOp_composeLeft`](../RectangularW/Degenerate/LineComposition.lean)).

For Miura operators of one kind the equations are Theorem 16 of Gaiotto, Rapčák and Zhou, §8. For $K=1$ see §2.4 and §3 of
Gaiotto and Rapčák, [arXiv:2012.04118](https://arxiv.org/abs/2012.04118). For products of primary fields of $\mathfrak{su}(2)$ at level one such
equations are in Bernard, Pasquier and Serban, [arXiv:hep-th/9404050](https://arxiv.org/abs/hep-th/9404050), (4.6) and (4.8), with trigonometric functions.

## The vectors that they create

Let $\varphi^-$ start from the vacuum module. It creates $K$ vectors $w_f=\varphi_f(0)|0\rangle$, and
$\varphi_f(x)|0\rangle=e^{xD}w_f$ with the translation operator $D$. At $x=0$ the equations above say

$$
J^{ab}_nw=0\quad(n>0),\qquad J^{ab}_0w=X_k^{ab}w,\qquad
(u_1^{ab})_{(0)}w=-\varepsilon_kX_k^{ab}Dw+\varepsilon_1\sum_cJ^{cb}_{-1}X_k^{ac}w\quad(a\ne b),
$$

where the matrices act on the index of $w$. The last equation is a relation at level one. (For $K=1$ the definition
contains a relation at level two, and a relation at level one for the field of weight three follows from it.) Conversely, any $K$ vectors of a module $M$ with these properties come from exactly one degenerate
field from the vacuum module to $M$. On a vector $a$ of the algebra it is $\varphi_f(x)a=e^{xD}Y(a,-x)w_f$
([`bijOn_leftEnd`](../RectangularW/Degenerate/VacuumFields.lean)).

The relation determines how the zero modes of all generators act on the vectors. The reason is that the commutator of
$`(u_1^{ab})_{(0)}`$ with a mode of $u_s$ contains a mode of $u_{s+1}$. For $s\ge1$

$$
(u_s^{ab})_{(s)}w_f=0\quad(k=2),\qquad
(u_s^{ab})_{(s)}w_f=\frac{(-\varepsilon_3)^s}{s!}\prod_{j=1}^s\Bigl(j^2-\frac{\varepsilon_1^2}{\varepsilon_3^2}\Bigr)
\Bigl(\delta_{fb}w_a+\frac{\varepsilon_1}{(s+1)\varepsilon_3}\delta_{ab}w_f\Bigr)\quad(k=3).
$$

The parameter $\mathsf c$ does not occur. For $\varphi^+$ it does, for example
$`(u_s^{ab})_{(s)}w_f=\varepsilon_3^s(\lambda_3-1)(\lambda_3-2)\cdots(\lambda_3-s)\delta_{fb}w_a`$ for the kind 2. The conformal weight
of the vectors is $(1+\lambda_k)/2$ for both sorts
([`IsLeftMultiplet.act_gen`, `IsRightMultiplet.act_gen`, `IsLeftMultiplet.act_virasoro`](../RectangularW/Degenerate/Weights.lean)).
Without the contribution of the current $\mathrm{tr}\thinspace u_0$ the weights of the two kinds are those of the two basic states of the coset
in Creutzig and Hikida, [arXiv:1906.05868](https://arxiv.org/abs/1906.05868), (3.59), (3.60). They also find null vectors at level one
for $K=2$ and two Miura factors.

Over a field of characteristic zero, with $\varepsilon_2$ and $\varepsilon_3$ different from zero, there is for each kind
and each sort an irreducible module with such vectors $w\ne0$. It exists for every $\varepsilon_1$ and every $\mathsf c$, and it is
unique up to isomorphism.

```lean
import RectangularW.Degenerate.IrreducibleModules

open VertexAlgebraTools RectangularW MatW1Inf

/-- The irreducible module of a field `φ⁻` of the kind 2, for two by two matrices and any level. -/
example (ε₁ c : ℚ) (ε₂ ε₃ : ℚˣ) (hε : (Fintype.card (Fin 2) : ℚ) * ε₁ + ε₂ + ε₃ = 0) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℚ L) (_ : VertexModule ℚ (MatW1Inf (Fin 2) ℚ ε₁ ε₃ c) L)
      (w : Fin 2 → L), VertexModule.IsIrreducible ℚ (MatW1Inf (Fin 2) ℚ ε₁ ε₃ c) L ∧ LinearIndependent ℚ w ∧
        IsLeftMultiplet ε₁ ε₂ (ε₃ : ℚ) c (kindMass ε₂ ε₃ false) (kindData false (kindShift ε₁ ε₃ false)) w :=
  exists_irreducible_left hε c false
```

One four-point function recognizes this module. Put the vectors $w_f$ at $0$, their partners at $\infty$, and at $x$ and $x'$ a pair of
degenerate fields, of any kind $l$ for which $1+\lambda_l$ is not one of the numbers $0,1,2,\ldots$ With $t=(x'-x)/x$ the four-point function is the matrix $h(\eta)$ of the section on
pairs, at $\eta=-t$ for the vectors of $\varphi^-$ and at $\eta=t/(1+t)$ for those of $\varphi^+$. Conversely, let $M$ be an
irreducible module and $w\ne0$ a family of $K$ vectors that the modes lowering the energy annihilate. If the four-point function is this
one, then $M$ is the module of the degenerate field
([`isLeftMultiplet_iff_act_pairField_same`](../RectangularW/Degenerate/IrreducibleModules.lean) and three similar statements).

*Why the module exists.* Take the matrix algebra with one more index $o$ and with the same $\varepsilon_1$,
$\varepsilon_3$ and $\mathsf c$. It is a module of the algebra without this index, and its vectors $u_0^{of}$ satisfy the equations of $\varphi^-$, the
vectors $u_0^{fo}$ those of $\varphi^+$, both of the kind 2. The exchange of $\varepsilon_2$ and $\varepsilon_3$ gives the kind 3
([`exists_isLeftMultiplet`](../RectangularW/Degenerate/Existence.lean)). The module that these vectors generate has an irreducible
quotient in which they do not vanish ([`IsLeftMultiplet.exists_irreducible`](../RectangularW/Degenerate/IrreducibleModules.lean)). For the uniqueness there is a general theorem: an irreducible module is determined by the action of the
zero modes of generators on its vectors of the lowest energy
([`existsUnique_isHom_of_families`](../VertexAlgebraTools/Modules/LowestSpaces.lean)). It goes back to Zhu,
[J. Amer. Math. Soc. 9 (1996) 237](https://doi.org/10.1090/S0894-0347-96-00182-8).

## Even and odd indices

The spins can also be vectors of the superspace $`\mathbb C^{K_1|K_2}`$ with $K_1+K_2\ge2$. The algebra is then the one for
[even and odd indices](Matrices.md#even-and-odd-indices) of the previous guide, with $(K_1-K_2)\varepsilon_1+\varepsilon_2+\varepsilon_3=0$. The
results of this guide on Miura operators and on pairs of degenerate fields in the channel of the vacuum hold for all $K_1$ and $K_2$, with the following signs.

* *The order of the points.* The entry $(a,b)$ of a Miura operator is a field of the parity $|a|+|b|$, so the order of the fields matters. The
  matrix element of the correlator with the rows $a_1,\ldots,a_n$ and the columns $b_1,\ldots,b_n$ is
  $`\langle M^{a_nb_n}(x_n)\cdots M^{a_1b_1}(x_1)\rangle`$, multiplied by $\prod_{i<k}(-1)^{(|a_i|+|b_i|)|b_k|}$. With this sign products of matrices of fields give products of the
  matrices of correlators.
* *The spins* are $e_{ab}=(-1)^{|a|}E_{ab}$ for the kind 3 and $e_{ab}=-(-1)^{|a||b|}E_{ba}$ for the kind 2. The matrix $e_{ab}^{(i)}$ at the point $x_i$
  gets in addition the sign $\prod_{k>i}(-1)^{(|a|+|b|)|a_k|}$, where $a_k$ is the row index at $x_k$. So odd matrices at different points anticommute. The formula for the operators $Q^{ab}$ is the one above, without other signs. The commutators of the Miura operators with the currents are supercommutators, with
  $`X_k^{ab}=e_{ba}`$ and for $k=3$ in addition $(\varepsilon_1/\varepsilon_3)\delta_{ab}$. In the product $`M^{(k)}X_k^{ab}`$ the term $`M^{cf}X_{fd}`$ has the sign $(-1)^{(|c|+|f|)(|f|+|d|)}$; the product $`X_k^{ab}M^{(k)}`$ has no sign.
* *The second operator* is defined with the duality and the inverse of the conjugation, which is not an involution any more.
* *The interaction.* $P_{ij}$ is the graded exchange of the spins, and $P_{ij}^{\mathsf t}$ is a contraction with signs, which depend on the kind of the first point. Its square is
  $(K_1-K_2)P_{ij}^{\mathsf t}$. For $K_1=K_2$ it is nilpotent, but not zero.
* *The exchange* of $\varepsilon_2$ and $\varepsilon_3$ exchanges the two kinds, and it also multiplies the matrix element with the rows $a_i$ and the columns $b_i$ by
  $\prod_i(-1)^{|a_i|+|b_i|}$, where $i$ runs over the points of the kind 3 ([`Super.MatW1Inf.miuraCorrelator_exchange`](../RectangularW/Super/Sphere/Correlators.lean)).
* *To recover the algebra*, take vectors $U_s^{ab}$ of a vertex superalgebra with the parities $|a|+|b|$.

*One even and one odd index.* If these are the only indices, $a$ and $b$, then the two kinds have opposite masses, and

$$
Q^{ab}Q^{ba}+Q^{ba}Q^{ab}=-\varepsilon_3H
$$

([`Super.MatW1Inf.charge_anticommutator`](../RectangularW/Super/Sphere/Correlators.lean)), so an operator that commutes with $Q^{ab}$ and $Q^{ba}$ commutes with $H$, and only one normalized operator commutes with $H$. This replaces the proof in *Why first order is enough*, which needs two indices of the same parity. For one
kind of particles $H$ is then the Hamiltonian of the supersymmetric Calogero model of Freedman and Mende, [Nucl. Phys. B 344 (1990) 317](https://doi.org/10.1016/0550-3213%2890%2990364-J), without the harmonic
potential, and $Q^{ab}$, $Q^{ba}$ are its supercharges.

```lean
import RectangularW.Super.Sphere.Correlators

open VertexAlgebraTools RectangularW MatW1Inf

/-- One even and one odd index, any number of particles of both kinds: the Hamiltonian from two supercharges. -/
example {n : ℕ} (ε₁ : ℚ) (ε₂ ε₃ : ℚˣ) (hε : sdim ℚ ![.even, .odd] * ε₁ + ε₂ + ε₃ = 0) (k : Fin n → Bool) :
    let Q := superTwoKindCharge ![.even, .odd] (fun i => (kindMass ε₂ ε₃ (k i) : ℚ)) ε₁ k
    Q 0 1 * Q 1 0 + Q 1 0 * Q 0 1 = -(ε₃ : ℚ) • Super.MatW1Inf.miuraHamiltonian ![.even, .odd] ε₁ ε₂ ε₃ k :=
  Super.MatW1Inf.charge_anticommutator _ ε₁ ε₂ ε₃ hε k rfl rfl (by decide)
```

*One formula for all sizes.* If all operators are of the kind 3, the Hamiltonian contains the spins only through the exchanges $P_{ij}$. By the uniqueness the correlator for ordinary matrices does not change if the values
of the indices are permuted. So the equation for it is an equation in the group algebra of the permutations of the points, and this equation is the same for all $K_1$ and $K_2$. (That only the relations of the exchanges matter is an observation of
Basu-Mallick, [arXiv:hep-th/9602107](https://arxiv.org/abs/hep-th/9602107), §1.) Take ordinary matrices with at least $n$ rows (and at least two) and with the same
$\varepsilon_1,\varepsilon_3,\mathsf c$, and let $A_\sigma$ be the correlator of the entries $(1,\sigma(1)),\ldots,(n,\sigma(n))$ of the $n$ operators. Then for all $K_1$ and $K_2$

$$
\langle M^{(3)}(x_n)\cdots M^{(3)}(x_1)\rangle=\sum_{\sigma\in S_n}A_\sigma\thinspace P_\sigma ,
$$

([`Super.MatW1Inf.famCor_miuraSeq_eq_sum`](../RectangularW/Super/Sphere/FirstKind.lean)). The matrix element of $P_\sigma$ with the rows $a_i$ and the columns $b_i$ is zero unless
$`b_i=a_{\sigma(i)}`$ for all $i$. Then it is a sign, with a factor $-1$ for every two odd spins whose order changes. (For even indices it is the matrix $P_z$ of the previous guide
for $z=\sigma^{-1}$.) The same formula holds for the correlators of the generators $`u_{s_i}`$, and also for $\varepsilon_1=0$
([`Super.MatW1Inf.famCor_gen_eq_sum`](../RectangularW/Super/Sphere/FirstKind.lean)). For example, the two-point function of the generators is the one above, with the sign
$(-1)^{|a||b|+|b||a'|+|a'||a|}$ in front of $\delta_{ab'}\delta_{a'b}$ ([`Super.MatW1Inf.vacExp_prod_gen_gen`](../RectangularW/Super/Sphere/TwoPoint.lean)).

*Two pairs.* The correlators of [pairs of degenerate fields](#pairs-of-degenerate-fields) get the same sign for the order of the points. The functions $h(\eta)$ of two pairs are those
above, with the graded exchange $P$ and the contraction $P^{\mathsf t}$ with signs, and the sizes $K_1$ and $K_2$ do not occur in them. Let $a,a'$ be the indices of the fields $\varphi^-$
and $b,b'$ those of the fields $\varphi^+$. For two pairs of the same kind write $h(\eta)=A(\eta)+B(\eta)P$, so that $B$ contains the factor $\eta/\lambda_1$. The matrix elements are

$$
A(\eta)\thinspace\delta_{ab}\delta_{a'b'}+(-1)^{|a||a'|}B(\eta)\thinspace\delta_{ab'}\delta_{a'b} .
$$

For two pairs of different kinds they are $\delta_{ab}\delta_{a'b'}-s\frac{\eta}{\lambda_1}\delta_{aa'}\delta_{bb'}$ with $s=(-1)^{|a|}$, if the first pair has the kind 3, and $s=(-1)^{|b|}$ otherwise
([`Super.MatW1Inf.pairCorrelator_two_same`, `Super.MatW1Inf.pairCorrelator_two_ne`](../RectangularW/Super/Sphere/FourPoint.lean)). For
$K_1=K_2$ the two kinds have opposite masses and opposite exponents, $\varepsilon_2=-\varepsilon_3$ and $\lambda_2=-\lambda_3$.

The names of the theorems are those above with the prefix `Super`, and their files are in the directory `RectangularW/Super/Sphere`. The general theorem behind them is
[`MatrixCommutesWith.superTwoKindCalogero`](../VertexAlgebraTools/DifferentialOperators/TwoKinds.lean). Degenerate fields as operators between modules, and their modules, are not treated for
even and odd indices.

*Source.* For one kind of particles with spins in $`\mathbb C^{K_1|K_2}`$ the Hamiltonian, as the rational limit of a trigonometric or hyperbolic one, and the operators $Q^{ab}$ (their $T_1^{ab}$)
are in Ahn and Koo, [arXiv:hep-th/9505060](https://arxiv.org/abs/hep-th/9505060), §§3 and 4; for the rational model see also Ju, Wang and Wu, [arXiv:q-alg/9710005](https://arxiv.org/abs/q-alg/9710005), (2.1), (2.9) and (3.8). Ahn and Koo also show that for $K_1=K_2$ it is a sum of anticommutators, and that for $1|1$ the operators are those of
Freedman and Mende. Gaiotto and Zeng, [arXiv:2603.08783](https://arxiv.org/abs/2603.08783), §3.5, point to the algebras and the Calogero operators for $\mathfrak{gl}(K_1|K_2)$. For particles of two kinds a classical Hamiltonian with masses of opposite sign and spins of $SU(p|q)$ is in Okazaki and Smith,
[arXiv:1712.01370](https://arxiv.org/abs/1712.01370), (3.29)–(3.32); it comes from the matrix quantum mechanics with the group $U(N|M)$.

## The first direction

For $K=1$ there are three kinds of fields, one for each $\varepsilon_i$. For $K\ge2$ the one with the mass
$\varepsilon_1$ is missing in this guide. Its spins are not vectors of a space of finite dimension: the currents act on homogeneous functions of $K$ variables, or on twisted
functions on a projective space. Particles of this kind are described by Gaiotto, Rapčák and Zhou, Appendix A.1. They are not in the
library.

## Where the theorems are

The names in this guide are in the namespace `RectangularW`, and those with links to `VertexAlgebraTools` are in the namespace
`VertexAlgebraTools`.

| Question | Files |
| --- | --- |
| The two Miura operators, their coproduct and their exchange | [`Sphere/MiuraOperators`](../RectangularW/Sphere/MiuraOperators.lean), [`Sphere/Coproduct`](../RectangularW/Sphere/Coproduct.lean) |
| The correlators and the Hamiltonian | [`Sphere/Correlators`](../RectangularW/Sphere/Correlators.lean), [`Sphere/FirstKind`](../RectangularW/Sphere/FirstKind.lean), [`Sphere/Powers`](../RectangularW/Sphere/Powers.lean) |
| Pairs of fields, closed formulas for two pairs and for two generators | [`Sphere/PairCorrelators`](../RectangularW/Sphere/PairCorrelators.lean), [`Sphere/FourPoint`](../RectangularW/Sphere/FourPoint.lean), [`Sphere/TwoPoint`](../RectangularW/Sphere/TwoPoint.lean) |
| Which fields have such correlators? | [`Sphere/Reconstruction`](../RectangularW/Sphere/Reconstruction.lean), [`Sphere/PairReconstruction`](../RectangularW/Sphere/PairReconstruction.lean) |
| Degenerate fields and Miura operators between modules | [`Degenerate/Lines`](../RectangularW/Degenerate/Lines.lean), [`Degenerate/MiuraInsertions`](../RectangularW/Degenerate/MiuraInsertions.lean), [`Degenerate/LineCorrelators`](../RectangularW/Degenerate/LineCorrelators.lean), [`Degenerate/LineComposition`](../RectangularW/Degenerate/LineComposition.lean) |
| Products of two fields; the exchange of the two kinds | [`Degenerate/Fusion`](../RectangularW/Degenerate/Fusion.lean), [`Degenerate/MiuraUniqueness`](../RectangularW/Degenerate/MiuraUniqueness.lean), [`Degenerate/ExchangeLines`](../RectangularW/Degenerate/ExchangeLines.lean) |
| Both fields of a pair at every level | [`Degenerate/PairKernel`](../RectangularW/Degenerate/PairKernel.lean), [`Degenerate/KernelFactorization`](../RectangularW/Degenerate/KernelFactorization.lean), [`Degenerate/PairExistence`](../RectangularW/Degenerate/PairExistence.lean) |
| Fields from vectors | [`Degenerate/VacuumFields`](../RectangularW/Degenerate/VacuumFields.lean) |
| Zero modes and conformal weights | [`Degenerate/ZeroModes`](../RectangularW/Degenerate/ZeroModes.lean), [`Degenerate/Weights`](../RectangularW/Degenerate/Weights.lean) |
| The irreducible modules | [`Degenerate/Existence`](../RectangularW/Degenerate/Existence.lean), [`Degenerate/IrreducibleModules`](../RectangularW/Degenerate/IrreducibleModules.lean) |
| Examples: one copy of the currents, free fermions | [`Degenerate/CurrentFields`](../RectangularW/Degenerate/CurrentFields.lean), [`Degenerate/FermionFields`](../RectangularW/Degenerate/FermionFields.lean) |

Most of the arguments do not use the algebra. They stand in general files, which apply to other vertex algebras as well: differential
operators with matrices that commute with a Hamiltonian, operators whose commutators with currents are prescribed, the fields that belong to vectors of a module,
products of two fields that begin with the identity, and modules that are generated by their vectors of the lowest energy. The [guide to the
tools](Tools.md) says where they are.

## What is not proved

* Whether the module between the two fields of a pair is irreducible at a general level.
* The equation of Knizhnik and Zamolodchikov for several fields, and the action of the deformed double current algebra on products of degenerate
  fields. For $K=1$ see [Guide 5](Yangian.md).
* Bases of the irreducible modules, and modules for larger representations of $\mathfrak{gl}_K$.
* For even and odd indices: degenerate fields as operators, and the modules that they generate.

[Previous · Matrices of fields](Matrices.md) · [Tools](Tools.md) · [Return to the library](../README.md)
