[WInfinity](../README.md) / tools

# Tools for another vertex algebra

Suppose the vertex algebra you care about is not in this package. What can you still use? Everything that holds for
arbitrary vertex algebras or superalgebras is in a library of its own, `VertexAlgebraTools`. The other two libraries are built on it, but it
uses nothing of them, so you can take it alone. To use it in a project of your own, require the package as described in the
[README](../README.md#use-winfinity-in-another-project), and import only modules whose names begin with `VertexAlgebraTools`. Lake then
builds these modules and what they import, and nothing of the other two libraries. This page begins with a map of the library. Then it follows
the questions that one meets first with a new algebra. Each tool can be imported alone: the
[table](#what-an-import-brings-along) at the end shows how little comes along.

The base ring $R$ is a commutative $\mathbb Q$-algebra. Where the text asks for a field, it is a field that contains $\mathbb Q$. As in the
[first guide](FreeFields.md), $a_{(n)}b$ are the products of states.

## A map of the library

The files stand in directories, one for each subject. A file uses only files of its own directory and of directories
further up in this list. So the first three directories, for example, know nothing of vertex algebras.

| Directory | Contents |
| --- | --- |
| [Algebra](../VertexAlgebraTools/Algebra.lean) | Algebra and combinatorics: signs, sums, binomials, eigenvectors, tensors, Young diagrams |
| [Series](../VertexAlgebraTools/Series.lean) | Laurent series, rational functions of several points, and generating functions |
| [LinearAlgebra](../VertexAlgebraTools/LinearAlgebra.lean) | Linear tests for words and representations |
| [Induction](../VertexAlgebraTools/Induction.lean) | Induction and balanced tensor products |
| [CommutingTriples](../VertexAlgebraTools/CommutingTriples.lean) | Commuting triples over finite fields |
| [PlanePartitions](../VertexAlgebraTools/PlanePartitions.lean) | Reverse plane partitions and hooks |
| [DifferentialOperators](../VertexAlgebraTools/DifferentialOperators.lean) | Pseudo-differential operators and Calogero Hamiltonians |
| [Basic](../VertexAlgebraTools/Basic.lean) | Vertex superalgebras, fields, homomorphisms, words |
| [Constructions](../VertexAlgebraTools/Constructions.lean) | Subalgebras, products, tensor products, quotients, change of the base ring |
| [Conformal](../VertexAlgebraTools/Conformal.lean) | Gradings, energy operators, conformal vectors |
| [FreeBosons](../VertexAlgebraTools/FreeBosons.lean) | Free bosons, and a U(1) current in any vertex algebra |
| [OperatorProducts](../VertexAlgebraTools/OperatorProducts.lean) | The vertex algebra of a list of linear operator products |
| [SimpleQuotients](../VertexAlgebraTools/SimpleQuotients.lean) | Null vectors, ideals and simple quotients |
| [Correlators](../VertexAlgebraTools/Correlators.lean) | Correlators, Ward identities and reconstruction |
| [LeadingTerms](../VertexAlgebraTools/LeadingTerms.lean) | Leading terms with respect to a rank |
| [IndexCalculus](../VertexAlgebraTools/IndexCalculus.lean) | Operator products with sums over matrix indices, checked by computation |
| [AffineAlgebras](../VertexAlgebraTools/AffineAlgebras.lean) | Affine vertex algebras of Lie algebras and superalgebras, and ghosts |
| [Modules](../VertexAlgebraTools/Modules.lean) | Modules, spectral flow and vertex operators |
| [WeylModules](../VertexAlgebraTools/WeylModules.lean) | Weyl modules: modules induced from the zero modes |
| [ModeLocalization](../VertexAlgebraTools/ModeLocalization.lean) | Modules in which a mode is inverted |
| [FreePairs](../VertexAlgebraTools/FreePairs.lean) | Symplectic bosons and free fermions |
| [BRST](../VertexAlgebraTools/BRST.lean) | BRST complexes and their cohomology |
| [GeneralLinear](../VertexAlgebraTools/GeneralLinear.lean) | Currents of gl(M\|L) at irrational level |
| [Representations](../VertexAlgebraTools/Representations.lean) | Representations of gl(M\|L) labelled by Young diagrams |
| [MultiplicitySpaces](../VertexAlgebraTools/MultiplicitySpaces.lean) | Multiplicity spaces, and BRST reductions by gl(M\|L) with coefficients |

Each link leads to the file that imports the whole directory. The text at its beginning is a short guide: which question
the directory answers, with which definition to begin, which theorem stands in which file, and what is missing. The guide to
the [whole library](../VertexAlgebraTools.lean) explains the conventions.

A statement with `[VertexSuperAlgebra R V]` holds for vertex superalgebras, unless it also has `[AllEven R V]`, which says
that there are no odd vectors. It holds also for vertex algebras, because in
Lean a `VertexAlgebra` is a `VertexSuperAlgebra` without odd vectors. A statement with `[VertexAlgebra R V]` needs that
there are no odd vectors. If a statement without odd vectors has a version with signs, the name of this version usually contains "super" or ends with "of_homogeneous" or "of_even".
So if Lean finds no instance of `AllEven` or `VertexAlgebra`, look for this version.

In Lean all names of the library begin with `VertexAlgebraTools`. After
`open VertexAlgebraTools VertexSuperAlgebra` they are the names in the text. For an algebra that is given by a list
of operator products, open `LinearOPE` too, for correlators `Ser`, and for modules `VertexModule`.

## From operator products to a simple vertex algebra

Often one knows a set of generators and their operator products, and these are of the form

$$
a(z)b(w)\sim\frac{\beta_{ab}}{(z-w)^2}+\frac{\sum_cf_{ab}^{\thinspace c}\thinspace c(w)+\gamma_{ab}}{z-w}
$$

with numbers $\beta_{ab}$, $\gamma_{ab}$ and $f_{ab}^{\thinspace c}$. Write the numbers, together with the parities of the generators,
into a list `D`. Its type is called `LinearOPE` ([OperatorProducts.Definition](../VertexAlgebraTools/OperatorProducts/Definition.lean)): the fields are the parities `par`, the two
parts `lin` and `simple` of the simple pole, and `double`. Three more fields contain the conditions that the products respect the
parities: a generator $c$ in the simple pole of $a(z)b(w)$ has the parity $|a|+|b|$ (`lin_par`), and $\gamma_{ab}$, $\beta_{ab}$ vanish if $a$ and $b$ have
different parities (`simple_par`, `double_par`). This defines a vertex superalgebra `Voa D`. A homomorphism from it to any
other vertex superalgebra is the same as a family of vectors with the given parities and with these operator products
([OperatorProducts.UniversalAlgebra](../VertexAlgebraTools/OperatorProducts/UniversalAlgebra.lean)). Is the algebra as large as one expects? If the numbers satisfy skew-symmetry and
the Jacobi identity (`IsLie D`), the ordered words in the generators and their derivatives, in which no odd letter is
repeated, are a basis ([OperatorProducts.Basis](../VertexAlgebraTools/OperatorProducts/Basis.lean)). If in addition the generators have positive conformal weights, and
$R$ is a field, the quotient by the null vectors is a simple vertex superalgebra, and for even generators a simple vertex algebra
([SimpleQuotients.FromOperatorProducts](../VertexAlgebraTools/SimpleQuotients/FromOperatorProducts.lean)). The weights can be fractions: they are natural numbers `wt` in units of `1/scale`
([OperatorProducts.ConformalWeights](../VertexAlgebraTools/OperatorProducts/ConformalWeights.lean)). For example, symplectic bosons have the weight $\frac12$.

```lean
import VertexAlgebraTools.SimpleQuotients.FromOperatorProducts

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-- Symplectic bosons: `β(z) γ(w) ~ 1/(z - w)`, where `true` stands for `β` and `false` for `γ`. -/
def sympBosons : LinearOPE ℚ Bool where
  par _ := Parity.even
  lin _ _ := 0
  simple a b := if a = b then 0 else if a then 1 else -1
  double _ _ := 0
  lin_par _ _ _ h := by simp at h
  simple_par _ _ h := absurd h (by decide)
  double_par _ _ h := absurd h (by decide)

instance : IsEven sympBosons := ⟨fun _ => rfl⟩

/-- Skew-symmetry and the Jacobi identity. -/
theorem sympBosons_isLie : IsLie sympBosons where
  lin_skew _ _ := by simp [sympBosons]
  simple_skew a b := by rw [sg_eq_one]; cases a <;> cases b <;> simp [sympBosons]
  double_symm _ _ := by simp [sympBosons]
  lin_jacobi _ _ _ := by simp [sympBosons]
  simple_jacobi _ _ _ := by simp [sympBosons]
  double_inv _ _ _ := by simp [sympBosons]

/-- Both fields have the weight `1/2`: the weight `wt` is counted in units of `1/scale`. -/
def sympWeight : Weight sympBosons where
  scale := 2
  wt _ := 1
  lin _ _ _ h := by simp [sympBosons] at h
  simple _ _ h := absurd rfl h
  double _ _ _ := rfl

example (J : Submodule ℚ (SimpleVoa sympBosons_isLie)) (hJ : ∀ a (m : ℤ), ∀ x ∈ J, prod (𝕜 := ℚ) m a x ∈ J) :
    J = ⊥ ∨ J = ⊤ :=
  simpleVoa_simple _ sympWeight (fun _ => one_pos) hJ
```

The standard example with a bracket is the algebra of the currents of a Lie algebra. Let $\mathfrak g$ be a Lie algebra in the sense of Mathlib, with
a basis and a symmetric invariant form $\kappa$. The file [AffineAlgebras.LieAlgebras](../VertexAlgebraTools/AffineAlgebras/LieAlgebras.lean) defines its universal affine
vertex algebra with the products $x(z)y(w)\sim\kappa(x,y)/(z-w)^2+[x,y]\thinspace(w)/(z-w)$, proves the universal property and that the
choice of the basis does not matter, and forms the simple quotient. Take the Killing form, multiplied by any number $k$. (For a simple
Lie algebra this is the level $2h^\vee k$ in the usual normalization, so $k=-\frac12$ is the critical level.)

```lean
import VertexAlgebraTools.AffineAlgebras.LieAlgebras
import Mathlib.Algebra.Lie.TraceForm

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℚ 𝔤] (b : Module.Basis (Fin n) ℚ 𝔤) (k : ℚ)

/-- The products `x(z) y(w) ~ k (x, y)/(z - w)² + [x, y](w)/(z - w)` with the Killing form satisfy the Jacobi identity. -/
theorem killing_isLie : IsLie (lieOPE b (k • killingForm ℚ 𝔤)) :=
  lieOPE_isLie b ⟨fun x y => congrArg (k • ·) ((LieModule.traceForm_isSymm ℚ 𝔤 𝔤).eq x y)⟩
    fun x y z => (congrArg (k • ·) (LieModule.traceForm_lieInvariant ℚ 𝔤 𝔤 x y z)).trans (smul_neg _ _)

/-- The quotient by the null vectors is not zero, and it has no ideals. -/
example (J : Submodule ℚ (SimpleVoa (killing_isLie b k)))
    (hJ : ∀ a (m : ℤ), ∀ x ∈ J, prod (𝕜 := ℚ) m a x ∈ J) :
    (vac (𝕜 := ℚ) : SimpleVoa (killing_isLie b k)) ≠ 0 ∧ (J = ⊥ ∨ J = ⊤) :=
  ⟨simpleVoa_vac_ne_zero _, simpleVoa_simple _ (lieWeight b _) (fun _ => one_pos) hJ⟩
```

The proof does not ask whether $\mathfrak g$ is semisimple or whether the level is critical. For the Lie algebra
`Matrix I I R` of all matrices one more line is needed, because Mathlib does not make the commutator of an associative algebra a global
instance: `attribute [local instance 100] LieRing.ofAssociativeRing`. (Its subalgebras in Mathlib, such as
`LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`, work without it.) For several commuting copies of one list there is
[OperatorProducts.Copies](../VertexAlgebraTools/OperatorProducts/Copies.lean).

Now take some fields $u_1,\dots,u_m$ in such an algebra, for example polynomials in the currents and their derivatives. Do the ordered words
in the $u_i$ and their derivatives satisfy linear relations? For even generators, give every generator a rank, for example the rank one to every current.
Then it is enough to look at the terms of the highest rank, which are polynomials in commuting variables: if these and all their derivatives are algebraically
independent, there is no relation
([LeadingTerms.FreeGeneration](../VertexAlgebraTools/LeadingTerms/FreeGeneration.lean)). For this it is enough to look at the linear parts of these polynomials at one point
([Algebra.PolynomialDerivatives](../VertexAlgebraTools/Algebra/PolynomialDerivatives.lean)). For example, the ordered words in $J_{(-1)}J$ and its derivatives are linearly
independent for one current $J$ of any level, because $a^2$ has a linear part at the point $a=1$. In this way the package proves that the coefficients of a Miura
operator generate their algebra freely. For even and odd generators there is a criterion with the linear parts (`linearIndependent_modeWord_of_symbol_linear_part` in
[LeadingTerms.SuperFreeGeneration](../VertexAlgebraTools/LeadingTerms/SuperFreeGeneration.lean)).

The Virasoro algebra is not of the form at the beginning, because of its pole of order four. But it is a subalgebra of such an algebra. In the
algebra of one current $J$ of an invertible level $k$, the vector $\omega=\frac1{2k}J_{(-1)}J+a\thinspace\partial J$ is a conformal vector of the central charge
$1-12a^2k$ (`exists_shifted` in [AffineAlgebras.ShiftedConformalVectors](../VertexAlgebraTools/AffineAlgebras/ShiftedConformalVectors.lean)). So over a field every number occurs as a central charge. The ordered words in $\omega$ and its
derivatives are linearly independent, by the last paragraph, and they span the subalgebra that $\omega$ generates ([Basic.Words](../VertexAlgebraTools/Basic/Words.lean)). A homomorphism from
an algebra with such a basis is given by vectors with the same operator products (`homOfPoles` in [Constructions.DirectProducts](../VertexAlgebraTools/Constructions/DirectProducts.lean)).

## A conformal vector and its central charge

A conformal vector $\omega$ with its central charge $c$ is an element of `VirasoroElement K V` ([Basic.ConformalVectors](../VertexAlgebraTools/Basic/ConformalVectors.lean)). The library constructs
such vectors in several ways, over any commutative $\mathbb Q$-algebra $K$.

* *Currents of a Lie algebra.* Let the currents $X_a$ have the double poles $\kappa_{ab}$, and let the form $2\kappa$ plus the Killing form have the inverse $Y$. The Sugawara vector
  $`\sum Y_{ac}(X_a)_{(-1)}X_c`$ has the central charge $2\sum Y_{ac}\kappa_{ac}$ (`AffineCurrents.virasoro` in [AffineAlgebras.ConformalVectors](../VertexAlgebraTools/AffineAlgebras/ConformalVectors.lean)). For the algebra
  `AffineVoa b κ` of a finite-dimensional Lie algebra in Mathlib it exists over a field if the form $2\kappa$ plus the Killing form is not degenerate (`exists_affineVirasoro` in
  [AffineAlgebras.LieAlgebraConformalVectors](../VertexAlgebraTools/AffineAlgebras/LieAlgebraConformalVectors.lean)). For Lie superalgebras see `superAffineVirasoro` in
  [AffineAlgebras.AffineSuperalgebras](../VertexAlgebraTools/AffineAlgebras/AffineSuperalgebras.lean). If $\kappa=k\kappa_0$ and the Killing form is
  $2h\kappa_0$, for an invertible form $\kappa_0$ and an invertible number $k+h$, the central charge is $k\thinspace\mathrm{sdim}\thinspace\mathfrak g/(k+h)$
  (`exists_superAffineVirasoro` in the same file). The number $h$ can be zero.
* *Pairs of free fields* of the weights one and zero: $c=-2$ for every pair of fermions, and $c=2$ for every pair of symplectic bosons (`GhostFields.virasoro` in
  [AffineAlgebras.ConformalVectors](../VertexAlgebraTools/AffineAlgebras/ConformalVectors.lean)).
* *Other weights.* Let $h$ be a current with $h_{(1)}\omega=h$, $h_{(2)}\omega=-A\mathbf1$ and $h_{(1)}h=k\mathbf1$, and let all other products $h_{(n)}\omega$, $h_{(n)}h$ with $n\ge0$ vanish.
  Then $\omega+\partial h$ has the central charge $c+12A-12k$ (`exists_shifted`).
* *Tensor products.* The central charges are added (`tensorVirasoro` in [Constructions.SuperTensorInclusions](../VertexAlgebraTools/Constructions/SuperTensorInclusions.lean)).
* *Cosets.* If $\omega_V-f(\omega_U)$ commutes with the image of $f:U\to V$, it is a conformal vector of the commutant of $f(U)$, and the central charges are
  subtracted (`gkoCosetVirasoro` in [Conformal.Cosets](../VertexAlgebraTools/Conformal/Cosets.lean)).
* *Images.* A surjective homomorphism maps a conformal vector to one with the same central charge, for example in the simple quotient (`virasoroOfSurjective`). If
  the image of a vector under an injective homomorphism is a conformal vector, so is the vector (`virasoroOfInjective`). Both are in
  [AffineAlgebras.ShiftedConformalVectors](../VertexAlgebraTools/AffineAlgebras/ShiftedConformalVectors.lean).

In the first two cases one has to know that $\omega_{(0)}$ is the translation operator. This can be checked on generators (`zeroMode_eq_T` in [OperatorProducts.ProductWeights](../VertexAlgebraTools/OperatorProducts/ProductWeights.lean) for `Voa D`, and
in general `prod_zero_eq_smul_T_of_even` in [Constructions.GeneratedImages](../VertexAlgebraTools/Constructions/GeneratedImages.lean)).

## Null vectors

Where does the simple quotient come from? Let $V$ be a vertex algebra or a vertex superalgebra over a field, graded by integers, without negative weights and with only
the multiples of the vacuum in weight zero. Let $\chi$ be the projection to the vacuum. A vector $x$ is null if $\chi(b_{(n)}x)=0$ for
all $b$ and $n$. The quotient by the null vectors is always simple, and every proper graded ideal consists of null vectors
([SimpleQuotients.Simplicity](../VertexAlgebraTools/SimpleQuotients/Simplicity.lean)). So every vertex algebra with such a grading and a nonzero vacuum has a simple quotient (`exists_simple_quotient`).
If the weights are the eigenvalues of $L_0=\omega_{(1)}$ for a conformal vector $\omega$, the word *graded* can be omitted, since $L_0$ separates the weights.

To see that a given vector of `Voa D` is null, it is enough to look at the generators (`le_rad_of_nonneg_modes` in [SimpleQuotients.FromOperatorProducts](../VertexAlgebraTools/SimpleQuotients/FromOperatorProducts.lean)). If the simple poles do not contain the vacuum, as for the
currents of a Lie algebra or superalgebra: if the modes $a_{(m)}$, $m\ge1$, of all generators annihilate $x$, and $\chi(x)=0$, then $x$ is null (`mem_rad_of_positive_modes` in the same file). An example is $e_{(-1)}e$ for $\mathfrak{sl}_2$ at level one.

```lean
import VertexAlgebraTools.SimpleQuotients.Simplicity

open VertexAlgebraTools VertexSuperAlgebra

/-- If the weights are the eigenvalues of `ω₍₁₎`, every ideal that does not contain the vacuum consists of null vectors. -/
example {K V : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexAlgebra K V]
    {G : WeightGrading K V} (hG : G.CFTType) {χ : V →ₗ[K] K} (hχ : ∀ d ≠ 0, ∀ x ∈ G.wt d, χ x = 0)
    {ω : V} (hω : ∀ d : ℤ, ∀ x ∈ G.wt d, prod (𝕜 := K) 1 ω x = (d : K) • x)
    {J : Submodule K V} (hJ : ∀ a (n : ℤ), ∀ x ∈ J, prod (𝕜 := K) n a x ∈ J) (h : vac (𝕜 := K) ∉ J) :
    J ≤ rad χ :=
  le_rad_of_conformal hG hχ hω hJ h
```

If your algebra has no obvious grading, an operator with the commutation relations of $L_0$ defines one, if its eigenvectors with integral
eigenvalues span the algebra ([Conformal.EnergyOperators](../VertexAlgebraTools/Conformal/EnergyOperators.lean)). No conformal vector is needed.

When are two vertex algebras equal? If neither has null vectors, it is enough to compare the vacuum correlators of generators.

```lean
import VertexAlgebraTools.Correlators.Reconstruction

open VertexAlgebraTools VertexSuperAlgebra

/-- Vertex algebras without null vectors are determined by the vacuum correlators of generators. -/
example {R V W ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    [AddCommGroup W] [Module R W] [VertexAlgebra R W] {χ : V →ₗ[R] R} {ω : W →ₗ[R] R} {g : ι → V} {g' : ι → W}
    (h : SameCorrelators χ ω g g') (hχ : ∀ v, χ (T (𝕜 := R) v) = 0)
    (hg : vertexClosure R (Set.range g) = ⊤) (hg' : vertexClosure R (Set.range g') = ⊤)
    (h0 : ∀ x ∈ rad χ, x = 0) (h0' : ∀ y ∈ rad ω, y = 0) :
    ∃ e : VertexAlgEquiv R V W, ∀ i, e (g i) = g' i :=
  exists_equiv_of_cor h hχ hg hg' h0 h0'
```

For superalgebras the theorem is `exists_equiv_of_cor_of_homogeneous`: the generators are even or odd, with the same parity in both algebras.

## Correlators

Vacuum correlators are series in the region $|x_0|<|x_1|<\cdots$. In an algebra graded as above, the correlator of fields of the weights
$d_0,\dots,d_{n-1}$ is the expansion of a homogeneous polynomial of degree $\sum_id_i$ in the functions $1/(x_i-x_j)$
([Correlators.Rationality](../VertexAlgebraTools/Correlators/Rationality.lean)). To compute it, one takes a field out of a normally ordered product and lets its modes act on the
other fields. The identity `cor_insert` in [Correlators.Insertion](../VertexAlgebraTools/Correlators/Insertion.lean) does this for poles of every order, and
[Correlators.ModeInsertion](../VertexAlgebraTools/Correlators/ModeInsertion.lean) for derivatives of the field. The most familiar case is a current that acts on the other fields by charges
([Correlators.WardIdentities](../VertexAlgebraTools/Correlators/WardIdentities.lean)). For the charges $1$ and $-1$ it reads as follows. The hypothesis `KillsCreation` says that the
functional $\varepsilon$ vanishes on the images of the creation modes $J_{(-1)},J_{(-2)},\dots$; for the projection to the vacuum this holds for every
field of positive weight, if all weights are integers (`killsCreation_of_wt` in [Correlators.Rationality](../VertexAlgebraTools/Correlators/Rationality.lean)), and on `Voa D` for the generators
(`voaVacExp_gen` in [OperatorProducts.VacuumFunctional](../VertexAlgebraTools/OperatorProducts/VacuumFunctional.lean)) and for every field of positive weight, also a fractional one
(`voaVacExp_prod_of_mem_wtSpace` in [SimpleQuotients.FromOperatorProducts](../VertexAlgebraTools/SimpleQuotients/FromOperatorProducts.lean)). The map `lift 2` tells Lean that the two-point function does not depend on $x_0$.

```lean
import VertexAlgebraTools.Correlators.WardIdentities

open VertexAlgebraTools VertexSuperAlgebra Ser

/-- A current `J` and two fields `a`, `b` of the charges `1` and `-1`:
`⟨J(x₀) a(x₁) b(x₂)⟩ = (1/(x₀ - x₁) - 1/(x₀ - x₂)) ⟨a(x₁) b(x₂)⟩`. -/
example {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    {ε : V →ₗ[R] R} {J a b : V} (hε : KillsCreation ε J)
    (ha : ∀ k : ℕ, prod (𝕜 := R) k J a = if k = 0 then a else 0)
    (hb : ∀ k : ℕ, prod (𝕜 := R) k J b = if k = 0 then -b else 0) :
    cor ε ![J, a, b] (vac (𝕜 := R)) = (dInv 0 1 - dInv 0 2) * lift 2 (cor ε ![a, b] (vac (𝕜 := R))) := by
  have h := cor_cons_of_charges hε (b := ![a, b]) (q := ![1, -1])
    (Fin.forall_fin_two.mpr ⟨by simpa using ha 0, by simpa using hb 0⟩)
    (Fin.forall_fin_two.mpr ⟨fun k hk => (ha k).trans (ite_eq_right (by omega)),
      fun k hk => (hb k).trans (ite_eq_right (by omega))⟩)
  simpa [Fin.sum_univ_two, sub_eq_add_neg] using h
```

The two-point function of two fields, with poles of any order, is in the same file (`cor_two_fields`). On an algebra `Voa D` the projection to the
vacuum is called `voaVacExp` ([OperatorProducts.VacuumFunctional](../VertexAlgebraTools/OperatorProducts/VacuumFunctional.lean)). So for two generators
$\langle a(x_0)b(x_1)\rangle=\gamma_{ab}/(x_0-x_1)+\beta_{ab}/(x_0-x_1)^2$.

```lean
import VertexAlgebraTools.OperatorProducts.VacuumFunctional
import VertexAlgebraTools.Correlators.WardIdentities
import VertexAlgebraTools.OperatorProducts.EvenGenerators

open VertexAlgebraTools VertexSuperAlgebra LinearOPE Ser

/-- The two-point function of two generators of `Voa D`. -/
example {R G : Type*} [CommRing R] [Algebra ℚ R] {D : LinearOPE R G} [IsEven D] (h : IsLie D) (a b : G) :
    cor (voaVacExp h) ![Voa.gen D a, Voa.gen D b] (vac (𝕜 := R)) =
      const R 2 (D.simple a b) * dInv 0 1 + const R 2 (D.double a b) * dInv 0 1 ^ 2 := by
  have H := gen_hasOPE D
  -- the vacuum expectation value of a generator is zero
  have h1 : ∀ c, voaVacExp h (Voa.gen D c) = 0 := fun c =>
    (congrArg (voaVacExp h) (prod_vac_neg_one (𝕜 := R) (Voa.gen D c))).symm.trans (voaVacExp_gen h c 0 _)
  rw [cor_two_fields (Q := 2) (voaVacExp_gen h a) (voaVacExp_T h) fun k hk => H.ge_two a b k (by exact_mod_cast hk),
    Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, H.zero, H.one, map_add, map_smul, map_smul,
    voaVacExp_vac, map_linComb, linComb_eq_zero h1, zero_add, smul_eq_mul, smul_eq_mul, mul_one, mul_one, zero_add, pow_one]
```

For odd fields these theorems have a second form, whose name ends with "of_homogeneous". With `cor_two_fields_of_homogeneous` the example holds for generators of any parity.
The right side then has the factor $(-1)^{|a||b|}$, because the field at the point $x_0$ acts first.

## Modules and fields between them

How can one recognize an irreducible module? Let $V$ be graded with a conformal vector, and let the vectors $g_i$ of the weights $d_i$ generate it strongly:
the ordered words in the $g_i$ and their derivatives span $V$. The mode $`(g_i)_{(d_i-1)}`$ is the zero mode of $g_i$, and the modes $(g_i)_{(n)}$ with $n\ge d_i$
lower the energy. By a theorem that goes back to Zhu, [J. Amer. Math. Soc. 9 (1996) 237](https://doi.org/10.1090/S0894-0347-96-00182-8), an irreducible module is determined by the action of
the zero modes on its vectors of the lowest energy. It is enough to know it for the $g_i$ and for some of these vectors
([Modules.LowestSpaces](../VertexAlgebraTools/Modules/LowestSpaces.lean)). For one vector this is the highest weight:

```lean
import VertexAlgebraTools.Modules.LowestSpaces

open VertexAlgebraTools VertexSuperAlgebra VertexModule

/-- An irreducible module with a highest weight vector `v` is determined by the eigenvalues `w i` of the zero modes on `v`.
(The hypothesis `hh`, that `v` is an eigenvector of `L₀`, follows from the others.) -/
example {K V M M' ι : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexAlgebra K V]
    [AddCommGroup M] [Module K M] [VertexModule K V M] [AddCommGroup M'] [Module K M'] [VertexModule K V M']
    {G : WeightGrading K V} {g : ι → V} {d : ι → ℕ} (hg : IsStrongGenerators G g d) {ω : VirasoroElement K V}
    (hω : G.IsCompatible ω) (hM : IsIrreducible K V M) (hM' : IsIrreducible K V M') {v : M} {v' : M'} (hv : v ≠ 0)
    (hv' : v' ≠ 0) {h : K} {w : ι → K} (h₁ : ∀ i (n : ℤ), d i ≤ n → act (R := K) n (g i) v = 0)
    (h₁' : ∀ i (n : ℤ), d i ≤ n → act (R := K) n (g i) v' = 0) (h₂ : ∀ i, act (R := K) (d i - 1) (g i) v = w i • v)
    (h₂' : ∀ i, act (R := K) (d i - 1) (g i) v' = w i • v') (hh : act (R := K) 1 ω.omega v = h • v) :
    ∃ e : M ≃ₗ[K] M', IsHom K V (e : M →ₗ[K] M') ∧ e v = v' :=
  let ⟨e, he, h₃, _⟩ := existsUnique_isHom_of_families hg hω hM hM' (w := fun _ : Unit => v) (w' := fun _ => v')
    (fun i n hn _ => h₁ i n hn) (fun i n hn _ => h₁' i n hn)
    (fun i _ => ⟨Finsupp.single () (w i), by simpa using h₂ i, by simpa using h₂' i⟩)
    (.of_subsingleton () hv) (fun _ => hh) fun h₀ => hv' (congrFun h₀ ())
  ⟨e, he, h₃ ()⟩
```

Every vector $w$ of a module $M$ defines a field from the vacuum module to $M$, $\varphi_w(x)b=e^{xD}Y(b,-x)w$, where $D$ is a translation operator of $M$. The
commutators with the modes of $V$ and the normally ordered products are given by the vectors $a_{(j)}w$ ([Modules.FieldsFromVectors](../VertexAlgebraTools/Modules/FieldsFromVectors.lean)). For the currents
of a Lie algebra the fields that start from an induced module are given by their values on the inducing vectors
([WeylModules.PrimaryFields](../VertexAlgebraTools/WeylModules/PrimaryFields.lean)). The example of the fundamental representation of $\mathfrak{gl}_K$, with the equation of
Knizhnik and Zamolodchikov, is in [WeylModules.FundamentalFields](../VertexAlgebraTools/WeylModules/FundamentalFields.lean).

How can one construct a module? Fields on a space $M$ that are local with respect to each other generate a vertex algebra that acts on $M$, by a theorem of Li,
[arXiv:hep-th/9406185](https://arxiv.org/abs/hep-th/9406185). So $M$ is a module of $V$ as soon as the elements of $V$ are mapped to such fields and the products are respected
([Modules.LocalFields](../VertexAlgebraTools/Modules/LocalFields.lean)). Often one has less: a space $M$ and fields $\varphi(x)$ from $M$ to a module $P$ of $V$ that separate the vectors of $M$, for example a space of
functions of $x$ with values in $P$. Then $M$ is a module if for every generator $a$ there is a field $A(z)$ on $M$ with $(z-x)^N(a(z)\varphi(x)-\varphi(x)A(z))=0$
([Modules.ModulesFromOperators](../VertexAlgebraTools/Modules/ModulesFromOperators.lean)). Locality and all products follow from this condition.

Often one knows only some commutators of a field $O(x)$ between two modules, for example with the modes of the currents and with $L_{-1}$. If the operators act on tensor products by a coproduct
$b\mapsto b\otimes1+1\otimes b+\sum J\otimes J$, then the commutators with a product $O_1(x_1)\cdots O_n(x_n)$ have the same form, with potentials that are functions of the differences $x_i-x_j$, and the correlators satisfy linear equations.
[Modules.Insertions](../VertexAlgebraTools/Modules/Insertions.lean) contains this argument for any such operators. The equations for degenerate fields in the guides [4](DegenerateFields.md) and [9](MatrixSphere.md) are the examples.

If a product of two fields begins with the identity, $\varphi(x)\chi(x')=(x-x')^{-\mu}(1+\cdots)$, the fields in its expansion are defined in [Series.VacuumChannel](../VertexAlgebraTools/Series/VacuumChannel.lean), and their commutators are
calculated from those of $\varphi$ and $\chi$. Conversely, a product with a given expansion is constructed in [Series.KernelExpansions](../VertexAlgebraTools/Series/KernelExpansions.lean).

## Taking algebras apart, and putting them together

* *A free boson.* Let $J$ be a current of invertible level whose zero mode vanishes and whose positive modes are locally nilpotent. Then the algebra
  is the tensor product of the Heisenberg algebra of $J$ and of the commutant of $J$ ([FreeBosons.Decoupling](../VertexAlgebraTools/FreeBosons/Decoupling.lean)).
  Both conditions can be checked on generators ([FreeBosons.Nilpotency](../VertexAlgebraTools/FreeBosons/Nilpotency.lean)). That the generators of `Voa D` generate it, a hypothesis here and in the
  statement on correlators above, is in [OperatorProducts.Injectivity](../VertexAlgebraTools/OperatorProducts/Injectivity.lean).
* *Tensor products.* The homomorphisms from $U\otimes W$ are the pairs of homomorphisms with commuting images
  ([Constructions.TensorUniversalProperty](../VertexAlgebraTools/Constructions/TensorUniversalProperty.lean)). For a coproduct $\Delta$ there is a criterion of injectivity by leading terms
  ([Constructions.Coproducts](../VertexAlgebraTools/Constructions/Coproducts.lean)).
* *Generated subalgebras.* Give the fields of a family positive degrees, and let the degree of a normally ordered word be the sum of the degrees of its
  fields, without counting derivatives. If the singular products of any two fields are combinations of words of smaller degree than the two fields
  together, then the words span a subalgebra, if there are no odd vectors ([Basic.Words](../VertexAlgebraTools/Basic/Words.lean)). For positive conformal weights as degrees it is enough that
  these products are homogeneous combinations of words. If the products are known only up to some weight, or if some fields are odd, use
  [Basic.WeightedWords](../VertexAlgebraTools/Basic/WeightedWords.lean).

## A parameter

Many algebras come in families. If the structure constants in some basis are polynomials in a parameter, one may put
any element of any commutative $\mathbb Q$-algebra for it ([Constructions.Specialization](../VertexAlgebraTools/Constructions/Specialization.lean)). In the other direction, one may
know an algebra only for infinitely many values of the parameter, say for the natural numbers $L$, each time as a subalgebra of one fixed vertex algebra
that is filtered by the conformal weight. The families of vectors of this large algebra with a common bound for the weight, one vector for each $L$, are
again a vertex algebra, over the ring of functions of $L$ ([Constructions.BoundedSequences](../VertexAlgebraTools/Constructions/BoundedSequences.lean)). A polynomial is determined by its
values at these points. This is how `RectangularW` continues the algebras with $L$ matrix Miura factors to arbitrary parameters.

## Cohomology

* Let $A$ be a vertex superalgebra over a field with currents of $\mathfrak{gl}(M|L)$ of irrational level. Let $A$ be graded by conformal weights in
  $\frac12\mathbb N$ with finite-dimensional weight spaces, and let the charges be integers. Add currents of the opposite level and ghosts, as in
  [guide 7](BRST.md#what-the-relative-complex-computes). Then the BRST cohomology is, in the ghost number zero, the commutant of the currents in $A$. The cohomology relative to the zero modes vanishes in all other ghost numbers
  ([GeneralLinear.Reduction](../VertexAlgebraTools/GeneralLinear/Reduction.lean)).
* Let $Q$ be a differential on an algebra `Voa D` over a field, with a leading part that is linear in the generators. Generators that form pairs under
  this leading part can be eliminated. If all generators of a degree different from zero form pairs, the cohomology vanishes in all degrees except zero
  ([LeadingTerms.LinearComplexes](../VertexAlgebraTools/LeadingTerms/LinearComplexes.lean)).

## Sums over matrix indices

Fields with matrix indices lead to long sums such as $`\sum_{a,b}(A_{ab})_{(-1)}(x_b)_{(-2)}(y_a)_{(-1)}\mathbf1`$. If the operator products of the
generating fields have the form at the beginning of this page, an algorithm written in Lean brings such sums to a normal form, for index sets of every
size at the same time. That the value does not change is a theorem ([IndexCalculus.NormalForm](../VertexAlgebraTools/IndexCalculus/NormalForm.lean)), and there is a test that
proves that a formula vanishes ([IndexCalculus.ZeroCriterion](../VertexAlgebraTools/IndexCalculus/ZeroCriterion.lean)). The size enters only as a variable in the coefficients.

## Operators that commute with a Hamiltonian

This tool needs no vertex algebra. Let $W$ be any square matrix whose entries are polynomials in the $x_i$ and the $1/(x_i-x_j)$. At most one matrix of
normalized operators with the exponents $\lambda_1,\dots,\lambda_n$ commutes with $\sum_ie_i\partial_i^2-W$, if the numbers
$e_i$ are invertible ([DifferentialOperators.MatrixUniqueness](../VertexAlgebraTools/DifferentialOperators/MatrixUniqueness.lean)). Normalized means that only the monomials
$\prod_i\partial_i^{\lambda_i-s_i}$ with $s_i\in\mathbb N$ occur, and that the coefficient of such a monomial is a homogeneous polynomial of degree $\sum_is_i$ in the $1/(x_i-x_j)$, the identity matrix
for $s=0$. The exponents $\lambda_i$ are given numbers, and they can be arbitrary.

If the matrices act on a tensor product with one factor $\mathbb C^K$ for every point, $K\ge2$, operators of first order do the same: at most one normalized matrix commutes with
$\sum_ie_i\thinspace e_{ab}^{(i)}\partial_i+V^{ab}(x)$ for all $a\ne b$, where $e_{ab}^{(i)}$ are the matrix units at the point $x_i$ and $V^{ab}$ are any matrices of functions
([DifferentialOperators.FirstOrderUniqueness](../VertexAlgebraTools/DifferentialOperators/FirstOrderUniqueness.lean)). The kernel of an operator that commutes with $\sum_ie_i\partial_i^2-W$ is a function $G(x,x')$ that satisfies the
equation $H_xG=GH_{x'}$ ([DifferentialOperators.MatrixKernels](../VertexAlgebraTools/DifferentialOperators/MatrixKernels.lean)).
For two kinds of particles with even and odd spin states see `superTwoKindCalogero` and `eq_of_superTwoKindCharge` in [DifferentialOperators.TwoKinds](../VertexAlgebraTools/DifferentialOperators/TwoKinds.lean).

## Words, induced modules and hooks

Four directories contain statements from algebra and combinatorics that are useful without vertex algebras.

* *Do the ordered words in some generators span an algebra? Are they independent?* Give every generator a natural
  number as its cost, and let the cost of a word be the sum of the costs of its letters. If the commutator of any two
  generators is a combination of words that cost less than their product, the ordered words span
  ([LinearAlgebra.WordFiltration](../VertexAlgebraTools/LinearAlgebra/WordFiltration.lean)). A criterion for their
  independence is in [LinearAlgebra.WordIndependence](../VertexAlgebraTools/LinearAlgebra/WordIndependence.lean).
* *Is a map from an induced module injective?* The map $Y\otimes_BBv\to M$, $y\otimes x\mapsto yx$, is, if the annihilator
  of $v$ in $Y$ is generated by elements of $B$ ([Induction.OrbitCriterion](../VertexAlgebraTools/Induction/OrbitCriterion.lean)).
* *Stanley's hook formula* for reverse plane partitions
  ([PlanePartitions.HookSeries](../VertexAlgebraTools/PlanePartitions/HookSeries.lean)), by a bijection that keeps
  track of the sums over the diagonals
  ([PlanePartitions.HookCorrespondence](../VertexAlgebraTools/PlanePartitions/HookCorrespondence.lean)).
* *Counting quotients.* A square matrix with monomial entries and its transpose present two modules over
  $\mathbb F_q[x,y,z]$. They have the same number of quotients of dimension $n$ on which $x,y,z$ are nilpotent
  ([CommutingTriples.TripleTranspose](../VertexAlgebraTools/CommutingTriples/TripleTranspose.lean)).

## What an import brings along

How many files of the library does Lean read if you import one of them? The numbers count the file itself too.

| Module | Files |
| --- | --- |
| `VertexAlgebraTools.OperatorProducts.UniversalAlgebra` | 12 |
| `VertexAlgebraTools.OperatorProducts.Basis` | 15 |
| `VertexAlgebraTools.SimpleQuotients.FromOperatorProducts` | 43 |
| `VertexAlgebraTools.AffineAlgebras.LieAlgebras` | 45 |
| `VertexAlgebraTools.OperatorProducts.Copies` | 21 |
| `VertexAlgebraTools.LeadingTerms.FreeGeneration` | 30 |
| `VertexAlgebraTools.SimpleQuotients.Simplicity` | 21 |
| `VertexAlgebraTools.Conformal.EnergyOperators` | 17 |
| `VertexAlgebraTools.Correlators.Reconstruction` | 18 |
| `VertexAlgebraTools.Correlators.Rationality` | 27 |
| `VertexAlgebraTools.Correlators.Insertion` | 17 |
| `VertexAlgebraTools.Correlators.ModeInsertion` | 18 |
| `VertexAlgebraTools.Correlators.WardIdentities` | 28 |
| `VertexAlgebraTools.FreeBosons.Decoupling` | 29 |
| `VertexAlgebraTools.FreeBosons.Nilpotency` | 15 |
| `VertexAlgebraTools.Constructions.TensorUniversalProperty` | 15 |
| `VertexAlgebraTools.Constructions.Coproducts` | 14 |
| `VertexAlgebraTools.Basic.Words` | 8 |
| `VertexAlgebraTools.Basic.WeightedWords` | 9 |
| `VertexAlgebraTools.Constructions.Specialization` | 10 |
| `VertexAlgebraTools.Constructions.BoundedSequences` | 12 |
| `VertexAlgebraTools.GeneralLinear.Reduction` | 51 |
| `VertexAlgebraTools.LeadingTerms.LinearComplexes` | 31 |
| `VertexAlgebraTools.IndexCalculus.ZeroCriterion` | 11 |
| `VertexAlgebraTools.Modules.LowestSpaces` | 15 |
| `VertexAlgebraTools.Modules.FieldsFromVectors` | 31 |
| `VertexAlgebraTools.WeylModules.PrimaryFields` | 63 |
| `VertexAlgebraTools.Modules.Insertions` | 1 |
| `VertexAlgebraTools.Series.VacuumChannel` | 7 |
| `VertexAlgebraTools.DifferentialOperators.MatrixUniqueness` | 26 |
| `VertexAlgebraTools.DifferentialOperators.FirstOrderUniqueness` | 33 |

All files together are imported with `import VertexAlgebraTools`.

[Return to the library](../README.md)
