module

public import VertexAlgebraTools.Conformal.Cosets
public import VertexAlgebraTools.Conformal.EnergyOperators
public import VertexAlgebraTools.Conformal.EnergySteps
public import VertexAlgebraTools.Conformal.GradedCharacter
public import VertexAlgebraTools.Conformal.GradedInjection
public import VertexAlgebraTools.Conformal.GradedRelabel
public import VertexAlgebraTools.Conformal.Gradings
public import VertexAlgebraTools.Conformal.Modes
public import VertexAlgebraTools.Conformal.ScaledVectors
public import VertexAlgebraTools.Conformal.Weights

/-!
# Gradings, energy operators, conformal vectors

What is a grading of a vertex algebra by the conformal weight, when does an operator such as `L₀` define one, and when
does a commutant have a conformal vector? The base ring is a commutative `ℚ`-algebra.

**Definitions.** The definition of a vertex algebra contains neither a grading nor a conformal vector.

* `WeightGrading R V` (`Gradings`) is a grading of a vertex superalgebra `V` by integers: subspaces `wt n`, `n ∈ ℤ`,
  whose direct sum is `V`, such that the vacuum has the weight `0`, and `a₍ₙ₎b` has the weight `h + k - n - 1` if `a`
  and `b` have the weights `h` and `k`. It is not required that `wt n` contains the even and the odd parts of its
  elements.
* Properties of a grading: `WeightGrading.CFTType` (there are no negative weights, and the vacuum spans the space of
  weight `0`), `WeightGrading.FiniteType` (every `wt n` is finitely generated), `WeightGrading.IsCompatible` (a given
  conformal vector has the weight `2`, and its `L₀` acts on `wt n` by the number `n`).
* `IsEnergyOperator E` (`EnergyOperators`): the linear operator `E` satisfies
  `E(a₍ₙ₎b) = (Ea)₍ₙ₎b + a₍ₙ₎(Eb) - (n + 1) a₍ₙ₎b`, as `L₀` does. There need not be a conformal vector.
* The conformal vectors `VirasoroElement R V` and their modes `Lₙ` are in `Basic.ConformalVectors`. The class
  `ZGradedVA` in the same file is a grading by minus the weight; `WeightGrading.ofZGraded` turns it into a
  `WeightGrading`.

**Theorems.**

* `energyGrading` (`EnergyOperators`): if the eigenvectors of an energy operator with integral eigenvalues span the
  vertex superalgebra, the eigenspaces are a grading. `eigenGrading` is the case of a basis of
  eigenvectors whose eigenvalues are natural numbers, with criteria for the properties above, for example
  `eigenGrading_cftType`.
* `isEnergyOperator_prod_one` (`EnergyOperators`): in a vertex algebra `ω₍₁₎` is an energy operator if `ω₍₀₎ = T`, and
  in a vertex superalgebra as well if `ω` is even (`isEnergyOperator_prod_one_of_even`). It
  is enough to check `ω₍₀₎ = T` on a family whose words span the algebra (`stress_zero_eq_T` in
  `Constructions.GeneratedImages`, and `prod_zero_eq_smul_T_of_even` there for an even vector of a superalgebra). For
  superalgebras given by operator products see `zeroMode_eq_T` in `OperatorProducts.ProductWeights`.
* `gkoCosetVirasoro` (`Cosets`), the coset construction of Goddard, Kent and Olive: let `f : U → V` be a
  homomorphism of vertex superalgebras with conformal vectors `ω_U ∈ U` and `ω_V ∈ V`. If `ω_V - f(ω_U)` belongs to
  the commutant of `f(U)`, it is a conformal vector of this commutant, with the central charge `c_V - c_U`. This
  assumption has to be checked in each case. It is enough to look at the images of generators of `U`
  (`mem_commutantOfSubalgebra_iff` in `Constructions.GeneratedImages`), and there it is enough to know the products
  `ω₍ₙ₎x`, because commuting is symmetric (`super_prod_nonneg_symm` in `Basic.SuperLowPoles`). For `U = Voa D` see
  also `LinearOPE.mem_commutant_iff_lift` in `OperatorProducts.Commutants`, and for a current
  `commutantOfSubalgebra_heisenbergHom` in `FreeBosons.Decoupling`. For the diagonal currents `φ a ⊗ 1 + 1 ⊗ ψ a` in
  a tensor product see `LinearOPE.HasOPE.total` in `OperatorProducts.TensorProducts`.
* `WeightGrading.IsCompatible.mem_wt_iff` (`Weights`): if a conformal vector of a vertex superalgebra is compatible
  with a grading, the vectors of weight `n` are the solutions of `L₀v = nv`. So a homomorphism that maps the
  conformal vector to the conformal vector preserves the weights (`WeightGrading.IsCompatible.map_mem_wt`).
* `scaledVirasoro` (`ScaledVectors`): if a vector `P` of a vertex algebra has the operator products of a multiple `κω`
  of a conformal vector, and `κ` is invertible, then `κ⁻¹P` is a conformal vector. For an even vector `P` of a vertex
  superalgebra this is `superScaledVirasoro`.

Begin with `Gradings`. `Modes` is a tool: it contains the commutators of `ω₍₁₎` and `ω₍₂₎` with the modes of a vector
`b` for which `ω₍₀₎b = Tb` and `ω₍₁₎b = hb`.

**Characters.** `eigenCharacter_eq` (`GradedCharacter`): for a basis of eigenvectors with natural numbers as
eigenvalues the ranks of the eigenspaces are the numbers of basis vectors. In the next two statements every eigenvalue
belongs to finitely many basis vectors. `relabel_basis` (`GradedRelabel`): such a basis can be indexed by any other
set of labels that has the same finite number of labels of every degree. These numbers are the coefficients of
`weightSeries` in `Algebra.WeightSeries`. `injective_of_graded_images` (`GradedInjection`): over a field, a linear map
is injective if it maps a family of eigenvectors with the same eigenvalues as the basis to linearly independent
vectors. `EnergySteps`: products and commutators of operators that map `F_i` to `F_{i-n}` (`energyStep F n`).

**In other directories.** The conformal vector of a tensor product: `Constructions.SuperTensorInclusions`. The
Sugawara vector, the conformal vector of ghosts, and `ω + ∂h` for a current `h`: `AffineAlgebras`. Weights of algebras
that are given by operator products, half-integral weights included: `OperatorProducts.ConformalWeights`,
`SimpleQuotients.FromOperatorProducts`.

**Sources.** Energy operators are the Hamiltonian operators of A. De Sole and V. Kac, arXiv:math-ph/0511055v3,
section 1.6. That `ω₍₀₎ = T` can be checked on generators, and that `ω₍₁₎` is then an energy operator, is the lemma
in section 4.3.6 of M. Rosellen, arXiv:math/0607270. The coset construction: P. Goddard, A. Kent and D. Olive, Phys.
Lett. B 152 (1985) 88 and Commun. Math. Phys. 103 (1986) 105; for vertex operator algebras I. B. Frenkel and Y. Zhu,
Duke Math. J. 66 (1992) 123, Theorem 5.1. The source of `WeightGrading` is named in `Gradings`.
-/
