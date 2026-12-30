module

public import VertexAlgebraTools.SimpleQuotients.ContravariantForms
public import VertexAlgebraTools.SimpleQuotients.FromOperatorProducts
public import VertexAlgebraTools.SimpleQuotients.NullVectors
public import VertexAlgebraTools.SimpleQuotients.Quotients
public import VertexAlgebraTools.SimpleQuotients.Simplicity

/-!
# Null vectors, ideals and simple quotients

What are the null vectors of a vertex algebra, how does one divide by them, and when is the quotient simple? All
algebras here are vertex algebras without odd vectors, over a commutative `ℚ`-algebra `R`.

**Definitions.** Null vectors belong to a linear functional `χ : V → R`, for example the vacuum expectation value.

* `rad χ` (`NullVectors`) is the space of the null vectors: `v ∈ rad χ` if `χ(b₍ₙ₎v) = 0` for all `b ∈ V` and `n ∈ ℤ`.
  If `χ(Tv) = 0` for all `v`, it is a two-sided ideal (`prod_mem_rad_left`, `prod_mem_rad_right`).
* `VertexIdeal R V` (`Quotients`) are the two-sided ideals. The quotient `VertexIdeal.Quotient` is a vertex algebra,
  and `VertexIdeal.quot` is the projection. `NullQuotient hχ` is the quotient by `rad χ`, where `hχ` is a proof of
  `χ(Tv) = 0`. This quotient has no null vectors (`nullQuotient_rad`).
* `NonnegWeights R V` (`Simplicity`): weights `0, 1/s, 2/s, …` on `V`, where only the multiples of the vacuum have the
  weight zero. A grading of CFT type (`WeightGrading.CFTType` in `Conformal.Gradings`) is the case `s = 1`.

**Theorems** (`Simplicity`). Let `V` be over a field of characteristic zero, with a grading of CFT type and `|0⟩ ≠ 0`.
Then there is a functional `χ` with `χ(|0⟩) = 1` that vanishes on the vectors of every weight `d ≠ 0`
(`exists_vacuumFunctional`). Take this `χ`. An ideal is here any subspace that is stable under all operators `a₍ₙ₎`.

* `nullQuotient_simple`: the quotient by the null vectors has no ideals except zero and itself. So `V` has a simple
  quotient (`exists_simple_quotient`).
* `le_rad_of_graded`: a graded ideal that does not contain the vacuum consists of null vectors. `le_rad_of_conformal`:
  the same holds for all ideals, if a vector `ω` is given such that `ω₍₁₎` acts on the vectors of weight `d` by the
  number `d`, as `L₀` does. Then there is only one simple quotient: an image `A ≠ 0` of `V` is simple if and only if
  the kernel is the space of the null vectors (`isSimpleVertexAlgebra_iff_of_le_rad`). The definition of a simple vertex
  algebra is `IsSimpleVertexAlgebra R V`.
* `NonnegWeights.nullQuotient_simple`, `NonnegWeights.isGreatest_rad` and others: the same for weights in units of
  `1/s`.

**Algebras given by operator products** (`FromOperatorProducts`). Let `D` be a list of operator products
(`OperatorProducts.Definition`) with the Jacobi identity (`h : IsLie D`), even generators and positive weights. Over a
field the quotient `SimpleVoa h` of `Voa D` by its null vectors is simple (`simpleVoa_simple`) and not zero
(`simpleVoa_vac_ne_zero`). If the weights are integers, `voaGrading` is the grading of `Voa D`. A subspace on which
the vacuum expectation value vanishes consists of null vectors, if it is stable under the modes `a₍ₘ₎`, `m ≥ 0`, of
the generators (`le_rad_of_nonneg_modes`). So singular vectors of positive weight are null.

Begin with `Quotients` and `Simplicity`. `NullVectors` also contains a tool for the comparison of two algebras
(`radGraph`). `ContravariantForms` is about bilinear forms with `B(v₍ₙ₎x, y) = B(x, v₍₂ₛ₋₂₋ₙ₎y)` (`HasAdjoint B v s`):
if the generators have this property and `B(|0⟩, y) = χ(y)`, null vectors are orthogonal to all vectors
(`form_eq_zero_of_mem_rad`).

**In other directories.** Quotients of superalgebras: `Constructions.SuperQuotients`. Algebras with the same
correlators, up to null vectors: `Correlators.Quotients`. The simple affine vertex algebra of a Lie algebra:
`AffineAlgebras.LieAlgebras`. The vacuum expectation value of `Voa D`: `OperatorProducts.VacuumFunctional`.
Irreducible modules: `Modules.Submodules`.

**Sources.** Division by the vectors whose correlators vanish: M. R. Gaberdiel and P. Goddard, arXiv:hep-th/9810019,
section 2. The radical of an invariant bilinear form: H. Li, J. Pure Appl. Algebra 96 (1994) 279; M. Roitman,
arXiv:math/0210432, Theorem 1 and Proposition 4. The largest proper graded ideal and the simple graded quotient:
C. Dong, H. Li and G. Mason, arXiv:math/0102127, end of section 4. Adjoint modes: I. B. Frenkel, Y.-Z. Huang and
J. Lepowsky, Mem. Amer. Math. Soc. 104, no. 494 (1993), sections 5.2 and 5.3.
-/
