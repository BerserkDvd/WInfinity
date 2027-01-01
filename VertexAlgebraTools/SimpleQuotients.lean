module

public import VertexAlgebraTools.SimpleQuotients.ContravariantForms
public import VertexAlgebraTools.SimpleQuotients.FromOperatorProducts
public import VertexAlgebraTools.SimpleQuotients.Kernels
public import VertexAlgebraTools.SimpleQuotients.NullVectors
public import VertexAlgebraTools.SimpleQuotients.Quotients
public import VertexAlgebraTools.SimpleQuotients.Simplicity

/-!
# Null vectors, ideals and simple quotients

What are the null vectors of a vertex algebra, how does one divide by them, and when is the quotient simple? The
algebras here are vertex superalgebras over a commutative `ℚ`-algebra `R`; vertex algebras without odd vectors are a
special case, for which the conditions on the parity below hold automatically.

**Definitions.** Null vectors belong to a linear functional `χ : V → R`, for example the vacuum expectation value.

* `rad χ` (`NullVectors`) is the space of the null vectors: `v ∈ rad χ` if `χ(b₍ₙ₎v) = 0` for all `b ∈ V` and `n ∈ ℤ`.
  If `χ(Tv) = 0` for all `v`, and if `χ` vanishes on the odd vectors (`IsEvenFunctional χ` in `Basic.EvenAlgebras`),
  it is a two-sided ideal (`prod_mem_rad_left`, `prod_mem_rad_right`).
* `VertexIdeal R V` (`Quotients`) are the two-sided ideals that contain the even and the odd part of their elements. The
  quotient `VertexIdeal.Quotient` is a vertex superalgebra, and a vertex algebra if `V` is one. `VertexIdeal.quot` is
  the projection. `NullQuotient hχ` is the quotient by `rad χ`, where `hχ` is a proof of `χ(Tv) = 0`. This quotient has
  no null vectors (`nullQuotient_rad`).
* `VertexIdeal.ker f` (`Kernels`) is the kernel of a homomorphism `f : V → W`, as an ideal. The quotient by it is
  isomorphic to the image of `f` (`VertexIdeal.quotKerEquivRange`), and to `W` if `f` is surjective
  (`VertexIdeal.quotKerEquivOfSurjective`). The image is given by a vertex subalgebra `S` of `W` and a proof that its
  space is the image; for `S = f.rangeSubva` (`Conformal.Cosets`) this proof is `rfl`.
* `NonnegWeights R V` (`Simplicity`): weights `0, 1/s, 2/s, …` on `V`, where only the multiples of the vacuum have the
  weight zero. A grading of CFT type (`WeightGrading.CFTType` in `Conformal.Gradings`) is the case `s = 1`.

**Theorems** (`Simplicity`). Let `V` be over a field of characteristic zero, with a grading of CFT type and `|0⟩ ≠ 0`.
Then there is a functional `χ` with `χ(|0⟩) = 1` that vanishes on the vectors of every weight `d ≠ 0`
(`exists_vacuumFunctional`). It vanishes on the odd vectors (`NonnegWeights.isEvenFunctional`). Take this `χ`. An ideal
is here any subspace that is stable under all operators `a₍ₙ₎`.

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
(`OperatorProducts.Definition`) with the Jacobi identity (`h : IsLie D`) and positive weights, for example of free
fermions. Over a field the quotient `SimpleVoa h` of `Voa D` by its null vectors is simple (`simpleVoa_simple`) and
not zero (`simpleVoa_vac_ne_zero`). If the weights are integers, `voaGrading` is the grading of `Voa D`. It is
compatible with a conformal vector `ω`, if `ω₍₁₎` multiplies the generators by their weights
(`voaGrading_isCompatible`). A subspace on which the vacuum expectation value vanishes consists of null vectors, if it
is stable under the modes `a₍ₘ₎`, `m ≥ 0`, of the generators (`le_rad_of_nonneg_modes`). So singular vectors of
positive weight are null. If the simple poles do not contain the vacuum, as for currents, a vector with the vacuum
expectation value zero is null, if the modes `a₍ₘ₎`, `m ≥ 1`, of the generators annihilate it
(`mem_rad_of_positive_modes`). The vacuum expectation value vanishes on the images of the creation modes of every
field of positive weight (`voaVacExp_prod_of_mem_wtSpace`), so the Ward identities in `Correlators` apply to all these
fields.

Begin with `Quotients` and `Simplicity`. `NullVectors` also contains a tool for the comparison of two algebras
(`radGraph`). `ContravariantForms`, for algebras without odd vectors, is about bilinear forms with
`B(v₍ₙ₎x, y) = B(x, v₍₂ₛ₋₂₋ₙ₎y)` (`HasAdjoint B v s`): if the generators have this property and `B(|0⟩, y) = χ(y)`, null
vectors are orthogonal to all vectors (`form_eq_zero_of_mem_rad`).

**In other directories.** Quotients of a superalgebra on which a differential acts, for the BRST cohomology:
`Constructions.SuperQuotients`. Algebras with the same correlators, up to null vectors: `Correlators.Quotients`. The
simple affine vertex algebra of a Lie algebra or superalgebra: `AffineAlgebras`. The vacuum expectation value of
`Voa D`: `OperatorProducts.VacuumFunctional`. The conformal vector of a quotient is the image of that of the algebra
(`virasoroOfSurjective` in `AffineAlgebras.ShiftedConformalVectors`). Irreducible modules: `Modules.Submodules`.

**Sources.** Division by the vectors whose correlators vanish: M. R. Gaberdiel and P. Goddard, arXiv:hep-th/9810019,
section 2. The radical of an invariant bilinear form: H. Li, J. Pure Appl. Algebra 96 (1994) 279; M. Roitman,
arXiv:math/0210432, Theorem 1 and Proposition 4. Ideals as kernels, over any commutative ring: G. Mason,
arXiv:1707.00328, section 5.1. The largest proper graded ideal and the simple graded quotient: C. Dong, H. Li and G.
Mason, arXiv:math/0102127, end of section 4. Adjoint modes: I. B. Frenkel, Y.-Z. Huang and J. Lepowsky, Mem. Amer.
Math. Soc. 104, no. 494 (1993), sections 5.2 and 5.3.
-/
