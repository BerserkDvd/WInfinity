module

public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs
public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis
public import VertexAlgebraTools.OperatorProducts.BaseChange
public import VertexAlgebraTools.OperatorProducts.Basis
public import VertexAlgebraTools.OperatorProducts.CharacterProjection
public import VertexAlgebraTools.OperatorProducts.Commutants
public import VertexAlgebraTools.OperatorProducts.CommutingCurrents
public import VertexAlgebraTools.OperatorProducts.ConformalWeights
public import VertexAlgebraTools.OperatorProducts.Copies
public import VertexAlgebraTools.OperatorProducts.Definition
public import VertexAlgebraTools.OperatorProducts.EvenAffineGl
public import VertexAlgebraTools.OperatorProducts.EvenGenerators
public import VertexAlgebraTools.OperatorProducts.Injectivity
public import VertexAlgebraTools.OperatorProducts.JacobiCriterion
public import VertexAlgebraTools.OperatorProducts.Limits
public import VertexAlgebraTools.OperatorProducts.ProductWeights
public import VertexAlgebraTools.OperatorProducts.SignedAffineGl
public import VertexAlgebraTools.OperatorProducts.Straightening
public import VertexAlgebraTools.OperatorProducts.TensorEvaluations
public import VertexAlgebraTools.OperatorProducts.TensorProducts
public import VertexAlgebraTools.OperatorProducts.TensorZeroModes
public import VertexAlgebraTools.OperatorProducts.Unions
public import VertexAlgebraTools.OperatorProducts.UniversalAlgebra
public import VertexAlgebraTools.OperatorProducts.VacuumFunctional
public import VertexAlgebraTools.OperatorProducts.WordLengths

/-!
# The vertex algebra of a list of linear operator products

Which vertex superalgebra has generators `a`, `b`, … with given operator products, what is a basis of it, and which
homomorphisms start from it? The singular terms have to be linear in the generators:
`a(z)b(w) ~ (∑_c f_ab^c c(w) + γ_ab)/(z - w) + β_ab/(z - w)²`, where `f`, `γ`, `β` are numbers. Examples are currents,
symplectic bosons, free fermions and ghosts, but not the Virasoro algebra, which has a pole of order four. It can be
treated as a subalgebra of the algebra of one current `J`: see `exists_shifted` for the vector `JJ/(2k) + a ∂J`
(`AffineAlgebras.ShiftedConformalVectors`), and `LeadingTerms.FreeGeneration` for the basis of the subalgebra.

* `LinearOPE R G` (`Definition`): such a list `D`, for a set `G` of generators, finite or infinite, over a commutative
  ring `R`. It consists of the parities `par` and of the numbers `f` (`lin`), `γ` (`simple`) and `β` (`double`). The
  three conditions `lin_par`, `simple_par` and `double_par` say that the products respect the parities: a generator `c`
  in the simple pole of `a(z)b(w)` has the parity `|a| + |b|`, and `γ_ab`, `β_ab` vanish if `a` and `b` have different
  parities.
* `Voa D` (`UniversalAlgebra`): the vertex superalgebra of `D`, a vertex algebra if all generators are even
  (`IsEven D`, `EvenGenerators`). From here on `R` is a commutative `ℚ`-algebra. The generator `a` is the vector
  `Voa.gen D a`. Its modes `a₍ₘ₎`, where `a(z) = ∑ₘ a₍ₘ₎ z^{-m-1}`, are the operators `Voa.op D a m`. Those with
  `m < 0` are the creation operators, and those with `m ≥ 0` annihilate the vacuum.
* `HasOPE D φ` (`UniversalAlgebra`): the vectors `φ a` in some vertex superalgebra have the operator products `D`.
* `IsLie D` (`Basis`): `D` satisfies skew-symmetry and the Jacobi identity. Without them `Voa D` can be zero.
* `glOPE p α β` and `pairOPE R q` (`AffineGlAndPairs`): the currents of `𝔤𝔩(I)`, for indices of the parities `p`, with
  the form `α str(xy) + β str(x) str(y)`; and pairs `x_j = inl j`, `y_j = inr j` with `x_i(z)y_j(w) ~ δ_ij/(z - w)`,
  symplectic bosons for even `j`, fermions for odd `j`. The algebras are `AffineGl p α β` and `FreePairs R q`.
  For even indices `EvenAffineGl` contains the formulas without signs (`linComb_evenGlOPE`, `evenGlOPE_double`). For
  even and odd indices `SignedAffineGl` treats the currents `(-1)^{|b|} E_ab` (`signedCurrent`), for which products of
  matrices have no signs; one sign of three indices occurs in their operator products (`triSign`). The current of a
  constant matrix `x` is `glCurrent φ x`, with the supertrace `supertrace p x` in the double pole.
  `heisOPE κ` (`CommutingCurrents`): currents with `h_j(z)h_j(w) ~ κ_j/(z - w)²`, for any levels `κ_j`.

**Theorems, by file.**
* `UniversalAlgebra`: vectors with `HasOPE D φ` define a homomorphism from `Voa D` (`HasOPE.lift`), and only one
  (`Voa.hom_ext`). `Basis`: if `IsLie D`, the ordered words in the creation operators, without repeated odd letters,
  are a basis (`basis`).
* `JacobiCriterion`: `IsLie D` holds if vectors with the operator products `D` exist that are linearly independent
  together with the vacuum (`HasOPE.isLie`). It holds for `glOPE` and `pairOPE`
  (`AffineGlAndPairsBasis`), and for `heisOPE` (`heisOPE_isLie` in `CommutingCurrents`).
* `Injectivity`: the words in the vectors `Voa.gen D a` and their derivatives span `Voa D` (`allWords_voaGen`), so these
  vectors generate it (`vertexClosure_voaGen`). Many theorems of other directories have one of these hypotheses. For
  lists with `IsLie`: a homomorphism that maps the generators to different generators is injective
  (`injective_of_gen`). A criterion for an arbitrary target is `injective_of_oddNodup_words`, for even generators
  `injective_of_words`.
* `VacuumFunctional`: if `IsLie D`, exactly one functional is one on the vacuum and zero on the image of the creation
  operators (`voaVacExp`).
* `ConformalWeights`, `ProductWeights`: weights `wt a` of the generators in units of `1/scale` (`Weight D`). The
  product `x₍ₙ₎y` has the weight `a + b - (n + 1) scale` for `x`, `y` of the weights `a`, `b`
  (`Weight.prod_mem_wtSpace`). The weight spaces are finitely generated, if there are finitely many generators, their
  weights are positive, and `scale > 0` (`Weight.finite_wtSpace`). `ProductWeights` also contains the criterion that a
  vector `ω` acts as a conformal vector: `ω₍₀₎ = T` and `ω₍₁₎ = L₀` can be checked on the generators (`zeroMode_eq_T`,
  and `two_oneMode_eq_energy` for weights in units of `1/2`). For integral weights see `voaGrading_isCompatible` in
  `SimpleQuotients.FromOperatorProducts`.
* `TensorProducts`: the algebra of the union `D₁.sum D₂` of two lists is the tensor product (`tensorEquiv`).
  `Unions`: the union satisfies `IsLie`, if both lists do. `Copies`: several copies of one list.
* `WordLengths`: if no operator product contains a generator, as for free fields, then the operators `a₍ₘ₎`, `m ≥ 0`,
  lower the number of letters of a word by one, so they are locally nilpotent (`exists_pow_op_eq_zero`).
* `BaseChange`, `Limits`: a homomorphism of base rings gives a map between the algebras of a list (`IsBaseChangeOf`,
  `Voa.baseChange`). Vectors over `R` that are linearly independent at a special value of a parameter are so at
  the generic value (`linearIndependent_baseChange`).
* `Commutants`: the commutant of homogeneous vectors (`commutant`), and `VGl p Ψ`, the algebra `AffineGl p α β` with
  `α = Ψ - sdim p` and `β = 1`, where `sdim p` is the superdimension (`Algebra.IndexSigns`).

Begin with `UniversalAlgebra` and `Basis`. Tools for proofs are `Straightening`, `CharacterProjection` (a projection
along a subalgebra with a character), `TensorEvaluations` and `TensorZeroModes` (tensors that modes annihilate).

**In other directories.** Simple quotients: `SimpleQuotients.FromOperatorProducts`. The correlators of fields with
given operator products: `Correlators.FromOperatorProducts`. The affine algebra of a Lie algebra of Mathlib:
`AffineAlgebras.LieAlgebras`; of a Lie superalgebra: `AffineAlgebras.AffineSuperalgebras`. Currents with free pairs:
`FreePairs.WithBosons`. Freely generated subalgebras: `LeadingTerms.FreeGeneration`. Products of composite fields:
`IndexCalculus`. Modules: `WeylModules`.

**Sources.** The enveloping vertex algebra of a vertex Lie algebra (Lie conformal algebra): Primc,
arXiv:math/9901095, Theorem 5.3, and Dong, Li and Mason, arXiv:math/0102127, Theorem 4.8; its universal property:
Theorem 5.5 of Primc. The basis of ordered words: De Sole and Kac, arXiv:math-ph/0511055, Proposition 1.20, and
arXiv:math-ph/0312042, Example 3.12. Tensor products over commutative rings: Mason, arXiv:1707.00328, Theorem 6.19.
Commutants: Frenkel and Zhu, Duke Math. J. 66 (1992), 123, after Goddard, Kent and Olive, Phys. Lett. B 152 (1985), 88.
-/
