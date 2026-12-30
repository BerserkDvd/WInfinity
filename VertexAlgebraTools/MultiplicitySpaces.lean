module

public import VertexAlgebraTools.MultiplicitySpaces.CharacterTwist
public import VertexAlgebraTools.MultiplicitySpaces.DualFamilies
public import VertexAlgebraTools.MultiplicitySpaces.HomSpaceMaps
public import VertexAlgebraTools.MultiplicitySpaces.HomSpaces
public import VertexAlgebraTools.MultiplicitySpaces.HomTensor
public import VertexAlgebraTools.MultiplicitySpaces.HomTensorActions
public import VertexAlgebraTools.MultiplicitySpaces.HomTensorOne
public import VertexAlgebraTools.MultiplicitySpaces.IrreducibleWeylModules
public import VertexAlgebraTools.MultiplicitySpaces.LetterPairs
public import VertexAlgebraTools.MultiplicitySpaces.ModuleHoms
public import VertexAlgebraTools.MultiplicitySpaces.ModuleReduction
public import VertexAlgebraTools.MultiplicitySpaces.ModuleReductionCharacter
public import VertexAlgebraTools.MultiplicitySpaces.ModuleReductionComparison
public import VertexAlgebraTools.MultiplicitySpaces.ModuleReductionTheorem
public import VertexAlgebraTools.MultiplicitySpaces.RealizedModules
public import VertexAlgebraTools.MultiplicitySpaces.RepresentationLetters
public import VertexAlgebraTools.MultiplicitySpaces.SingularDecomposition
public import VertexAlgebraTools.MultiplicitySpaces.SquareZeroRealization
public import VertexAlgebraTools.MultiplicitySpaces.TensorMaps
public import VertexAlgebraTools.MultiplicitySpaces.WeylCoefficients
public import VertexAlgebraTools.MultiplicitySpaces.WeylCoefficientsMap

/-!
# Multiplicity spaces, and BRST reductions by gl(M|L) with coefficients

Let `N` be a module of the currents of `𝔤 = 𝔤𝔩(M|L)`, and let `σ` be a representation of `𝔤`. Which vectors of `N`
transform like `σ`, and which algebra acts on the space of these homomorphisms? The main theorem says that for
irrational level the BRST cohomology with coefficients in `N` is such a space.

**Definitions.** The scalars are a field that contains `ℚ`. See `Representations` for `σ : GlRep K p J`, and
`GeneralLinear` for the level `Ψ` and for `GeneralLinear.Graded`.

* `homSpace X N σ` (`HomSpaces`): the multiplicity space, that is, the homomorphisms from `σ` to a subspace `N` of a
  vertex superalgebra with currents `X`. They are the families `Φ_j`, `j ∈ J`, of vectors of `N` on which the zero
  modes of the currents act as on the basis of `σ`, and which the positive modes annihilate. The condition has no
  signs, also for odd `Φ`. `moduleHoms S X σ` (`ModuleHoms`) is the same for a module `S`.
* If `J` is finite, an even vertex algebra whose modes commute with the currents and preserve `N` acts on these spaces
  by its modes on every `Φ_j` (`homModule`, `moduleHomsAct`; these are definitions, not instances).
* `GlRep.weylModule` (`IrreducibleWeylModules`): `ρ.weylModule Ψ` is the Weyl module `V^Ψ_ρ` that is induced from `ρ`.
* `gaugeCoeffH X NA μ i` (`WeylCoefficients`): the BRST cohomology of `NA ⊗ V^{1-Ψ}_μ ⊗ ghosts` in the ghost number
  `i`, relative to `𝔤`, for a subspace `NA` as above and currents of the level `Ψ - 1`. `gaugeModuleH X₀ σ μ i`
  (`ModuleReduction`) is the version for a module with currents `X₀` and the sign operator `σ(v) = (-1)^{|v|} v`.

**Theorems** for irrational `Ψ`:

* `gaugeCoeffEquiv`, `subsingleton_gaugeCoeffH` (`WeylCoefficients`): let `NA` be stable under the currents and under
  the parity, in a graded vertex superalgebra, and let the Casimir operator be an integer on `μ`, for example because
  `μ` is irreducible. Let `μ` have a finite basis. The cohomology vanishes for `i ≠ 0`, and for `i = 0` it is
  `homSpace X NA μ.dual`, as a module over every even vertex algebra with a homomorphism to the commutant of the
  currents whose image preserves `NA` (`isHom_gaugeCoeffEquiv`).
* `gaugeModuleEquiv`, `subsingleton_gaugeModuleH` (`ModuleReductionTheorem`): the same for modules that are isomorphic
  to such a subspace, up to a shift of the zero modes by `t str(E)` (`RealizedModules`, `SquareZeroRealization`).
* `GlRep.weyl_singular`, `GlRep.IsIrreducible.eq_weylModule` (`IrreducibleWeylModules`): let `ρ` have a finite basis. In
  `V^Ψ_ρ` only the vectors of `ρ` are singular (annihilated by the positive modes). If `ρ` is irreducible, so is
  `V^Ψ_ρ`.
* `exists_singular_add` (`SingularDecomposition`): in a graded vertex superalgebra a stable subspace is the direct sum
  of its singular vectors and of the span of the vectors `X_a₍ₘ₎u`, `m < 0` (projection: `singularProj`).

For every level: let `σ₁`, `σ₂` be representations of `𝔤₁ = 𝔤𝔩(M₁|L₁)` and `𝔤₂ = 𝔤𝔩(M₂|L₂)` with finite bases. The
space for `σ₁ ⊗ σ₂`, `N₁ ⊗ N₂` and `𝔤₁ ⊕ 𝔤₂` is the tensor product of the two spaces, under a condition on the
parities (`homTensorEquiv` in `HomTensor`). If `𝔤₁` or `𝔤₂` is zero, see `HomTensorOne` and `HomTensorActions`.

Begin with `HomSpaces` and the header of `WeylCoefficients`. The same theorems hold with `GeneralLinear.Integrable` in
the place of a grading (`gaugeCoeffEquivOfIntegrable`, `gaugeModuleEquivOfIntegrable`,
`exists_singular_add_of_integrable`, in the same files). For other choices of `σ`, `N` and `μ` see `HomSpaceMaps`,
`WeylCoefficientsMap`, `ModuleReductionComparison` and `ModuleReductionCharacter`. `RepresentationLetters`,
`CharacterTwist`, `DualFamilies`, `TensorMaps` and `LetterPairs` are tools.

**In other directories.** Other Lie superalgebras: `BRST.Coefficients`. The theorem without coefficients:
`GeneralLinear.Reduction`. The universal property of Weyl modules: `WeylModules.UniversalProperty`. That `N` is a sum
of Weyl modules is not proved here.

**Sources.** Multiplicity spaces as modules over a coset: P. Goddard, A. Kent and D. Olive, Commun. Math. Phys. 103
(1986) 105; T. Arakawa, T. Creutzig and A. R. Linshaw, arXiv:1801.03822, §11; T. Creutzig and A. R. Linshaw,
arXiv:2005.10234, Theorem 4.11. Weyl modules in the BRST reduction: T. Creutzig and D. Gaiotto, arXiv:1708.00875, §7.2,
and for reductive Lie algebras T. Creutzig, A. R. Linshaw, S. Nakatsuka and R. Sato, arXiv:2203.01843, §3. Weyl modules
of Lie superalgebras at irrational level: T. Creutzig, V. Kovalchuk, A. R. Linshaw, A. Song and U. R. Suh,
arXiv:2604.20750, Proposition B.4.
-/
