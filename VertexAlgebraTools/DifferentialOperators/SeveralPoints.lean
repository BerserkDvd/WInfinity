module

public import VertexAlgebraTools.DifferentialOperators.FractionalPowers
public import VertexAlgebraTools.Series.RationalFunctions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pseudodifferential operators on ordered configurations

The operators in this file have coefficients that are functions of `n` distinct points `z₁, …, zₙ`: polynomials in the
coordinates and in the inverse differences `1/(zᵢ - zⱼ)`, over a commutative ring `𝕜` (`ConfigRing` in
`VertexAlgebraTools.Series.RationalFunctions`). If `𝕜` is a field, these are the rational functions that have poles only
where two points coincide. The configurations are called ordered because the points are numbered. The functions need not
be symmetric.

* `CommDerivFamily.configRing n 𝕜` is the family of the partial derivatives `∂/∂z₁, …, ∂/∂zₙ` on this ring.
* `MultivarPsiDO n 𝕜` is the space of the formal pseudodifferential operators `∑_α f_α ∂₁^α₁ ⋯ ∂ₙ^αₙ`, `α ∈ ℤⁿ`, whose
  coefficients `f_α` are such functions. Here `∂ᵢ` is the formal derivative, elsewhere denoted by `ξᵢ`. An example for
  `n = 2` is `∂₁∂₂ + c/(z₁ - z₂)²` with `c ∈ 𝕜`.
* `MultivarPsiTwisted n 𝕜 λ` is the space of the formal products `F (∂₁ ⋯ ∂ₙ)^λ` with an operator `F` and an arbitrary
  exponent `λ ∈ 𝕜`.

The file contains only these definitions. They are special cases of the general ones for commuting derivations of an
algebra. So if `𝕜` is a `ℚ`-algebra, the theorems about the composition of operators
(`VertexAlgebraTools.DifferentialOperators.Composition`), about formal products with powers of the derivatives
(`VertexAlgebraTools.DifferentialOperators.Conjugation`) and about powers of operators
(`VertexAlgebraTools.DifferentialOperators.FractionalPowers`) apply.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


namespace CommDerivFamily

/-- The partial derivatives `∂/∂z₁, …, ∂/∂zₙ`, as a family of commuting derivations of the ring `ConfigRing n 𝕜` of
functions of `n` distinct points `z₁, …, zₙ`. The base ring `𝕜` can be any commutative ring. -/
def configRing (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] : CommDerivFamily 𝕜 n (ConfigRing n 𝕜) where
  deriv := ConfigRing.pderiv
  comm := ConfigRing.pderiv_comm

end CommDerivFamily

/-- The space of the formal pseudodifferential operators `∑_α f_α ∂₁^α₁ ⋯ ∂ₙ^αₙ`, `α ∈ ℤⁿ`, whose coefficients `f_α` are
functions of `n` distinct points `z₁, …, zₙ`: polynomials in the coordinates and in the inverse differences
`1/(zᵢ - zⱼ)`, over a commutative ring `𝕜` (`ConfigRing`). -/
abbrev MultivarPsiDO (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] :=
  PsiDS (CommDerivFamily.configRing n 𝕜)

/-- The space of the formal products `F (∂₁ ⋯ ∂ₙ)^λ` of an operator `F` whose coefficients are functions of `n` distinct
points (`MultivarPsiDO`) and a power of `∂₁ ⋯ ∂ₙ`. The exponent `λ` is a fixed element of the commutative ring `𝕜`. -/
abbrev MultivarPsiTwisted (n : ℕ) (𝕜 : Type*) [CommRing 𝕜] (lam : 𝕜) :=
  PsiDS.PsiDSTwisted (CommDerivFamily.configRing n 𝕜) lam

end VertexAlgebraTools
