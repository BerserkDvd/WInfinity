module

public import RectangularW.Reduction.Basic

/-!
# The energy of the ghosts in the BRST complex, and `Q² = 0`

The energy `L_gh` of the ghosts is the operator for which the ghosts `b` have the weight one and the ghosts `c` the
weight zero. On the complex `RectComplex p L Ψ` of the Drinfeld–Sokolov reduction it is diagonalizable with the
eigenvalues `0, 1, 2, …` (`rectGhosts_positive`). This is the assumption of the general theorems on the BRST operator in
`VertexAlgebraTools.BRST.Charge` and `VertexAlgebraTools.BRST.RelativeCohomology`. In particular the BRST operator is
nilpotent (`rectQ_sq`), and a vector of positive ghost number vanishes if all modes `b_a₍ₘ₎`, `m ≥ 0`, annihilate it
(`GhostFields.detect`). Here `𝕜` is a field that contains `ℚ`, and `Ψ` is arbitrary.

*Proof.* The energy acts on the second factor of the tensor product of the matter algebra and of the ghosts, and there
the statement is `ghostFields_positive`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools

variable {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*} [Field 𝕜] [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- The energy of the ghosts has the eigenvalues `0, 1, 2, …` on the BRST complex of the Drinfeld–Sokolov reduction. -/
theorem rectGhosts_positive : (rectGhosts p L Ψ).Positive := (VertexAlgebraTools.ghostFields_positive _).tensor

/-- **The BRST operator of the Drinfeld–Sokolov reduction is nilpotent.** -/
theorem rectQ_sq (x : RectComplex p L Ψ) : (rectMatter p L Ψ).Q ((rectMatter p L Ψ).Q x) = 0 :=
  (rectMatter p L Ψ).Q_sq (rectGhosts_positive p L Ψ) x

end RectangularW.Reduction
