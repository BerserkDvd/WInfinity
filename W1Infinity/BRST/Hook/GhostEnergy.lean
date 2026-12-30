module

public import W1Infinity.BRST.Hook.Basic

/-!
# The energy of the ghosts in the BRST complex, and `Q² = 0`

The energy `L_gh` of the ghosts is the operator for which the ghosts `b` have the weight one and the ghosts `c` the
weight zero. On the complex `HookComplex p q Ψ` of the Drinfeld–Sokolov reduction it is diagonalizable with the
eigenvalues `0, 1, 2, …` (`hookGhosts_positive`). This is the assumption of the general theorems on the BRST operator in
`VertexAlgebraTools/BRST/Charge` and `VertexAlgebraTools/BRST/RelativeCohomology`. In particular the BRST operator is
nilpotent (`hookQ_sq`), and a vector of positive ghost number vanishes if all modes `b_a₍ₘ₎`, `m ≥ 0`, annihilate it
(`GhostFields.detect`).

*Proof.* The energy acts on the second factor of the tensor product of the matter algebra and of the ghosts, and there
the statement is `ghostFields_positive`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open VertexAlgebraTools

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-- The energy of the ghosts has the eigenvalues `0, 1, 2, …` on the BRST complex of the Drinfeld–Sokolov reduction. -/
theorem hookGhosts_positive : (hookGhosts p q Ψ).Positive := (VertexAlgebraTools.ghostFields_positive _).tensor

/-- **The BRST operator of the Drinfeld–Sokolov reduction is nilpotent.** -/
theorem hookQ_sq (x : HookComplex p q Ψ) : (hookMatter p q Ψ).Q ((hookMatter p q Ψ).Q x) = 0 :=
  (hookMatter p q Ψ).Q_sq (hookGhosts_positive p q Ψ) x

end W1Infinity.BRST.Hook
