module

public import VertexAlgebraTools.Conformal.Gradings

import VertexAlgebraTools.Conformal.EnergyOperators

/-!
# Conformal weights are eigenvalues of `L₀`

Let `V` be a vertex algebra over a commutative `ℚ`-algebra with a grading by conformal weight
(`VertexAlgebraTools.Conformal.Gradings`), and let `ω` be a conformal vector that is compatible with the grading.

* `WeightGrading.IsCompatible.mem_wt_iff`: the vectors of weight `n` are the vectors `v` with `L₀ v = n v`. So the
  conformal vector determines the grading.
* `WeightGrading.IsCompatible.map_mem_wt`: a homomorphism that maps the conformal vector to the conformal vector
  preserves the weights.

*Proof.* The spaces of fixed weight lie in the eigenspaces of `L₀` for the integers, and their sum is `V`. Over a
commutative `ℚ`-algebra the eigenspaces for different integers are independent, so the two families of submodules are
equal.
-/

public section

namespace VertexAlgebraTools

open VertexSuperAlgebra

variable {𝕜 V : Type*} [CommRing 𝕜] [Algebra ℚ 𝕜] [AddCommGroup V] [Module 𝕜 V] [VertexSuperAlgebra 𝕜 V]
  {G : WeightGrading 𝕜 V} {ω : VirasoroElement 𝕜 V}

/-- **The weight is the eigenvalue of `L₀`.** If a conformal vector is compatible with the grading, the vectors of
weight `n` are the vectors `v` with `L₀ v = n v`. -/
theorem _root_.VertexAlgebraTools.WeightGrading.IsCompatible.mem_wt_iff (hω : G.IsCompatible ω) {n : ℤ} {v : V} :
    v ∈ G.wt n ↔ prod (𝕜 := 𝕜) 1 ω.omega v = (n : 𝕜) • v := by
  have h : G.wt = fun n : ℤ => Module.End.eigenspace (prod (𝕜 := 𝕜) 1 ω.omega) (n : 𝕜) :=
    ((iSupIndep_eigenspace (f := prod (𝕜 := 𝕜) 1 ω.omega)).le_iff_eq_of_iSup_eq_top
      G.isInternal.submodule_iSup_eq_top).mp fun _ _ hv => Module.End.mem_eigenspace_iff.mpr (hω.mode_zero hv)
  rw [h, Module.End.mem_eigenspace_iff]

/-- A homomorphism that maps the conformal vector to the conformal vector preserves the weights. -/
theorem _root_.VertexAlgebraTools.WeightGrading.IsCompatible.map_mem_wt {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    [VertexSuperAlgebra 𝕜 W] {G' : WeightGrading 𝕜 W} {ω' : VirasoroElement 𝕜 W} (hω : G.IsCompatible ω)
    (hω' : G'.IsCompatible ω') {φ : V →ₗ[𝕜] W} (hφ : ∀ n a b, φ (prod (𝕜 := 𝕜) n a b) = prod (𝕜 := 𝕜) n (φ a) (φ b))
    (h : φ ω.omega = ω'.omega) {n : ℤ} {v : V} (hv : v ∈ G.wt n) : φ v ∈ G'.wt n := by
  rw [hω'.mem_wt_iff, ← h, ← hφ, hω.mem_wt_iff.mp hv, map_smul]

end VertexAlgebraTools
