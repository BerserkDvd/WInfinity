module

public import W1Infinity.Yangian.Shifted.Family
public import W1Infinity.Yangian.Shifted.SerreSequence

/-!
# The images of the modes `t₀,ₘ` commute

The images `vertical m` of the modes `t₀,ₘ` of the algebra of M2 branes in the affine Yangian are `ψ₁` and
`-(1/m!) ad_{f₁}^m f₀`. They commute: `ψ₁` is central, and for the others the Serre relations of the `f_j` suffice
(`W1Infinity.Yangian.Shifted.IsSerre.adIter_comm`). The same statement for the shifted sequence `e₁, e₂, …` says that
`[e₂, e₁]` commutes with all `ad_{e₂}^m e₁`; up to the factor `(-1)^{m+1}/m!` these elements are the images of the
modes `t_{m+1,0}` (`W1Infinity.Yangian.Shifted.m2Mode_horizontal`).

## Main statements

* `vertical_comm_all`: `[vertical m, vertical n] = 0` for all `m, n`.
* `e_one_lie_adIter`, `energy_lie_adIter`: `[e₁, ad_{e₂}^m e₁] = 0` and `[[e₂, e₁], ad_{e₂}^m e₁] = 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] (σ₂ σ₃ : R)

/-- **The images of the modes `t₀,ₘ` commute.** -/
theorem vertical_comm_all (m n : ℕ) : ⁅vertical σ₂ σ₃ m, vertical σ₂ σ₃ n⁆ = 0 := by
  have hψ : ∀ x, ⁅x, psi σ₂ σ₃ 1⁆ = 0 := fun x => by rw [← lie_skew, psi_central (by norm_num), neg_zero]
  cases m with
  | zero => exact psi_central (by norm_num) _
  | succ m =>
    cases n with
    | zero => exact hψ _
    | succ n =>
      rw [vertical, vertical, vert, vert, neg_lie, lie_neg, smul_lie, lie_smul, (isSerre_f σ₂ σ₃).adIter_comm m n]
      simp

/-- `[e₁, ad_{e₂}^m e₁] = 0`, from the Serre relations of `e₁, e₂, …`. -/
theorem e_one_lie_adIter (m : ℕ) : ⁅e σ₂ σ₃ 1, adIter (e σ₂ σ₃ 2) m (e σ₂ σ₃ 1)⁆ = 0 :=
  (isSerre_e σ₂ σ₃).shift.lie_adIter m

/-- `[[e₂, e₁], ad_{e₂}^m e₁] = 0`, from the Serre relations of `e₁, e₂, …`. -/
theorem energy_lie_adIter (m : ℕ) : ⁅energy σ₂ σ₃, adIter (e σ₂ σ₃ 2) m (e σ₂ σ₃ 1)⁆ = 0 :=
  (isSerre_e σ₂ σ₃).shift.adIter_comm 1 m

end W1Infinity.Yangian.Shifted
