module

public import W1Infinity.Boxes.Annihilators.Ideals
public import VertexAlgebraTools.Modules.Annihilators
public import W1Infinity.Yangian.Level.ZeroModes

import Mathlib.Tactic.Ring

/-!
# The zero modes of the box states

Let `ε₁`, `ε₂` be linearly independent over `ℚ`, and fix a level `ψ`. For a plane partition `π` and weights `ω` let
`Φ(π)` be the number by which the zero mode of the state of `π` (`boxState`) acts on a highest weight vector of level
`ψ` with the weights `ω` (`boxValue`). Let `J₀ = ω₀` be the charge.

* `boxValue_eq_zero_of_boxIdeal_le`: let `v ≠ 0` be a highest weight vector with the weights `ω` in a module on which
  the states of all plane partitions that contain the box `b` act by zero. Then `Φ(π) = 0` for all `π` that contain `b`.
* `exists_sum_boxValue`: **recursion.** There are numbers `a(π,b) ≠ 0`, which do not depend on `ω`, such that for all
  `π` and all numbers `t`

      ∑_b (h_b - t) a(π,b) Φ(π + b) = -(|π| + t J₀) Φ(π).

  The sum is over the boxes `b` that can be added to `π`.
* `exists_size_add_eq_zero`: let `T` be a plane partition and `e` a box. Suppose that `Φ(π + b) = 0` for all `π ≤ T` and
  all boxes `b ∉ T`, `b ≠ e`, that can be added to `π`. Then there is a `π ≤ T` with `Φ(π) ≠ 0` and `|π| + h_e J₀ = 0`.

*Proof.* The first statement is clear, because the zero mode of the state of `π` maps `v` to `Φ(π)v`.

For the recursion let `v_π` be the state of `π`. By `exists_yangianE_boxState` one has
`J₋₁v_π = e₀v_π = ∑_b a(π,b) v_{π+b}` and `L₋₁v_π = e₁v_π = ∑_b h_b a(π,b) v_{π+b}`. The zero modes of these two states
act on the highest weight vector by `J₀Φ(π)` and `-|π|Φ(π)` (`zeroMode_modeJ`, `zeroMode_modeL`). The recursion is the
second equation minus `t` times the first one.

For the third statement take a `π ≤ T` with `Φ(π) ≠ 0` and as many boxes as possible. There is one, because `Φ(∅) = 1`.
In the recursion with `t = h_e` all terms on the left side are zero: for `b = e` the factor `h_b - t` vanishes, for
`b ∈ T` one has `Φ(π + b) = 0` by the choice of `π`, and for the other boxes by assumption. So the right side is zero.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ : K} (hε : LinearIndependent ℚ ![ε₁, ε₂]) (ψ : K) (ω : ℕ → K)

/-- The eigenvalue of the zero mode of the state of `π` on a highest weight vector of level `ψ` with the weights `ω`. -/
def boxValue (π : PlanePartition) : K := zeroMode ε₁ ε₂ ψ ω (boxState hε ψ π)

/-- The empty plane partition gives the vacuum, whose value is one. -/
theorem boxValue_empty : boxValue hε ψ ω ∅ = 1 := by rw [boxValue, boxState_empty, zeroMode_vac]

variable {ψ ω} in
/-- Let `v ≠ 0` be a highest weight vector of a module on which the states of all plane partitions that contain the box
`b` act by zero. Then these states have the value zero for the weights of `v`. -/
theorem boxValue_eq_zero_of_boxIdeal_le {M : Type*} [AddCommGroup M] [Module K M]
    [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {v : M} (hv : IsHighestWeight ε₁ ε₂ ψ M ω v) (hv0 : v ≠ 0) {b : Box}
    (h : boxIdeal hε ψ b ≤ VertexModule.annihilator K (W1Inf K ε₁ ε₂ ψ) M) {π : PlanePartition} (hb : b ∈ π.boxes) :
    boxValue hε ψ ω π = 0 := by
  have h1 := VertexModule.mem_annihilator.mp (h ((boxState_mem_boxIdeal hε).mpr hb))
  exact zeroMode_eq_of_act hv hv0 (boxState_mem_wt hε ψ π) (by rw [h1, LinearMap.zero_apply, zero_smul])

attribute [local instance] VertexModule.adjoint

/-- **The recursion for the values of the box states**: with numbers `a(π,b) ≠ 0` that do not depend on the weights, and
for every `t`,

    ∑_b (h_b - t) a(π,b) Φ(π + b) = -(|π| + t J₀) Φ(π),

where the sum is over the boxes that can be added to `π`, and `J₀ = ω₀`. -/
theorem exists_sum_boxValue : ∃ a : PlanePartition → Box → K, (∀ π, ∀ b ∈ π.addable, a π b ≠ 0) ∧
    ∀ (ω : ℕ → K) (t : K) (π : PlanePartition),
      ∑ b ∈ π.addable, (boxWeight ε₁ ε₂ b - t) * a π b * boxValue hε ψ ω (π.insertBox b) =
        -((π.size + t * ω 0) * boxValue hε ψ ω π) := by
  obtain ⟨a, ha, hE⟩ := exists_yangianE_boxState hε ψ
  refine ⟨a, ha, fun ω t π => ?_⟩
  -- the values of `J₋₁v_π = e₀v_π` and `L₋₁v_π = e₁v_π`
  have h0 := zeroMode_modeJ (ψ := ψ) ω (boxState hε ψ π)
  have h1 := zeroMode_modeL (ψ := ψ) ω (boxState_mem_wt hε ψ π)
  have e0 : prod (𝕜 := K) (-1) (J ε₁ ε₂ ψ) (boxState hε ψ π) = yangianE ε₁ ε₂ ψ _ 0 (boxState hε ψ π) := rfl
  have e1 : prod (𝕜 := K) 0 (stress ε₁ ε₂ ψ) (boxState hε ψ π) = yangianE ε₁ ε₂ ψ _ 1 (boxState hε ψ π) := by
    rw [yangianE_one]
    rfl
  rw [e0, hE, map_sum] at h0
  rw [e1, hE, map_sum] at h1
  simp only [map_smul, smul_eq_mul, pow_zero, one_mul, pow_one] at h0 h1
  simp only [boxValue, sub_mul, Finset.sum_sub_distrib, mul_assoc t, ← Finset.mul_sum, h0, h1]
  ring

/-- **Maximal plane partitions with a value different from zero.** Let `T` be a plane partition and `e` a box. Suppose
that the values vanish for all plane partitions that arise from a plane partition `π ≤ T` by adding a box that does not
belong to `T`, except the box `e`. Then there is a `π ≤ T` with a value different from zero and `|π| + h_e J₀ = 0`,
where `J₀ = ω₀`. -/
theorem exists_size_add_eq_zero (T : PlanePartition) (e : Box) (h : ∀ π ≤ T, ∀ b, π.IsAddable b → b ∉ T.boxes → b ≠ e →
    boxValue hε ψ ω (π.insertBox b) = 0) :
    ∃ π ≤ T, boxValue hε ψ ω π ≠ 0 ∧ (π.size : K) + boxWeight ε₁ ε₂ e * ω 0 = 0 := by
  obtain ⟨a, -, ha⟩ := exists_sum_boxValue hε ψ
  -- a plane partition `π ≤ T` with a value different from zero and as many boxes as possible
  obtain ⟨π, ⟨hπ, hv⟩, hmax⟩ := (measure fun π : PlanePartition => T.size - π.size).wf.has_min
    {π | π ≤ T ∧ boxValue hε ψ ω π ≠ 0} ⟨∅, Finset.empty_subset _, by rw [boxValue_empty]; exact one_ne_zero⟩
  have h1 := ha ω (boxWeight ε₁ ε₂ e) π
  rw [Finset.sum_eq_zero fun b hb => ?_, eq_comm, neg_eq_zero] at h1
  · exact ⟨π, hπ, hv, (mul_eq_zero.mp h1).resolve_right hv⟩
  · rw [PlanePartition.mem_addable] at hb
    by_cases hbe : b = e
    · rw [hbe, sub_self, zero_mul, zero_mul]
    suffices boxValue hε ψ ω (π.insertBox b) = 0 by rw [this, mul_zero]
    by_cases hbT : b ∈ T.boxes
    · by_contra hv'
      have hle : π.insertBox b ≤ T := Finset.union_subset hπ (PlanePartition.cuboid_le_iff.mpr hbT)
      have h2 := hb.size_insertBox
      have h3 : (π.insertBox b).size ≤ T.size := Finset.card_le_card hle
      exact hmax _ ⟨hle, hv'⟩ (show T.size - _ < T.size - _ by omega)
    · exact h π hπ b hb hbT hbe

end W1Infinity
