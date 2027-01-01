module

public import W1Infinity.Degenerate.FockPairs
public import W1Infinity.Degenerate.WeightedCrossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Crossing a boson on which the line can also end

Fuse its two opposite exponentials with the crossing weights. On a
ground vector only the creation exponentials survive in the regular
part. Hence this crossing is normalized and has no negative terms
on the ground vector.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools FormalCalculus GeneratingFunctions W1Infinity.W1Inf W1Infinity.Fock VertexSuperAlgebra
  ExponentialFields

variable {K : Type*} [Field K] [Algebra ℚ K] {a b z : K}
  (hz : z ≠ 0) (hc : centralCharge a b z = 1) (p : K)

private theorem regular_ground (r : K) (i j : ℤ) :
    regularPart (fockFieldBack hz hc p r) (fockField hz hc p r) ((r * z⁻¹)^2 * z) (fockVac hz hc p) i j =
      creationExp (FreeBosons.J (κ := z) (0 : Fin 1)) (-(r * z⁻¹)) i
        (creationExp (FreeBosons.J (κ := z) (0 : Fin 1)) (r * z⁻¹) j (vac (𝕜 := K))) := by
  have e := regularPart_vertexOp (boson_isCurrent (ψ := z)) boson_zero boson_isNil (r * z⁻¹) i j
    (vac (𝕜 := K)) (S' := {0}) (annihilationExp_boson_vac _) (by
      intro m hm k hk
      obtain rfl := Finset.mem_singleton.mp hm
      rw [annihilationExp, annihilationExp, expSeq_zero, one_apply_eq_self]
      exact annihilationExp_boson_vac _ k hk)
  rw [Finset.sum_singleton, Finset.sum_singleton, add_zero, add_zero, annihilationExp, annihilationExp,
    expSeq_zero, expSeq_zero, one_apply_eq_self, one_apply_eq_self] at e
  exact e

private theorem regular_ground_zero (r : K) (i j : ℤ) (h : i < 0 ∨ j < 0) :
    regularPart (fockFieldBack hz hc p r) (fockField hz hc p r) ((r * z⁻¹)^2 * z)
      (fockVac hz hc p) i j = 0 := by
  rw [regular_ground]
  rcases h with hi | hj
  · rw [creationExp, expSeq_neg hi, LinearMap.zero_apply]; rfl
  · rw [creationExp, creationExp, expSeq_neg hj, LinearMap.zero_apply, map_zero]; rfl

/-- Normalized crossing through a boson of a different kind.
The two nonintegrality conditions are on the incoming and outgoing powers
relative to the spectator. -/
theorem exists_fock_crossing {ε t : K} (hε : ε ≠ 0) (hk : z * ε * (ε - sigma₃ a b * z) = 1)
    (h : ∀ n : ℤ, t - ε⁻¹ * z⁻¹ * p ≠ n)
    (h' : ∀ n : ℤ, t - ε⁻¹ * z⁻¹ * p + 1 - (ε⁻¹ * z⁻¹)^2 * z ≠ n) :
    ∃ D : ℤ → ℤ → Module.End K (FockSpace hz hc p),
      IsCrossing a b z ε ε⁻¹ t (t + 1 - (ε⁻¹ * z⁻¹)^2 * z) D ∧
      (∀ k < 0, ∀ d, D k d (fockVac hz hc p) = 0) ∧ D 0 0 (fockVac hz hc p) = fockVac hz hc p := by
  obtain ⟨W⟩ := CrossWeights.exists_of_nonintegral h h'
  have H := isVacuumChannel_fock hz hc p (ε := ε) rfl
  refine ⟨weightedCrossing H W, isCrossing_pair H W (isInsertion_fieldBack hz hc p hε hk)
    (isInsertion_fieldRight hz hc p hε hk) ?_ ?_ (inv_mul_cancel₀ hε), ?_, ?_⟩
  · field_simp
    ring
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hε) (inv_ne_zero hz))) hz
  · intro k hk' d
    rw [weightedCrossing_apply, antiSum]
    exact finsum_eq_zero_of_forall_eq_zero fun j => by
      rw [regular_ground_zero hz hc p _ _ _ (by omega), smul_zero]
  · rw [weightedCrossing_apply, antiSum, finsum_eq_single _ 0]
    · rw [CrossWeights.row, sub_zero, W.zero, one_smul, regular_ground, creationExp, creationExp,
        expSeq_zero, expSeq_zero, one_apply_eq_self, one_apply_eq_self]
      rfl
    · intro j hj
      rw [regular_ground_zero hz hc p _ _ _ (by omega), smul_zero]

end W1Infinity.Degenerate
