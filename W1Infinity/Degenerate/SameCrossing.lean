module

public import W1Infinity.Degenerate.FirstOrderGround
public import W1Infinity.Degenerate.RightStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transport through a boson of the line's own kind

The coefficient at degree minus one of the order one Miura composition
is the ground tensor times ε times the difference of the two powers.
This requires only a nonzero difference.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools Calogero ExponentialFields GeneratingFunctions W1Infinity.W1Inf W1Infinity.Fock
  VertexSuperAlgebra
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {e : Fin 3 → K} (hs : ∑ i, e i = 0)
  {c : K} (hz : c ≠ 0) (hc : centralCharge (e 0) (e 1) c = 1) (p : K) {j : Fin 3}

private theorem pole (i : ℤ) (hi : i ≤ -1) :
    fockMiura hs hz hc p j (i, 1) (fockVac hz hc p) =
      if i = -1 then (e (rot j 0) * e (rot j 1) * p) • fockVac hz hc p else 0 := by
  have h : fockMiura hs hz hc p j (i, 1) = (e (rot j 0) * e (rot j 1)) •
      modeJ (e 0) (e 1) c (FockSpace hz hc p) (-i-1) := by
    rw [fockMiura, miuraField_one, map_smul]
    rfl
  have hm : modeJ (e 0) (e 1) c (FockSpace hz hc p) (-i-1) (fockVac hz hc p) =
      if i = -1 then p • fockVac hz hc p else 0 := by
    rw [modeJ_fock]
    change momentumMode (FreeBosons.J (κ := c) (0 : Fin 1)) p (-i-1)
      (vac (𝕜 := K)) = if i = -1 then p • (vac (𝕜 := K) : FreeBosons K 1 c) else 0
    rw [momentumMode, LinearMap.add_apply]
    rw [prod_vac_nonneg _ _ (by omega), zero_add]
    split_ifs <;> first | rfl | omega
  rw [h, LinearMap.smul_apply, hm]
  split <;> simp only [smul_smul, smul_zero]

attribute [local instance] tensorModule

variable {M N : Type u} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {a t : K} [VertexModule K (W1Inf K (e 0) (e 1) a) M] [VertexModule K (W1Inf K (e 0) (e 1) a) N]

include hs in
/-- The remaining case of transport on the right, through a boson of the same kind. -/
theorem RightStep.through_same {v : M} {w : N} (h : RightStep (e 0) (e 1) a (e j) t v w)
    (hj : exponent e c j = 1) (h0 : e j ≠ 0) (hα : t - (e j)⁻¹ * c⁻¹ * p ≠ 0) :
    RightStep (e 0) (e 1) (a+c) (e j) (t-1)
      (v ⊗ₜ[K] fockVac hz hc p) (w ⊗ₜ[K] fockVac hz hc p) := by
  obtain ⟨φ, hφ, hO, hl, r, hr, he⟩ := h
  let B := fockMiura hs hz hc p j
  have hB : ∀ n, IsBoundedField fun i => B (i, n) := isBoundedField_fockMiura hs hz hc p
  have hi := isInsertion_composeRight hφ hB (inv_mul_cancel₀ h0)
    (fun i hi => by simp only [B, fockMiura_zero, ite_eq_right hi])
    (fun i s hs2 => act_miuraField_fock hs hz hc hj hs2 p _)
    hO (isInsertion_fockMiura hs hz hc p hj h0)
  have hC := isBoundedField_composeRight (e j) t 1 φ hφ B hB
  obtain ⟨hn, hg⟩ := composeRight_ground (e j) t hφ hB (x := fockVac hz hc p)
    (y := fockVac hz hc p) (β := e (rot j 0) * e (rot j 1) * p) hl
    (fun i hi => by unfold B; rw [fockMiura_zero, ite_eq_right (by omega), LinearMap.zero_apply])
    (fun i hi => by unfold B; rw [pole hs hz hc p i (by omega), ite_eq_right (by omega)])
    (by unfold B; rw [fockMiura_zero, ite_eq_left rfl]; rfl)
    (by unfold B; rw [pole hs hz hc p _ le_rfl, ite_eq_left rfl])
  have hne : e (rot j 0) * e (rot j 1) * p + e j * t ≠ 0 := by
    have heq : e (rot j 0) * e (rot j 1) = -c⁻¹ := by
      rw [exponent, neg_eq_iff_eq_neg] at hj
      rw [← mul_left_inj' hz, hj, neg_mul, inv_mul_cancel₀ hz]
    rw [heq, show -c⁻¹ * p + e j * t = e j * (t - (e j)⁻¹ * c⁻¹ * p) by field_simp; ring]
    exact mul_ne_zero h0 hα
  refine ⟨fun i => composeRight (e j) t 1 φ hφ B hB (i-1), ?_, isInsertion_right_reindex hi,
    fun i hi' => hn _ (by omega), _, mul_ne_zero hne hr, ?_⟩
  · intro x
    obtain ⟨m, hm⟩ := hC x
    exact ⟨m+1, fun i hi' => hm _ (by omega)⟩
  · dsimp only
    rw [zero_sub, hg, he, TensorProduct.smul_tmul', smul_smul, TensorProduct.smul_tmul']

end W1Infinity.Degenerate
