module

public import W1Infinity.FormalCalculus.CrossWeights
public import VertexAlgebraTools.Series.TwoPoints
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Second derivatives under the crossing weights

Sum the difference identity for the regularized pair against the
discrete antiderivative. On each diagonal only three consecutive
weights remain. Two applications of their recurrence suffice.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.FormalCalculus.CrossWeights

open VertexAlgebraTools FormalCalculus

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem coefficient (μ U v a g₀ g₁ g₂ g₃ w₀ w₁ w₂ : K)
    (d₀ : g₀ - g₃ = w₀) (d₂ : g₂ - g₁ = w₂)
    (h₀ : μ * g₀ = (a + μ) * w₀) (h₁ : μ * g₁ = (a + μ + 1) * w₁)
    (e₀ : (a + 1) * w₁ = (a + μ) * w₀) (e₁ : (a + 2) * w₂ = (a + μ + 1) * w₁) :
    g₀ * (U * (U + 1)) - g₂ * ((v - 1) * v) -
      (g₃ * (U * (U + 1)) - g₁ * ((v - 1) * v)) -
      (g₀ * (2 * μ * (U + 1)) + g₁ * (2 * μ * v)) =
    (U - (a + μ)) * (U + 1 - (a + μ)) * w₀ - (v + a + 1) * (v + a + 2) * w₂ := by
  linear_combination U * (U + 1) * d₀ - (v - 1) * v * d₂ -
    2 * (U + 1) * h₀ - 2 * v * h₁ + (a + μ + 1) * e₀ + (2 * v + a + 1) * e₁

variable {μ κ t : K} (W : CrossWeights μ κ t)

private theorem row_step (d q : ℤ) :
    ((d : K) + t + 1 - μ - (q + κ) + 1) * W.row d (q-1) =
      ((d : K) + t + 1 - μ - (q + κ) + μ) * W.row d q := by
  rw [row, row, show d - (q-1) = d-q+1 by omega]
  have e := W.step (d-q)
  push_cast at e
  linear_combination e

/-- The kinetic operator of a fused pair in the weighted coordinates. -/
theorem kinetic (hμ : μ ≠ 0) {T F : ℤ → ℤ → V} (hT : IsBounded T) (hF : IsBounded F)
    (h : ∀ p q : ℤ, T (p - 1) q - T p (q - 1) =
      (((p : K) - κ) * ((p : K) + 1 - κ)) • F (p + 1) q -
        (((q : K) + 1 + κ) * ((q : K) + 2 + κ)) • F (p - 1) (q + 2) -
        ((((p : K) + 1 - κ) * ((p : K) + 2 - κ)) • F (p + 2) (q - 1) -
          (((q : K) + κ) * ((q : K) + 1 + κ)) • F p (q + 1)) -
        (2 * μ) • (((p : K) + 1 - κ) • F (p + 1) q + ((q : K) + 1 + κ) • F p (q + 1)))
    (k d : ℤ) :
    antiSum (W.row d) T k =
      (((k : K) - d - t) * (k + 1 - d - t)) • antiSum (W.row d) F (k+2) -
      (((d : K) + t + 2 - μ) * (d + t + 3 - μ)) • antiSum (W.row (d+2)) F (k+2) := by
  have id := antiSum_kinetic hT hF h (k+1) (W.primitive d) (W.row d) (W.difference hμ d)
  rw [add_sub_cancel_right, show k+1+1 = k+2 by omega] at id
  rw [id]
  change _ = _ • antiSumₗ hF (k+2) (W.row d) - _ • antiSumₗ hF (k+2) (W.row (d+2))
  rw [← map_smul, ← map_smul, ← map_sub]
  refine congrArg (antiSumₗ hF (k+2)) (funext fun q => ?_)
  let a := (d : K) + t + 1 - μ - (q + κ)
  have d₂ := W.difference hμ d (q-2)
  rw [show q-2+1 = q-1 by omega] at d₂
  have e₁ := W.row_step d (q-1)
  rw [show q-1-1 = q-2 by omega] at e₁
  have h₁ := W.mul_primitive hμ d (q-1)
  push_cast at e₁ h₁
  have e := coefficient μ ((k : K)+1-q-κ) (q+κ) a _ _ _ _ _ _ _
    (W.difference hμ d q) d₂ (by unfold a; linear_combination W.mul_primitive hμ d q)
    (by unfold a; linear_combination h₁) (W.row_step d q) (by unfold a; linear_combination e₁)
  have hw : W.row (d+2) q = W.row d (q-2) := by rw [row, row, show d+2-q = d-(q-2) by omega]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero,
    sub_neg_eq_add, add_zero, hw]
  push_cast
  unfold a at e
  linear_combination e

end W1Infinity.FormalCalculus.CrossWeights
