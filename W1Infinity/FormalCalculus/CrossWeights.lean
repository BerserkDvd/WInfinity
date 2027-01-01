module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Weights of a crossing through a pair of opposite fields

The index runs through all integers. Forward recursion needs the shifted
exponent away from the integers, and backward recursion the unshifted one.
A discrete antiderivative will remove the difference in the kinetic identity.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.FormalCalculus

variable {K : Type*} [Field K]

/-- The crossing with incoming power t and right field power κ.
The order is μ minus one. -/
structure CrossWeights (μ κ t : K) where
  weight : ℤ → K
  zero : weight 0 = 1
  step : ∀ r : ℤ, ((r : K) + t - κ + 2 - μ) * weight (r+1) = ((r : K) + t - κ + 1) * weight r

namespace CrossWeights

variable {μ κ t : K}

private def forward (μ κ t : K) : ℕ → K
  | 0 => 1
  | n+1 => (((n : K) + t - κ + 1) * forward μ κ t n) / ((n : K) + t - κ + 2 - μ)

private def backward (μ κ t : K) : ℕ → K
  | 0 => 1
  | n+1 => ((-(n : K) + t - κ + 1 - μ) * backward μ κ t n) / (-(n : K) + t - κ)

/-- Existence away from both integral progressions. -/
theorem exists_of_nonintegral (h : ∀ n : ℤ, t - κ ≠ n) (h' : ∀ n : ℤ, t - κ + 1 - μ ≠ n) :
    Nonempty (CrossWeights μ κ t) := by
  let w : ℤ → K
    | .ofNat n => forward μ κ t n
    | .negSucc n => backward μ κ t (n+1)
  have hb (n : ℕ) : w (-(n : ℤ)) = backward μ κ t n := by cases n <;> rfl
  refine ⟨⟨w, rfl, ?_⟩⟩
  rintro (n | n)
  · have he : (n : K) + t - κ + 2 - μ ≠ 0 := by
      intro e
      apply h' (-(n : ℤ)-1)
      push_cast
      linear_combination e
    change ((n : ℤ) + t - κ + 2 - μ) * forward μ κ t (n+1) =
      ((n : ℤ) + t - κ + 1) * forward μ κ t n
    push_cast
    rw [forward, mul_div_cancel₀ _ he]
  · have he : -(n : K) + t - κ ≠ 0 := by
      intro e
      apply h (n : ℤ)
      push_cast
      linear_combination e
    rw [show Int.negSucc n + 1 = -(n : ℤ) by omega, hb]
    change _ = _ * backward μ κ t (n+1)
    rw [backward, show Int.negSucc n = -(n : ℤ)-1 by omega]
    push_cast
    rw [show -(n : K) - 1 + t - κ + 1 = -(n : K) + t - κ by ring, mul_div_cancel₀ _ he]
    ring

variable (W : CrossWeights μ κ t)

/-- The weight at inner field index j and incident index d. -/
def row (d j : ℤ) : K := W.weight (d-j)

/-- A discrete antiderivative in the inner index. -/
def primitive (d j : ℤ) : K := (((d : K) - j + t - κ + 1) * W.row d j) / μ

/-- Clearing the scalar denominator of the discrete primitive gives the weighted row. -/
theorem mul_primitive (hμ : μ ≠ 0) (d j : ℤ) :
    μ * W.primitive d j = ((d : K) - j + t - κ + 1) * W.row d j :=
  mul_div_cancel₀ _ hμ

/-- The difference of successive primitive values is the original row. -/
theorem difference (hμ : μ ≠ 0) (d j : ℤ) : W.primitive d j - W.primitive d (j+1) = W.row d j := by
  have e := W.step (d-(j+1))
  rw [show d-(j+1)+1 = d-j by omega] at e
  apply mul_left_cancel₀ hμ
  rw [mul_sub, W.mul_primitive hμ, W.mul_primitive hμ, row, row]
  push_cast at e ⊢
  linear_combination e

end CrossWeights

end W1Infinity.FormalCalculus
