module

public import VertexAlgebraTools.Algebra.RationalScalars
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The hypergeometric series over a rational algebra

The Gauss hypergeometric series

`₂F₁(a, b; c; X) = ∑ₘ (a)ₘ (b)ₘ/(m! (c)ₘ) Xᵐ`,   `(a)ₘ = a (a + 1) ⋯ (a + m - 1)`,

as a formal power series with parameters in a commutative ring that contains the rational numbers. The recursion for the
coefficients holds if the numbers `c, c + 1, c + 2, …` are invertible. Over a field the coefficients are those of
`ordinaryHypergeometricSeries` in Mathlib.

*Source.* The series is due to C. F. Gauss. See G. E. Andrews, R. Askey and R. Roy, *Special functions*, Cambridge
University Press, 1999, (2.1.2), for hypergeometric series with any number of parameters.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **The Gauss hypergeometric series** `₂F₁(a, b; c; X) = ∑ₘ (a)ₘ (b)ₘ/(m! (c)ₘ) Xᵐ`. The coefficients in which `(c)ₘ`
is not invertible are set to zero. -/
def hypergeometricSeries (a b c : R) : PowerSeries R := PowerSeries.mk fun m => ratInv R m.factorial *
  ((ascPochhammer R m).eval a * (ascPochhammer R m).eval b * Ring.inverse ((ascPochhammer R m).eval c))

/-- The series begins with one. -/
theorem coeff_zero_hypergeometricSeries (a b c : R) : (hypergeometricSeries a b c).coeff 0 = 1 := by
  rw [hypergeometricSeries, PowerSeries.coeff_mk]
  simp [ratInv]

/-- **The recursion for the coefficients**, `(m + 1)(c + m) hₘ₊₁ = (a + m)(b + m) hₘ`. -/
theorem coeff_succ_hypergeometricSeries (a b : R) {c : R} (hc : ∀ m : ℕ, IsUnit (c + m)) (m : ℕ) :
    (hypergeometricSeries a b c).coeff (m + 1) * ((m + 1) * (c + m)) =
      (hypergeometricSeries a b c).coeff m * ((a + m) * (b + m)) := by
  rw [hypergeometricSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ascPochhammer_succ_eval,
    ascPochhammer_succ_eval,
    ascPochhammer_succ_eval, Ring.mul_inverse_rev]
  have h1 : ratInv R (m + 1).factorial = ratInv R (m + 1) * ratInv R m.factorial := by
    rw [ratInv, ratInv, ratInv, ← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have h2 := mul_ratInv R m.succ_pos
  have h3 := Ring.mul_inverse_cancel _ (hc m)
  rw [Nat.cast_succ] at h2
  rw [h1]
  linear_combination (ratInv R m.factorial * ((ascPochhammer R m).eval a * (a + m) * ((ascPochhammer R m).eval b *
    (b + m))) * Ring.inverse ((ascPochhammer R m).eval c)) * ((c + m) * Ring.inverse (c + m) * h2 + h3)

/-- **The derivative**: `c ₂F₁'(a, b; c; X) = a b ₂F₁(a+1, b+1; c+1; X)`, in coefficients. -/
theorem mul_coeff_succ_hypergeometricSeries (a b : R) {c : R} (hc : ∀ m : ℕ, IsUnit (c + m)) (m : ℕ) :
    c * ((m + 1) * (hypergeometricSeries a b c).coeff (m + 1)) =
      a * b * (hypergeometricSeries (a + 1) (b + 1) (c + 1)).coeff m := by
  have hc' (m : ℕ) : IsUnit (c + 1 + m) := by
    have h := hc (m + 1)
    rwa [show c + ((m + 1 : ℕ) : R) = c + 1 + m by push_cast; ring] at h
  induction m with
  | zero =>
    have h := coeff_succ_hypergeometricSeries a b hc 0
    rw [coeff_zero_hypergeometricSeries] at h ⊢
    simp only [Nat.cast_zero, zero_add, add_zero, one_mul, mul_one] at h ⊢
    rw [mul_comm, h]
  | succ m ih =>
    have h1 := coeff_succ_hypergeometricSeries a b hc (m + 1)
    have h2 := coeff_succ_hypergeometricSeries (a + 1) (b + 1) hc' m
    have hu : IsUnit (((m + 1 : ℕ) : R) * (c + 1 + m)) := (isUnit_natCast_of_pos m.succ_pos).mul (hc' m)
    refine hu.mul_left_cancel ?_
    push_cast at h1 h2 ⊢
    linear_combination c * (m + 1) * h1 + (a + 1 + m) * (b + 1 + m) * ih - a * b * h2

end VertexAlgebraTools
