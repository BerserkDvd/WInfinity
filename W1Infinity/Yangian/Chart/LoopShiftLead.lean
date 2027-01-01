module

public import W1Infinity.Yangian.Chart.LoopShiftTriangle

/-!
# Positive commutator estimates for the modified generators

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift
open Weights
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R B : Type*} [CommRing R] [Algebra ℚ R] [Ring B] [Algebra R B]
  {K : ℕ} {a b : R} {f : Modes R K B} (H : Satisfies a b f)
local notation "V" => vert.fil (1:R) f True
local notation "M" => modified f

/-- An identity for the error of a bracket after both entries are replaced. -/
theorem lie_gap (x y u v z w : B) :
    ⁅u, v⁆ - w = ⁅u-x, v⁆ + ⁅x, v-y⁆ + (⁅x, y⁆-z) - (w-z) := by
  rw [sub_lie, lie_sub]
  abel

omit [Algebra ℚ R] in
/-- Bound the bracket in the vertical filtration. -/
theorem vert_bracket {x y : B} {i j : ℤ} (hx : x ∈ V i) (hy : y ∈ V j) :
    ⁅x, y⁆ ∈ V (i+j) := by
  rw [Ring.lie_def]
  exact sub_mem (vert.mul _ _ _ hx hy) (by rw [add_comm]; exact vert.mul _ _ _ hy hx)

include H

/-- A modified mode differs from the original one by terms of vertical degree at most `n - 1`. -/
theorem broad_error (s : Slot R K) (n m : ℕ) :
    M s n m - f (s, n, m) ∈ V ((n:ℤ)-1) := by
  refine vert.widen _ _ _ ?_ (modified_error H vert rfl True s (Or.inr trivial) n m)
  have u := vert.gain_nonneg s
  simp only [gapDegree, vert, one_mul, zero_mul, add_zero] at u ⊢
  omega

omit H [Algebra ℚ R] in
/-- An original mode with first index `n` has vertical degree at most `n`. -/
theorem original_cost (s : Slot R K) (n m : ℕ) : f (s, n, m) ∈ V n := by
  simpa only [vert, wt, one_smul, one_mul, zero_mul, add_zero] using
    vert.basic (1:R) f True (s := s) (Or.inr trivial) n m

/-- A modified mode with first index `n` has vertical degree at most `n`. -/
theorem modified_cost (s : Slot R K) (n m : ℕ) : M s n m ∈ V n := by
  apply ((V n).sub_mem_iff_left (original_cost s n m)).mp
  exact vert.widen _ _ _ (by omega) (broad_error H s n m)

/-- The scalar principal bracket on the positive chart. -/
theorem positive_scalar_lead (s : Slot R K) (n m p q : ℕ) :
    ⁅M none n m, M s p q⁆ - ((n:R)*q-(m:R)*p) • M s (n+p-1) (m+q-1) ∈
      V ((n:ℤ)+p-2) := by
  rw [lie_gap (f (none, n, m)) (f (s, p, q)) _ _ (((n:R)*q-(m:R)*p) • f (s, n+p-1, m+q-1))]
  refine sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact vert.widen _ _ _ (by omega) (vert_bracket (scalar_triangle H n m).1 (modified_cost H _ _ _))
  · refine vert.widen _ _ _ ?_ (vert.scalar_acts True H (one_mul a).symm n m
      (broad_error H s p q))
    simp only [vert, one_mul, zero_mul, add_zero]
    omega
  · refine (vert.scalar_lead True H (one_mul a).symm n m s (Or.inr trivial) p q).to_fil ?_
    have u := vert.gain_nonneg s
    simp only [vert, one_mul, zero_mul, add_zero] at u ⊢
    omega
  · rw [← smul_sub]
    by_cases h : n+p = 0
    · rw [show n = 0 by omega, show p = 0 by omega, Nat.cast_zero, Nat.cast_zero, zero_mul, mul_zero, sub_self,
        zero_smul]
      exact zero_mem _
    exact Submodule.smul_mem _ _ (vert.widen _ _ _ (by omega) (broad_error H s (n+p-1) (m+q-1)))

end W1Infinity.DoubleCurrent.LoopShift
