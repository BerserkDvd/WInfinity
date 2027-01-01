module

public import W1Infinity.Yangian.Chart.LoopShiftModified
public import W1Infinity.Yangian.Chart.Ordered

/-!
# Unshifted filtration bounds and endpoint identities

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows sections 2 and
6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929, where the relations (A0)–(A5) and the algebras `A`, `B`, `D`
for matrices of size `K` are defined.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift
open Weights
variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
  {K : ℕ} {a b : R} {f : Modes R K B}

/-- For every choice of the weights the pieces of negative degree are zero. -/
theorem negative_fil (W : Weights) (all : Prop) {d : ℤ} (hd : d < 0) {x : B}
    (hx : x ∈ W.fil (1:R) f all d) : x = 0 := by
  have nonneg (l : List (Index R K all)) : 0 ≤ (W.family (1:R) f all).cost l := by
    induction l with
    | nil => exact le_refl _
    | cons i l ih =>
      rw [VertexAlgebraTools.Weighted.cost_cons]
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg W.hu (Nat.cast_nonneg _)) (mul_nonneg W.hv (Nat.cast_nonneg _))) W.hw) ih
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, _⟩ := hx
    exact False.elim (hd.not_ge ((nonneg l).trans hl))
  | zero => rfl
  | add _ _ _ _ hx hy => rw [hx, hy, add_zero]
  | smul _ _ _ hx => rw [hx, smul_zero]

variable [Algebra ℚ R] (H : Satisfies a b f)
include H

/-- The change of matrix generators is triangular. -/
theorem matrix_triangle (X : Mat R K) (n m : ℕ) :
    modified f (some X) n m - f (some X, n, m) ∈ vert.fil (1:R) f False ((n:ℤ)-1) ∧
    modified f (some X) n m - f (some X, n, m) ∈ horiz.fil (1:R) f False ((m:ℤ)-1) := by
  constructor
  · simpa only [gapDegree, vert, gain, one_mul, zero_mul, add_zero, sub_zero] using
      modified_error H vert rfl False (some X) (Or.inl rfl) n m
  · simpa only [gapDegree, horiz, gain, one_mul, zero_mul, zero_add, sub_zero] using
      modified_error H horiz rfl False (some X) (Or.inl rfl) n m

/-- The change of scalar generators is triangular. -/
theorem scalar_triangle (n m : ℕ) :
    modified f none n m - f (none, n, m) ∈ vert.fil (1:R) f True ((n:ℤ)-2) ∧
    modified f none n m - f (none, n, m) ∈ horiz.fil (1:R) f True ((m:ℤ)-2) := by
  constructor
  · refine vert.widen _ _ _ ?_ (modified_error H vert rfl True none (Or.inr trivial) n m)
    simp only [gapDegree, vert, gain, one_mul, zero_mul, add_zero]
    omega
  · refine horiz.widen _ _ _ ?_ (modified_error H horiz rfl True none (Or.inr trivial) n m)
    simp only [gapDegree, horiz, gain, one_mul, zero_mul, zero_add]
    omega

/-- At first index zero the modified modes are the original ones. -/
theorem modified_vertical (s : Slot R K) (m : ℕ) :
    modified f s 0 m = f (s, 0, m) := by
  apply sub_eq_zero.mp
  cases s with
  | none => exact negative_fil vert True (by decide) (scalar_triangle H 0 m).1
  | some X => exact negative_fil vert False (by decide) (matrix_triangle H X 0 m).1

/-- At second index one the modified scalar modes are the original ones. -/
theorem scalar_one (n : ℕ) : modified f none n 1 = f (none, n, 1) :=
  sub_eq_zero.mp (negative_fil horiz True (by decide) (scalar_triangle H n 1).2)

end W1Infinity.DoubleCurrent.LoopShift
