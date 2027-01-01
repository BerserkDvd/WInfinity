module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Solving a triangular system of sequences

A correction at n depends only on earlier output coordinates.
Equality of earlier inputs therefore implies equality of earlier
outputs. Change a single coordinate at a time and take the
eventual value at each position.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.Diagonal

variable {K : Type*} [Field K] (F : (ℕ → K) → ℕ → K) (a : ℕ → K)
  (he : ∀ x y n, (∀ i < n, F x i = F y i) → F x n - a n * x n = F y n - a n * y n)
  (ha : ∀ n, a n ≠ 0)

include he in
private theorem prefix_eq {x y : ℕ → K} (n : ℕ) (h : ∀ i < n, x i = y i) :
    ∀ i < n, F x i = F y i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have hl := ih (fun i hi => h i (by omega))
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
    · exact hl i h'
    · have hx := he x y i hl
      rw [h i (by omega)] at hx
      exact sub_left_inj.mp hx

private def stage (u : ℕ → K) : ℕ → ℕ → K
  | 0 => fun _ => 0
  | n+1 =>
    let x := stage u n
    Function.update x n (x n + (u n - F x n) / a n)

include he ha in
private theorem stages (u : ℕ → K) (n : ℕ) : ∀ i < n, F (stage F a u n) i = u i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h : ∀ i < n, stage F a u (n+1) i = stage F a u n i :=
      fun i hi => by rw [stage, Function.update_of_ne hi.ne]
    have hl := prefix_eq F a he n h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
    · exact (hl i h').trans (ih i h')
    · have hx := he _ _ i hl
      rw [stage, Function.update_self, mul_add, mul_div_cancel₀ _ (ha i)] at hx
      rw [stage]
      exact sub_left_inj.mp (hx.trans (by ring))

private theorem stable (u : ℕ → K) {i n : ℕ} (h : i < n) :
    stage F a u n i = stage F a u (i+1) i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with he|rfl
    · rw [stage, Function.update_of_ne he.ne, ih he]
    · rfl

include he ha in
/-- Triangular dependence on earlier outputs with nonzero slopes gives a surjection. -/
theorem sequence_surjective : Function.Surjective F := by
  intro u
  let x := fun i => stage F a u (i+1) i
  refine ⟨x, funext fun i => ?_⟩
  have h := prefix_eq F a he (i+1) (x := x) (y := stage F a u (i+1))
    (fun _ hj => (stable F a u hj).symm)
  exact (h i (by omega)).trans (stages F a he ha u (i+1) i (by omega))

end W1Infinity.YangianCharts.Diagonal
