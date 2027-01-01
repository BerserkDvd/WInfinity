module

public import VertexAlgebraTools.PlanePartitions.HookBoundary
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Ring.Nat

/-!
# Counting differences of boundary labels

Translate all row labels by r in each direction. Contributions
from pairs of rows agree by transposition. At the upper boundary
all labels still lie in the interval and at the lower boundary
exactly r are lost.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

open Finset

/-- Count pairs with column label minus row label equal to k. -/
def differences (D : YoungDiagram) (n : ℕ) (k : ℤ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, mark (last D i + k) (column D j)

variable {D : YoungDiagram} {n r : ℕ}

private def rows (D : YoungDiagram) (n : ℕ) (k : ℤ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, mark (last D i + k) (last D j)

private theorem rows_neg (D : YoungDiagram) (n : ℕ) (k : ℤ) : rows D n (-k) = rows D n k := by
  unfold rows
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mark, mark]
  split_ifs <;> omega

private theorem sum_labels (h : Fits D n) (k : ℤ) :
    rows D n k + differences D n k =
      ∑ i ∈ range n, if -(n : ℤ) ≤ last D i + k ∧ last D i + k < n then 1 else 0 := by
  rw [rows, differences, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => h.labels _

/-- With margin r, there are exactly r more positive differences of size r. -/
theorem Fits.excess (hr : r ≤ n) (h : Fits D (n-r)) :
    differences D n r = differences D n (-(r : ℤ)) + r := by
  have hn := h.mono (Nat.sub_le _ _)
  have a : rows D n r + differences D n r = n := by
    rw [sum_labels hn]
    trans ∑ _i ∈ range n, (1 : ℕ)
    · refine sum_congr rfl fun i hi => ite_eq_left ?_
      have := h.row i
      rw [mem_range] at hi
      unfold last
      omega
    · simp
  have b : rows D n (-(r : ℤ)) + differences D n (-(r : ℤ)) = n-r := by
    rw [sum_labels hn]
    trans ∑ i ∈ range n, if i < n-r then (1 : ℕ) else 0
    · refine sum_congr rfl fun i _ => ?_
      have := h.row i
      unfold last
      by_cases e : i < n-r
      · rw [ite_eq_left e, ite_eq_left (by omega)]
      · rw [ite_eq_right e, h.row_zero (le_of_not_gt e), ite_eq_right (by omega)]
    · rw [← sum_filter, show {i ∈ range n | i < n-r} = range (n-r) from
        Finset.ext (fun i => by simp only [mem_filter, mem_range]; omega)]
      simp
  rw [rows_neg] at b
  omega

end VertexAlgebraTools.ReversePlane
