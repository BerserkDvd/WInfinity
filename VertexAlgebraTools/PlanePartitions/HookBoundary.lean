module

public import VertexAlgebraTools.PlanePartitions.HookIntervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Boundary labels in a finite square

There is one row or column label at each integer from minus n
through n-1. Adding a corner exchanges just two labels.

*Source.* J. B. Olsson, *Combinatorics and representations of finite groups*, Essen 1993, as quoted in M. Ando,
arXiv:1904.00543v1, Section 3 with Proposition 3.1. Ando withdrew this preprint because its content is already in
C. Bessenrodt, *On hooks of Young diagrams*, Ann. Comb. 2 (1998) 103.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

open Finset

/-- Every cell is in the square of side n. -/
def Fits (D : YoungDiagram) (n : ℕ) : Prop := ∀ x y : ℕ, (x, y) ∈ D → x < n ∧ y < n

/-- Column label, one less than the smallest content. -/
def column (D : YoungDiagram) (j : ℕ) : ℤ := first D j - 1

/-- Count one match. -/
def mark (x y : ℤ) : ℕ := if x = y then 1 else 0

variable {D B : YoungDiagram} {n i j : ℕ}

/-- The first row and first column give a containing square. -/
theorem fits (D : YoungDiagram) : Fits D (max (D.rowLen 0) (D.colLen 0)) := by
  intro x y h
  exact ⟨(YoungDiagram.mem_iff_lt_colLen.mp h).trans_le ((D.colLen_anti 0 _ (Nat.zero_le _)).trans (le_max_right _ _)),
    (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le ((D.rowLen_anti 0 _ (Nat.zero_le _)).trans (le_max_left _ _))⟩

/-- Enlarging the square preserves containment. -/
theorem Fits.mono (h : Fits D n) {m : ℕ} (e : n ≤ m) : Fits D m :=
  fun x y hx => ⟨(h x y hx).1.trans_le e, (h x y hx).2.trans_le e⟩

/-- Every row is bounded by the side of the square. -/
theorem Fits.row (h : Fits D n) (i : ℕ) : D.rowLen i ≤ n := by
  by_contra! he
  exact lt_irrefl n (h i n (YoungDiagram.mem_iff_lt_rowLen.mpr he)).2

/-- Every column is bounded by the side of the square. -/
theorem Fits.col (h : Fits D n) (j : ℕ) : D.colLen j ≤ n := by
  by_contra! he
  exact lt_irrefl n (h n j (YoungDiagram.mem_iff_lt_colLen.mpr he)).1

/-- Rows beyond the square have length zero. -/
theorem Fits.row_zero (h : Fits D n) (hi : n ≤ i) : D.rowLen i = 0 := by
  by_contra! he
  exact not_lt_of_ge hi (h i 0 (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero he))).1

/-- Deleting a corner preserves the bound on the diagram. -/
theorem Corner.fits_small (c : Corner D B i j) (h : Fits D n) : Fits B n :=
  fun x y hy => h x y ((c.mem x y).mpr (.inr hy))

private theorem Corner.swap (c : Corner D B i j) (h : Fits D n) (x : ℤ) :
    (∑ r ∈ range n, mark x (last D r)) + (∑ s ∈ range n, mark x (column D s)) =
    (∑ r ∈ range n, mark x (last B r)) + (∑ s ∈ range n, mark x (column B s)) := by
  obtain ⟨hi, hj⟩ := h i j c.has
  have a : ∑ r ∈ (range n).erase i, mark x (last D r) = ∑ r ∈ (range n).erase i, mark x (last B r) := by
    apply sum_congr rfl
    intro r hr
    rw [c.last_change, ← c.last_corner, ite_eq_right ((last_strict D).injective.ne (mem_erase.mp hr).1), sub_zero]
  have b : ∑ s ∈ (range n).erase j, mark x (column D s) = ∑ s ∈ (range n).erase j, mark x (column B s) := by
    apply sum_congr rfl
    intro s hs
    rw [column, column, c.first_change, ← c.first_corner,
      ite_eq_right ((first_strict D).injective.ne (mem_erase.mp hs).1), add_zero]
  rw [← add_sum_erase _ (fun r => mark x (last D r)) (mem_range.mpr hi),
    ← add_sum_erase _ (fun s => mark x (column D s)) (mem_range.mpr hj),
    ← add_sum_erase _ (fun r => mark x (last B r)) (mem_range.mpr hi),
    ← add_sum_erase _ (fun s => mark x (column B s)) (mem_range.mpr hj), a, b]
  have e : column B j = last D i := by
    rw [column, c.first_change, c.first_corner, c.last_corner, ite_eq_left rfl, add_sub_cancel_right]
  have f : column D j = last B i := by rw [column, c.last_change, c.first_corner, c.last_corner, ite_eq_left rfl]
  rw [e, f]
  omega

/-- Each integer in the interval occurs exactly once. -/
theorem Fits.labels (h : Fits D n) (x : ℤ) :
    (∑ i ∈ range n, mark x (last D i)) + (∑ j ∈ range n, mark x (column D j)) =
      if -(n : ℤ) ≤ x ∧ x < n then 1 else 0 := by
  induction hd : D.card generalizing D with
  | zero =>
    have ea (i : ℕ) : D.rowLen i = 0 := by
      rw [YoungDiagram.rowLen_eq_card]
      exact Nat.eq_zero_of_le_zero (hd ▸ card_le_card (show D.row i ⊆ D.cells from filter_subset _ _))
    have eb (i : ℕ) : D.colLen i = 0 := by
      rw [YoungDiagram.colLen_eq_card]
      exact Nat.eq_zero_of_le_zero (hd ▸ card_le_card (show D.col i ⊆ D.cells from filter_subset _ _))
    have a (i : ℕ) : mark x (last D i) = if i = (-x-1).toNat then (if x < 0 then 1 else 0) else 0 := by
      rw [mark, last, ea]
      split_ifs <;> omega
    have b (i : ℕ) : mark x (column D i) = if i = x.toNat then (if 0 ≤ x then 1 else 0) else 0 := by
      rw [mark, column, first, eb]
      split_ifs <;> omega
    simp only [a, b, sum_ite_eq', mem_range]
    split_ifs <;> omega
  | succ d ih =>
    obtain ⟨B, i, j, c⟩ := exists_corner (D := D) (card_pos.mp (by change 0 < D.card; omega))
    rw [c.swap h, ih (c.fits_small h) (by have := c.card; omega)]

end VertexAlgebraTools.ReversePlane
