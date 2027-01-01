module

public import VertexAlgebraTools.PlanePartitions.HookBoundary
public import Mathlib.Data.Finset.Prod

/-!
# A diagram and the half turn of its complement

Reversing the order of the rows and columns of the complement
inside a square gives a Young diagram. The labels exchange signs
so its hook lengths are the positive column minus row differences.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

open Finset

/-- The reference square. -/
def square (n : ℕ) := range n ×ˢ range n

/-- Reversal of coordinates below n. -/
def rev (n x : ℕ) := n-1-x

/-- Half turn in the square. -/
def turn (n : ℕ) (p : ℕ × ℕ) := (rev n p.1, rev n p.2)

variable {D : YoungDiagram} {n i j : ℕ} {p : ℕ × ℕ}

/-- Both coordinates of a point of the square are smaller than the side. -/
theorem mem_square : p ∈ square n ↔ p.1 < n ∧ p.2 < n := by simp [square]

/-- Reversal stays within the coordinate interval. -/
theorem rev_lt (h : i < n) : rev n i < n := by unfold rev; omega

/-- Reversing twice restores an in-range coordinate. -/
theorem rev_rev (h : i < n) : rev n (rev n i) = i := by unfold rev; omega

/-- The half turn stays within the square. -/
theorem turn_mem (h : p ∈ square n) : turn n p ∈ square n :=
  mem_square.mpr ⟨rev_lt (mem_square.mp h).1, rev_lt (mem_square.mp h).2⟩

/-- The half turn is involutive inside the square. -/
theorem turn_turn (h : p ∈ square n) : turn n (turn n p) = p :=
  Prod.ext (rev_rev (mem_square.mp h).1) (rev_rev (mem_square.mp h).2)

/-- The rotated complement inside the square of side n. -/
def rotate (D : YoungDiagram) (n : ℕ) : YoungDiagram where
  cells := (square n).filter fun p => turn n p ∉ D
  isLowerSet := by
    intro x y hxy hx
    obtain ⟨h, hx⟩ := mem_filter.mp hx
    have he := mem_square.mp h
    refine mem_filter.mpr ⟨mem_square.mpr ⟨hxy.1.trans_lt he.1, hxy.2.trans_lt he.2⟩, fun hy => hx ?_⟩
    exact D.up_left_mem (Nat.sub_le_sub_left hxy.1 _) (Nat.sub_le_sub_left hxy.2 _) hy

/-- The rotated diagram consists of the points opposite the complement. -/
theorem mem_rotate : p ∈ rotate D n ↔ p ∈ square n ∧ turn n p ∉ D := mem_filter

/-- Turning an inside point tests membership in the complement. -/
theorem turn_rotate (h : p ∈ square n) : turn n p ∈ rotate D n ↔ p ∉ D := by
  rw [mem_rotate, turn_turn h, and_iff_right (turn_mem h)]

/-- A reversed row has the complementary length. -/
theorem Fits.rotate_row (h : Fits D n) (hi : i < n) :
    (rotate D n).rowLen (rev n i) = n-D.rowLen i := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_rotate, mem_square, turn]
  simp only [rev_rev hi, YoungDiagram.mem_iff_lt_rowLen]
  have := h.row i
  unfold rev
  omega

/-- A reversed column has the complementary length. -/
theorem Fits.rotate_col (h : Fits D n) (hj : j < n) :
    (rotate D n).colLen (rev n j) = n-D.colLen j := by
  refine eq_of_forall_lt_iff fun i => ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_rotate, mem_square, turn]
  simp only [rev_rev hj, YoungDiagram.mem_iff_lt_colLen]
  have := h.col j
  unfold rev
  omega

/-- The opposite hook is the positive part of the reversed difference. -/
theorem Fits.hook_rotate (h : Fits D n) (hp : p ∈ square n) :
    hook (rotate D n) (turn n p) = (column D p.2 - last D p.1).toNat := by
  obtain ⟨hi, hj⟩ := mem_square.mp hp
  simp only [hook, turn, column, first, last, h.rotate_row hi, h.rotate_col hj]
  have := h.row p.1
  have := h.col p.2
  unfold rev
  omega

end VertexAlgebraTools.ReversePlane
