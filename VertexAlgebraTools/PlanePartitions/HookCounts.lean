module

public import VertexAlgebraTools.PlanePartitions.RotatedComplement
public import VertexAlgebraTools.PlanePartitions.HookExcess
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Cast.Basic

/-!
# Hook multiplicities in complementary diagrams

The inside count is the number of negative column minus row
differences. The outside count is the number of positive ones.
In a sufficiently large square the excess at r is exactly r.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

open Finset

/-- Multiplicity of a given hook length. -/
def multiplicity (D : YoungDiagram) (r : ℕ) := (D.cells.filter fun p => hook D p = r).card

variable {D : YoungDiagram} {n r : ℕ} {p : ℕ × ℕ}

/-- The hook length is the positive part of the row label minus the column label. -/
theorem hook_eq (D : YoungDiagram) (p : ℕ × ℕ) : hook D p = (last D p.1 - column D p.2).toNat := by
  rw [hook, column]
  omega

/-- A point outside the diagram has hook length zero. -/
theorem hook_out (hp : p ∉ D) : hook D p = 0 := by
  obtain ⟨x, y⟩ := p
  have a := mt YoungDiagram.mem_iff_lt_rowLen.mpr hp
  have b := mt YoungDiagram.mem_iff_lt_colLen.mpr hp
  simp only [hook, first, last]
  omega

/-- Positive hooks can be counted over the whole square. -/
theorem Fits.count_sq (h : Fits D n) (hr : 0 < r) :
    multiplicity D r = ∑ p ∈ square n, if hook D p = r then 1 else 0 := by
  rw [← sum_subset (show D.cells ⊆ square n from fun p hp => mem_square.mpr (h p.1 p.2 hp))
    (fun p _ hp => ite_eq_right (show hook D p ≠ r by rw [hook_out hp]; omega))]
  simp [← sum_filter, multiplicity]

/-- Negative differences count the hooks inside the diagram. -/
theorem Fits.count_inside (h : Fits D n) (hr : 0 < r) : multiplicity D r = differences D n (-(r : ℤ)) := by
  rw [h.count_sq hr, square, sum_product, differences]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mark, hook_eq]
  split_ifs <;> omega

/-- Positive differences count the hooks of the rotated complement. -/
theorem Fits.count_outside (h : Fits D n) (hr : 0 < r) :
    multiplicity (rotate D n) r = differences D n r := by
  have h' : Fits (rotate D n) n := fun _ _ hp => mem_square.mp (mem_rotate.mp hp).1
  rw [h'.count_sq hr]
  trans ∑ p ∈ square n, if hook (rotate D n) (turn n p) = r then 1 else 0
  · symm
    exact sum_bij' (fun p _ => turn n p) (fun p _ => turn n p)
      (fun _ hp => turn_mem hp) (fun _ hp => turn_mem hp)
      (fun _ hp => turn_turn hp) (fun _ hp => turn_turn hp) (fun _ _ => rfl)
  rw [square, sum_product, differences]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [h.hook_rotate (mem_product.mpr ⟨hi, hj⟩)]
  simp only [mark]
  split_ifs <;> omega

/-- Exactly r extra hooks of length r, for every r within the margin of the square. -/
theorem Fits.multiplicity_rotate (h : Fits D (n-r)) (hr : 0 < r) (hn : r ≤ n) :
    multiplicity (rotate D n) r = multiplicity D r + r := by
  have e := h.mono (Nat.sub_le n r)
  rw [e.count_outside hr, e.count_inside hr, h.excess hn]

end VertexAlgebraTools.ReversePlane
