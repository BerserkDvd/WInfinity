module

public import VertexAlgebraTools.PlanePartitions.ArrayVolume
import Mathlib.Data.Finset.Max

/-!
# Changing a single entry of a reverse plane partition

Choose a positive entry for which the sum of the coordinates is as small as possible. Its immediate predecessors are
zero, so one can subtract one from it without violating the inequalities.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

open Finset

variable {D : YoungDiagram} {u v : RPP D} {p : ℕ × ℕ}

/-- One step increases the entry at a cell by one. -/
structure Step (u v : RPP D) (p : ℕ × ℕ) : Prop where
  cell : p ∈ D
  up : entry v.val p = entry u.val p + 1
  same : ∀ q ∈ D, q ≠ p → entry v.val q = entry u.val q

/-- The entries inside the shape determine a reverse plane partition. -/
theorem ext_cells (h : ∀ p ∈ D, entry u.val p = entry v.val p) : u = v := by
  refine Subtype.ext (funext fun x => funext fun y => ?_)
  by_cases he : Inside D x y
  · simpa [entry, Int.toNat_of_nonneg he.1, Int.toNat_of_nonneg he.2.1] using h _ he.2.2
  · rw [u.property.outside x y he, v.property.outside x y he]

/-- Increasing one entry adds one to the volume. -/
theorem Step.volume_eq (h : Step u v p) : volume v = volume u + 1 := by
  rw [volume_cells, volume_cells, ← add_sum_erase _ _ (show p ∈ D.cells from h.cell),
    ← add_sum_erase D.cells (entry u.val) h.cell, h.up, add_right_comm]
  exact congrArg (· + 1) (congrArg (_ + ·) (sum_congr rfl fun q hq =>
    h.same _ (mem_erase.mp hq).2 (mem_erase.mp hq).1))

/-- A nonempty array always has a predecessor. -/
theorem predecessor (v : RPP D) (hv : volume v ≠ 0) : ∃ u p, Step u v p := by
  let s := D.cells.filter fun q => entry v.val q ≠ 0
  have hn : s.Nonempty := by
    by_contra he
    apply hv
    rw [volume_cells]
    exact sum_eq_zero fun q hq => by_contra fun h => he ⟨q, mem_filter.mpr ⟨hq, h⟩⟩
  obtain ⟨⟨i, j⟩, hp, hm⟩ := exists_min_image s (fun p => p.1 + p.2) hn
  obtain ⟨hd, hpos⟩ := mem_filter.mp hp
  have hz (x y : ℤ) (hxy : x+y < (i : ℤ)+j) : v.val x y = 0 := by
    by_contra h
    have e : Inside D x y := by_contra fun he => h (v.property.outside x y he)
    have hq : entry v.val (x.toNat, y.toNat) ≠ 0 := by
      simpa [entry, Int.toNat_of_nonneg e.1, Int.toNat_of_nonneg e.2.1] using h
    have := hm _ (mem_filter.mpr ⟨e.2.2, hq⟩)
    dsimp at this
    obtain ⟨_, _, _⟩ := e
    omega
  let t := fun x y : ℤ => if x = i ∧ y = j then v.val x y - 1 else v.val x y
  have ht (x y) : t x y ≤ v.val x y := by unfold t; split <;> omega
  have hvalid : Valid D t := by
    constructor
    · exact fun x y h => Nat.eq_zero_of_le_zero ((ht x y).trans_eq (v.property.outside x y h))
    · intro x y h
      have e : lower t x y ≤ lower v.val x y := max_le_max (ht _ _) (ht _ _)
      by_cases he : x = i ∧ y = j
      · apply e.trans
        rw [lower, hz (x-1) y (by omega), hz x (y-1) (by omega)]
        exact Nat.zero_le _
      · exact e.trans ((v.property.bound x y h).trans_eq (ite_eq_right he).symm)
  refine ⟨⟨t, hvalid⟩, (i, j), hd, ?_, ?_⟩
  · change v.val i j = t i j + 1
    change v.val i j ≠ 0 at hpos
    simp only [t, and_self, ite_true]
    omega
  · rintro ⟨a, b⟩ _ hne
    have he : ¬ ((a : ℤ) = i ∧ (b : ℤ) = j) := by simpa using hne
    exact (ite_eq_right he).symm

end VertexAlgebraTools.ReversePlane
