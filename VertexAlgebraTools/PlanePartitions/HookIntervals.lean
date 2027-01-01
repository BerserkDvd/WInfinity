module

public import VertexAlgebraTools.PlanePartitions.ReversePlane

/-!
# Contents of hooks

The contents in a hook form an interval. Only endpoints equal to
the content of the removed corner can change, and they move by
one. The indicators of the intervals therefore satisfy the same
recurrence as the diagonal sums.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

/-- Smallest content of a hook in column y. -/
def first (D : YoungDiagram) (y : ℕ) : ℤ := y - (D.colLen y : ℤ) + 1

/-- Largest content of a hook in row x. -/
def last (D : YoungDiagram) (x : ℕ) : ℤ := (D.rowLen x : ℤ) - x - 1

/-- Contribution of a unit entry at p to content d. -/
def hit (D : YoungDiagram) (p : ℕ × ℕ) (d : ℤ) : ℕ :=
  if first D p.2 ≤ d ∧ d ≤ last D p.1 then 1 else 0

/-- Number of cells in the hook at p. -/
def hook (D : YoungDiagram) (p : ℕ × ℕ) := (last D p.1 + 1 - first D p.2).toNat

variable {D B : YoungDiagram} {i j x y : ℕ}

/-- A cell lies between the two endpoints of its hook interval. -/
theorem endpoints (h : (x, y) ∈ D) : first D y ≤ (y : ℤ)-x ∧ (y : ℤ)-x ≤ last D x := by
  have := YoungDiagram.mem_iff_lt_rowLen.mp h
  have := YoungDiagram.mem_iff_lt_colLen.mp h
  unfold first last
  omega

/-- Every cell of the diagram has positive hook length. -/
theorem hook_pos {p : ℕ × ℕ} (h : p ∈ D) : 0 < hook D p := by
  have := endpoints (x := p.1) (y := p.2) h
  unfold hook
  omega

/-- The first endpoint increases strictly along the columns. -/
theorem first_strict (D : YoungDiagram) : StrictMono (first D) := by
  intro x y h
  have := D.colLen_anti x y h.le
  unfold first
  omega

/-- The last endpoint decreases strictly along the rows. -/
theorem last_strict (D : YoungDiagram) : StrictAnti (last D) := by
  intro x y h
  have := D.rowLen_anti x y h.le
  unfold last
  omega

namespace Corner

variable (c : Corner D B i j)
include c

/-- Deleting the corner shortens its row by one. -/
theorem row : B.rowLen i = j ∧ D.rowLen i = j+1 := by
  have he : B.rowLen i ≤ j := le_of_not_gt (mt YoungDiagram.mem_iff_lt_rowLen.mpr c.absent)
  have e (y : ℕ) : y < D.rowLen i ↔ y = j ∨ y < B.rowLen i := by
    simp [← YoungDiagram.mem_iff_lt_rowLen, c.mem]
  have hv := YoungDiagram.mem_iff_lt_rowLen.mp c.has
  have hf := e (B.rowLen i)
  have hg := e (j+1)
  omega

/-- Deleting the corner shortens its column by one. -/
theorem col : B.colLen j = i ∧ D.colLen j = i+1 := by
  have he : B.colLen j ≤ i := le_of_not_gt (mt YoungDiagram.mem_iff_lt_colLen.mpr c.absent)
  have e (x : ℕ) : x < D.colLen j ↔ x = i ∨ x < B.colLen j := by
    simp [← YoungDiagram.mem_iff_lt_colLen, c.mem]
  have hv := YoungDiagram.mem_iff_lt_colLen.mp c.has
  have hf := e (B.colLen j)
  have hg := e (i+1)
  omega

/-- The first endpoint of the corner is its content. -/
theorem first_corner : first D j = (j : ℤ)-i := by rw [first, c.col.2]; omega

/-- The last endpoint of the corner is its content. -/
theorem last_corner : last D i = (j : ℤ)-i := by rw [last, c.row.2]; omega

/-- Deleting the corner changes the first endpoint in its column. -/
theorem first_change (y : ℕ) :
    first B y = first D y + if first D y = (j : ℤ)-i then 1 else 0 := by
  rw [← c.first_corner]
  by_cases h : y = j
  · subst y
    rw [ite_eq_left rfl, first, first, c.col.1, c.col.2]
    omega
  have he : B.colLen y = D.colLen y := by
    refine eq_of_forall_lt_iff fun k => ?_
    simp [← YoungDiagram.mem_iff_lt_colLen, c.mem, h]
  rw [ite_eq_right ((first_strict D).injective.ne h), add_zero, first, he, first]

/-- Deleting the corner changes the last endpoint in its row. -/
theorem last_change (x : ℕ) :
    last B x = last D x - if last D x = (j : ℤ)-i then 1 else 0 := by
  rw [← c.last_corner]
  by_cases h : x = i
  · subst x
    rw [ite_eq_left rfl, last, last, c.row.1, c.row.2]
    omega
  have he : B.rowLen x = D.rowLen x := by
    refine eq_of_forall_lt_iff fun k => ?_
    simp [← YoungDiagram.mem_iff_lt_rowLen, c.mem, h]
  rw [ite_eq_right ((last_strict D).injective.ne h), sub_zero, last, he, last]

/-- Other contents have unchanged incidence with the interval. -/
theorem hit_other (p : ℕ × ℕ) {k : ℤ} (hk : k ≠ (j : ℤ)-i) : hit D p k = hit B p k := by
  rw [hit, hit, c.first_change, c.last_change]
  split_ifs <;> omega

/-- The corner interval contains just the corner content. -/
theorem hit_corner (k : ℤ) : hit D (i, j) k = if k = (j : ℤ)-i then 1 else 0 := by
  simp only [hit, c.first_corner, c.last_corner]
  split_ifs <;> omega

/-- No first endpoint lies one above the corner content. -/
theorem first_gap (y : ℕ) : first D y ≠ (j : ℤ)-i+1 := by
  intro h
  have e : first B y = first B j := by
    rw [c.first_change, c.first_change, h, c.first_corner, ite_eq_left rfl, ite_eq_right (by omega)]
    omega
  rw [(first_strict B).injective e, c.first_corner] at h
  omega

/-- No last endpoint lies one below the corner content. -/
theorem last_gap (x : ℕ) : last D x ≠ (j : ℤ)-i-1 := by
  intro h
  have e : last B x = last B i := by
    rw [c.last_change, c.last_change, h, c.last_corner, ite_eq_left rfl, ite_eq_right (by omega)]
    omega
  rw [(last_strict B).injective e, c.last_corner] at h
  omega

/-- The two adjacent contents determine the change of incidence at the corner. -/
theorem hit_step (p : ℕ × ℕ) (hp : p ∈ B) :
    let d := (j : ℤ)-i
    hit D p d + hit B p d = hit D p (d+1) + hit D p (d-1) := by
  intro d
  have he := endpoints (x := p.1) (y := p.2) hp
  rw [c.first_change, c.last_change] at he
  simp only [hit, c.first_change, c.last_change]
  unfold d
  have := c.first_gap p.2
  have := c.last_gap p.1
  split_ifs at he ⊢ <;> omega

end Corner

end VertexAlgebraTools.ReversePlane
