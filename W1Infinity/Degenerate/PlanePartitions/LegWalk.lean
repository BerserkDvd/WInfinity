module

public import W1Infinity.Degenerate.PlanePartitions.LegSlice

/-!
# Positions visited by the individual endpoints

Split a slice into unit motions, first along the column and then along
the row. At the start of each motion the projection belongs to the
diagram of the corresponding line. This also records the order in
which the lines are inserted.
-/

@[expose] public section

namespace W1Infinity.Degenerate

open VertexAlgebraTools BoxSet

/-- The particles realizing a shift from m to the corner of a slice of kind i. -/
inductive LegWalk (Λ : Fin 3 → YoungDiagram) (m : Box) (i : Fin 3) : List (Fin 3) → Box → Prop where
  | nil : LegWalk Λ m i [] m
  | step {l : List (Fin 3)} {b : Box} {j k : Fin 3} (prev : LegWalk Λ m i l b)
      (hi : k ≠ i) (hj : j ≠ i) (hkj : k ≠ j) (inside : (b (k+1), b (k+2)) ∈ Λ k) :
      LegWalk Λ m i (k :: l) (b + Pi.single j 1)

namespace LegWalk

variable {Λ : Fin 3 → YoungDiagram} {m b c : Box} {i j k : Fin 3} {l : List (Fin 3)}

/-- Every endpoint dominates the initial box in each coordinate. -/
theorem le (h : LegWalk Λ m i l b) : m ≤ b := by
  induction h with
  | nil => exact le_rfl
  | step _ _ _ _ _ ih => exact ih.trans (le_add_of_nonneg_right zero_le)

private theorem add_row (h : LegWalk Λ m i l b) (hi : k ≠ i) (hj : j ≠ i) (hkj : k ≠ j)
    {n : ℕ} (hc : ∀ (d : ℕ), d < n →
      ((b + Pi.single j d : Box) (k+1), (b + Pi.single j d : Box) (k+2)) ∈ Λ k) :
    LegWalk Λ m i (List.replicate n k ++ l) (b + Pi.single j n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Pi.single_add, ← add_assoc]
    exact .step (ih fun d hd => hc d (by omega)) hi hj hkj (hc n (by omega))

/-- The two transverse motions exactly realize the prescribed assignment. -/
theorem of_slice (h : LegSlice Λ m i c) : LegWalk Λ m i (LegSlice.batch m i c).particles c := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := fin_three_add i
  let x := c (i+1)-m (i+1)
  let y := c (i+2)-m (i+2)
  have hcol : LegWalk Λ m i (List.replicate y (i+1)) (m + Pi.single (i+2) y) := by
    rw [← List.append_nil (List.replicate y (i+1))]
    apply add_row .nil v5 v6 (Ne.symm v7)
    intro d hd
    simp [v1, v2, Ne.symm v6, YoungDiagram.mem_iff_lt_colLen]
    have := h.lengths.2
    unfold y at hd
    omega
  have end_eq : m + Pi.single (i+2) y + Pi.single (i+1) x = c := by
    funext r
    have hx : m (i+1) ≤ c (i+1) := h.le (i+1)
    have hy : m (i+2) ≤ c (i+2) := h.le (i+2)
    have hr := (exists_fin_three i (p := fun q => r = q)).mp ⟨r, rfl⟩
    rcases hr with hr | hr | hr <;> rw [hr] <;>
      simp [v7, Ne.symm v5, Ne.symm v6, Ne.symm v7, x, y, h.axis] <;> omega
  change LegWalk Λ m i (List.replicate x (i+2) ++ List.replicate y (i+1)) c
  rw [← end_eq]
  apply add_row hcol v6 v5 v7
  intro d hd
  simp [v3, v4, Ne.symm v5, Ne.symm v6, Ne.symm v7, YoungDiagram.mem_iff_lt_rowLen]
  have := h.lengths.1
  unfold x at hd
  omega

end LegWalk

end W1Infinity.Degenerate
