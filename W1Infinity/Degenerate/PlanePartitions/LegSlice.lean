module

public import W1Infinity.Boxes.Legs.LegSteps
public import W1Infinity.Degenerate.BosonSchedule

/-!
# Particle counts in one step past the legs

In the plane at the start of a step the complement of the three legs
in the remaining quadrant is a quadrant with vertex c. Its two offsets
are exactly the remaining lengths of a row and a column. To see this,
test each coordinate with the other one arbitrarily far out.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate

open VertexAlgebraTools BoxSet

/-- One step from m in direction i with remaining outside quadrant based at c. -/
structure LegSlice (Λ : Fin 3 → YoungDiagram) (m : Box) (i : Fin 3) (c : Box) : Prop where
  le : m ≤ c
  axis : c i = m i
  quadrant : ∀ b, m ≤ b → b i = m i → (c ≤ b ↔ b ∉ (legs Λ).boxes)

namespace LegSlice

variable {Λ : Fin 3 → YoungDiagram} {m c : Box} {i : Fin 3} (h : LegSlice Λ m i c)

include h in
/-- The vertex of the complementary quadrant is outside the legs. -/
theorem outside : c ∉ (legs Λ).boxes := (h.quadrant c h.le h.axis).mp le_rfl

include h in
private theorem at_pair (x y : ℕ) (hx : m (i+1) ≤ x) (hy : m (i+2) ≤ y) :
    c (i+1) ≤ x ∧ c (i+2) ≤ y ↔ (x, y) ∉ Λ i ∧
      (Λ (i+1)).colLen (m i) ≤ y ∧ (Λ (i+2)).rowLen (m i) ≤ x := by
  let b : Box := fun j => if j = i then m i else if j = i+1 then x else y
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := fin_three_add i
  have e := h.quadrant b ((forall_fin_three i).mpr (by simp [b, v5, v6, v7, hx, hy])) (by simp [b])
  rw [Pi.le_def, forall_fin_three i, mem_legs, exists_fin_three i, v1, v2, v3, v4,
    YoungDiagram.mem_iff_lt_colLen (μ := Λ (i+1)), YoungDiagram.mem_iff_lt_rowLen (μ := Λ (i+2))] at e
  simpa only [b, h.axis, v5, v6, v7, ite_true, ite_false, le_refl, true_and, not_or, not_lt] using e

include h in
/-- The offsets of the quadrant are determined by a row and a column length. -/
theorem lengths :
    c (i+1) = max (m (i+1)) ((Λ (i+2)).rowLen (m i)) ∧
    c (i+2) = max (m (i+2)) ((Λ (i+1)).colLen (m i)) := by
  have b := (h.at_pair _ _ (h.le _) (h.le _)).mp ⟨le_rfl, le_rfl⟩
  constructor
  · let x := max (m (i+1)) ((Λ (i+2)).rowLen (m i))
    let y := max (c (i+2)) ((Λ i).rowLen x)
    have e := h.at_pair x y (le_max_left _ _) ((h.le _).trans (le_max_left _ _))
    exact le_antisymm (e.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.not.mpr (not_lt.mpr (le_max_right _ _)),
      b.2.1.trans (le_max_left _ _), le_max_right _ _⟩).1 (max_le (h.le _) b.2.2)
  · let y := max (m (i+2)) ((Λ (i+1)).colLen (m i))
    let x := max (c (i+1)) ((Λ i).colLen y)
    have e := h.at_pair x y ((h.le _).trans (le_max_left _ _)) (le_max_left _ _)
    exact le_antisymm (e.mpr ⟨YoungDiagram.mem_iff_lt_colLen.not.mpr (not_lt.mpr (le_max_right _ _)),
      le_max_right _ _, b.2.2.trans (le_max_left _ _)⟩).2 (max_le (h.le _) b.2.1)

/-- A motion in one transverse coordinate is a particle of the other kind. -/
def batch (m : Box) (i : Fin 3) (c : Box) : Assignment where
  kind := i
  particles := List.replicate (c (i+1)-m (i+1)) (i+2) ++ List.replicate (c (i+2)-m (i+2)) (i+1)

end LegSlice

end W1Infinity.Degenerate
