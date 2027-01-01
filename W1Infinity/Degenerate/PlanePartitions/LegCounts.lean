module

public import W1Infinity.Degenerate.PlanePartitions.LegSlice

/-!
# A step removes the assigned cells

In the plane of each diagram record the cells still above the projected
path point. A step parallel to its cylinder changes nothing. A transverse
step removes one row or column segment, counted by the list of particles.
-/

@[expose] public section

namespace W1Infinity.Degenerate.LegSlice

open VertexAlgebraTools BoxSet

/-- The quadrant still to be traversed, in diagram coordinates. -/
def quadrantCells (D : YoungDiagram) (x y : ℕ) : Finset (ℕ × ℕ) :=
  D.cells.filter fun p => x ≤ p.1 ∧ y ≤ p.2

private theorem row (D : YoungDiagram) (x y : ℕ) :
    (quadrantCells D x y).card = (D.rowLen x - y) + (quadrantCells D (x+1) y).card := by
  let A : Finset (ℕ × ℕ) := {x} ×ˢ Finset.Ico y (D.rowLen x)
  have e : quadrantCells D x y = A ∪ quadrantCells D (x+1) y := by
    ext ⟨a, b⟩
    simp only [quadrantCells, A, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, YoungDiagram.mem_iff_lt_rowLen]
    by_cases h : a = x
    · subst a
      omega
    · omega
  have hd : Disjoint A (quadrantCells D (x+1) y) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    have e := Finset.mem_singleton.mp (Finset.mem_product.mp ha).1
    exact (Nat.not_succ_le_self _) (e ▸ (Finset.mem_filter.mp hb).2.1)
  rw [e, Finset.card_union_of_disjoint hd]
  simp [A]

private theorem col (D : YoungDiagram) (x y : ℕ) :
    (quadrantCells D x y).card = (D.colLen y - x) + (quadrantCells D x (y+1)).card := by
  let A : Finset (ℕ × ℕ) := Finset.Ico x (D.colLen y) ×ˢ {y}
  have e : quadrantCells D x y = A ∪ quadrantCells D x (y+1) := by
    ext ⟨a, b⟩
    simp only [quadrantCells, A, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico, YoungDiagram.mem_iff_lt_colLen]
    by_cases h : b = y
    · subst b
      omega
    · omega
  have hd : Disjoint A (quadrantCells D x (y+1)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    have e := Finset.mem_singleton.mp (Finset.mem_product.mp ha).2
    exact (Nat.not_succ_le_self _) (e ▸ (Finset.mem_filter.mp hb).2.2)
  rw [e, Finset.card_union_of_disjoint hd]
  simp [A]

/-- Cells of the kth diagram remaining at a path point. -/
def remaining (Λ : Fin 3 → YoungDiagram) (m : Box) (k : Fin 3) : ℕ :=
  (quadrantCells (Λ k) (m (k+1)) (m (k+2))).card

variable {Λ : Fin 3 → YoungDiagram} {m c : Box} {i : Fin 3}

/-- Before taking any steps the whole diagram remains. -/
theorem remaining_zero (Λ : Fin 3 → YoungDiagram) (k : Fin 3) :
    remaining Λ 0 k = (Λ k).card := by
  simp [remaining, quadrantCells, YoungDiagram.card]

/-- Beyond the legs the remaining count vanishes. -/
theorem remaining_end (h : m ∉ (legs Λ).boxes) (k : Fin 3) : remaining Λ m k = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx, h₁, h₂⟩ := Finset.mem_filter.mp hx
  exact h ⟨k, (Λ k).up_left_mem h₁ h₂ (YoungDiagram.mem_cells _ |>.mp hx)⟩

/-- A step removes exactly the particles in its batch. -/
theorem count (h : LegSlice Λ m i c) : ∀ k : Fin 3,
    remaining Λ m k = (batch m i c).particles.count k + remaining Λ (m + Pi.single i 1) k := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := fin_three_add i
  have ⟨hx, hy⟩ := h.lengths
  rw [forall_fin_three i]
  simp [remaining, batch, List.count_replicate, v1, v2, v3, v4, v5, v6, v7,
    Ne.symm v7]
  constructor
  · rw [col (Λ (i+1)) (m (i+2)) (m i)]
    omega
  · rw [row (Λ (i+2)) (m i) (m (i+1))]
    omega

end W1Infinity.Degenerate.LegSlice
