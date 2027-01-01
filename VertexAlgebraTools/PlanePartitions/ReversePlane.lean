module

public import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Max

/-!
# Reverse plane partitions

A filling is extended by zero to integer coordinates so the formula
on a diagonal does not need boundary terms. The monotonicity conditions
are imposed at cells of the diagram.
-/

@[expose] public section

namespace VertexAlgebraTools.ReversePlane

/-- Arrays of natural numbers on `ℤ × ℤ`. Fillings of a diagram are extended by zero (`Valid.outside`). -/
abbrev Grid := ℤ → ℤ → ℕ

/-- Membership using integer coordinates. -/
def Inside (D : YoungDiagram) (x y : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ (x.toNat, y.toNat) ∈ D

/-- The lower bound of an entry: the larger one of its two predecessors. -/
def lower (t : Grid) (x y : ℤ) := max (t (x-1) y) (t x (y-1))

/-- Upper bound at a cell with both successors in the diagram. -/
def upper (t : Grid) (x y : ℤ) := min (t (x+1) y) (t x (y+1))

/-- Weak increase in both coordinates within the shape. -/
structure Valid (D : YoungDiagram) (t : Grid) : Prop where
  outside : ∀ x y, ¬Inside D x y → t x y = 0
  bound : ∀ x y, Inside D x y → lower t x y ≤ t x y

/-- Reverse plane partitions with a fixed shape. -/
abbrev RPP (D : YoungDiagram) := {t // Valid D t}

/-- D is obtained from B by adding one corner at (i,j). -/
structure Corner (D B : YoungDiagram) (i j : ℕ) : Prop where
  absent : (i, j) ∉ B
  cells : D.cells = insert (i, j) B.cells

variable {D B : YoungDiagram} {i j : ℕ} {x y : ℤ} {t : Grid}

/-- Nonnegative integer coordinates agree with diagram membership. -/
@[simp] theorem inside_nat (D : YoungDiagram) (i j : ℕ) : Inside D i j ↔ (i, j) ∈ D := by simp [Inside]

/-- The two successor inequalities give the upper bound. -/
theorem Valid.below (h : Valid D t) (hx : Inside D (x+1) y) (hy : Inside D x (y+1)) :
    t x y ≤ upper t x y := by
  have e := h.bound _ _ hx
  have f := h.bound _ _ hy
  simp only [lower, add_sub_cancel_right, max_le_iff] at e f
  exact le_min e.1 f.2

namespace Corner

variable (c : Corner D B i j)
include c

/-- Membership splits into the corner and the smaller diagram. -/
theorem mem (u v : ℕ) : (u, v) ∈ D ↔ (u = i ∧ v = j) ∨ (u, v) ∈ B := by
  rw [← YoungDiagram.mem_cells, c.cells, Finset.mem_insert, Prod.mk.injEq, YoungDiagram.mem_cells]

/-- The corner belongs to the larger diagram. -/
theorem has : (i, j) ∈ D := (c.mem i j).mpr (.inl ⟨rfl, rfl⟩)

/-- The same split holds in integer coordinates. -/
theorem inside : Inside D x y ↔ (x = i ∧ y = j) ∨ Inside B x y := by
  unfold Inside
  rw [c.mem]
  constructor
  · rintro ⟨hx, hy, h|h⟩
    · exact .inl (by omega)
    · exact .inr ⟨hx, hy, h⟩
  · rintro (⟨rfl, rfl⟩|⟨hx, hy, h⟩)
    · exact ⟨by omega, by omega, .inl (by omega)⟩
    · exact ⟨hx, hy, .inr h⟩

/-- The corner is the only cell `(x, y)` of the diagram with `x ≥ i` and `y ≥ j`. -/
theorem maximal (h : Inside D x y) (hi : i ≤ x) (hj : j ≤ y) : x = i ∧ y = j := by
  rcases c.inside.mp h with e | e
  · exact e
  · exact (c.absent (B.up_left_mem (by omega) (by omega) e.2.2)).elim

/-- Every nonnegative position northwest of the corner lies in the diagram. -/
theorem earlier (hx : 0 ≤ x) (hy : 0 ≤ y) (hi : x ≤ i) (hj : y ≤ j) : Inside D x y :=
  ⟨hx, hy, D.up_left_mem (by omega) (by omega) c.has⟩

/-- Deleting the corner decreases the number of cells by one. -/
theorem card : D.card = B.card + 1 := by
  change D.cells.card = B.cells.card + 1
  rw [c.cells, Finset.card_insert_of_notMem c.absent]

end Corner

/-- A nonempty diagram has a removable corner. -/
theorem exists_corner (h : D.cells.Nonempty) : ∃ B i j, Corner D B i j := by
  obtain ⟨⟨i, j⟩, hp, hm⟩ := Finset.exists_max_image D.cells (fun p => p.1 + p.2) h
  let B : YoungDiagram := ⟨D.cells.erase (i, j), by
    intro y x hxy hy
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    refine Finset.mem_erase.mpr ⟨?_, D.isLowerSet hxy hy⟩
    intro hx
    subst x
    have e := hm _ hy
    have h₁ : i ≤ y.1 := hxy.1
    have h₂ : j ≤ y.2 := hxy.2
    exact hne (Prod.ext (by dsimp at e; omega) (by dsimp at e; omega))⟩
  exact ⟨B, i, j, Finset.notMem_erase _ _, (Finset.insert_erase hp).symm⟩

end VertexAlgebraTools.ReversePlane
