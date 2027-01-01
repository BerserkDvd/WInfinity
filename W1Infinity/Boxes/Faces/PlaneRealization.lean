module

public import W1Infinity.Boxes.Faces.PlaneDecoration

/-!
# Realizing a dimension pattern

Take zero, the assigned line or the whole plane according
to the dimension. Equal dimensions one force agreement
across an inclusion. All other inclusions follow from size.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Plane

open Octant Module
open scoped Classical

variable {N M : Point → Fin 3 → Prop} {n : ℕ} {K : Type*} [Field K]
  (d : Pattern N M n) (l : Labels N M K d.val)

/-- The subspace assigned to one point. -/
def realize (p : Point) : Submodule K (Fin 3 → K) :=
  if h : d.val p = 1 then (l.val (component ⟨p, h⟩)).val else if d.val p = 0 then ⊥ else plane K

/-- At dimension zero take the zero subspace. -/
theorem realize_zero {p : Point} (h : d.val p = 0) : realize d l p = ⊥ := by simp [realize, h]

/-- At dimension one take the line of the component. -/
theorem realize_one {p : Point} (h : d.val p = 1) :
    realize d l p = (l.val (component ⟨p, h⟩)).val := dite_eq_left h

/-- At dimension two take the whole plane. -/
theorem realize_two {p : Point} (h : d.val p = 2) : realize d l p = plane K := by simp [realize, h]

/-- The assigned subspace has the prescribed dimension. -/
theorem rank_realize (p : Point) : finrank K (realize d l p) = d.val p := by
  have := d.property.bound p
  rcases (show d.val p = 0 ∨ d.val p = 1 ∨ d.val p = 2 by omega) with h|h|h
  · rw [realize_zero d l h, h]; simp
  · exact (congrArg (fun L : Submodule K (Fin 3 → K) => finrank K L) (realize_one d l h)).trans
      ((l.val _).property.2.trans h.symm)
  · rw [realize_two d l h, rank_plane, h]

/-- Every assigned subspace lies in the plane. -/
theorem realize_le (p : Point) : realize d l p ≤ plane K := by
  by_cases h : d.val p = 1
  · rw [realize_one d l h]; exact (l.val _).property.1
  · rw [realize, dite_eq_right h]
    split
    · exact bot_le
    · exact le_rfl

/-- Comparable points give nested subspaces. -/
theorem realize_mono : Monotone (realize d l) := by
  intro p q hpq
  have := d.property.mono hpq
  have := d.property.bound q
  by_cases hp : d.val p = 0
  · rw [realize_zero d l hp]; exact bot_le
  by_cases hq : d.val q = 2
  · rw [realize_two d l hq]; exact realize_le d l p
  have hp' : d.val p = 1 := by omega
  have hq' : d.val q = 1 := by omega
  have he : component (d := d.val) ⟨p, hp'⟩ = component ⟨q, hq'⟩ := component_eq hpq
  rw [realize_one d l hp', realize_one d l hq', he]

/-- Required lines are included. -/
theorem floor_realize (p : Point) : floor K (M p) ≤ realize d l p := by
  rw [floor_le]
  intro i hi
  have := d.property.above p i hi
  have := d.property.bound p
  by_cases h : d.val p = 2
  · rw [realize_two d l h]; exact (axis K i).property.1
  have he : d.val p = 1 := by omega
  rw [realize_one d l he, l.property _ i ⟨⟨p, he⟩, rfl, Or.inr hi⟩]

/-- Each vanishing-coordinate condition holds. -/
theorem realize_ceiling (p : Point) : realize d l p ≤ ceiling K (N p) := by
  rw [le_ceiling]
  refine ⟨realize_le d l p, ?_⟩
  intro i hi
  have := d.property.below p i hi
  by_cases h : d.val p = 0
  · rw [realize_zero d l h]; exact bot_le
  have he : d.val p = 1 := by omega
  rw [realize_one d l he, l.property _ i ⟨⟨p, he⟩, rfl, Or.inl hi⟩]

/-- The resulting flag has exactly the size of the pattern. -/
def make : Bounded N M K n :=
  ⟨realize d l, realize_mono d l, fun p => ⟨floor_realize d l p, realize_ceiling d l p⟩, by
    simp only [rank_realize, rank_floor]
    exact d.property.size⟩

end VertexAlgebraTools.Plane
