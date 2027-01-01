module

public import W1Infinity.Boxes.Octants.PointTransport
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Three distinguished lines in a plane

In the plane of triples with sum zero, setting a coordinate
to zero gives the line through the difference of the other
two points. These lines are distinct even in characteristic two.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Plane

open Module Submodule Points
open scoped Classical

variable (K : Type*) [Field K]

/-- The plane of triples of sum zero. -/
def plane : Submodule K (Fin 3 → K) := differences K Set.univ

/-- The plane has dimension two. -/
theorem rank_plane : finrank K (plane K) = 2 := by
  let f : (Fin 3 → K) →ₗ[K] K := {
    toFun := fun x => ∑ i, x i
    map_add' := by simp [Finset.sum_add_distrib]
    map_smul' := by simp [Finset.mul_sum] }
  have hs : Function.Surjective f := fun y => ⟨Pi.single 0 y, by simp [f, Pi.single_apply]⟩
  have hk : LinearMap.ker f = plane K := by
    ext x
    simp [LinearMap.mem_ker, plane, mem_differences, f]
  have he := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, hk, finrank_top, finrank_self, finrank_pi, Fintype.card_fin] at he
  omega

/-- The lines in the plane. -/
abbrev Line := {L : Submodule K (Fin 3 → K) // L ≤ plane K ∧ finrank K L = 1}

/-- Each cyclic triple has distinct indices. -/
theorem cyclic (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by
  revert i
  decide

/-- These are all the indices. -/
theorem cases_three (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  revert i j
  decide

/-- The difference between the remaining points vanishes only at the omitted point. -/
theorem edge_zero (i j : Fin 3) : edge K (i+1) (i+2) j = 0 ↔ j = i := by
  obtain ⟨h₁, h₂, h⟩ := cyclic i
  rcases cases_three i j with he|he|he <;> subst j <;>
    simp [edge, unit, h₁, h₂, h, Ne.symm h, Ne.symm h₁, Ne.symm h₂]

/-- The distinguished line with a given vanishing coordinate. -/
def axis (i : Fin 3) : Line K :=
  ⟨K ∙ edge K (i+1) (i+2), (span_singleton_le_iff_mem _ _).mpr (edge_mem K (Set.mem_univ _) (Set.mem_univ _)),
    finrank_span_singleton (fun h => (cyclic i).1 ((edge_zero K i (i+1)).mp (congrFun h _)))⟩

/-- The distinguished line is exactly the sum-zero space on the other two coordinates. -/
theorem axis_eq (i : Fin 3) : (axis K i).val = differences K {j | j ≠ i} := by
  obtain ⟨h₁, h₂, -⟩ := cyclic i
  refine le_antisymm ((span_singleton_le_iff_mem _ _).mpr (edge_mem K h₁ h₂)) ?_
  apply differences_le
  intro a ha b hb
  have h : edge K (i+1) (i+2) ∈ (axis K i).val := mem_span_singleton_self _
  rcases (cases_three i a).resolve_left ha with he|he <;> subst a <;>
    rcases (cases_three i b).resolve_left hb with he|he <;> subst b
  · simp [edge]
  · exact h
  · rw [edge_reverse]; exact neg_mem h
  · simp [edge]

/-- The three distinguished lines are pairwise distinct. -/
theorem axis_injective : Function.Injective (axis K) := by
  intro i j he
  have h : edge K (i+1) (i+2) ∈ (axis K i).val := mem_span_singleton_self _
  rw [he, axis_eq] at h
  exact ((edge_zero K i j).mp (h.1 j (by simp))).symm

/-- A line contained in another line equals it. -/
theorem line_eq {L M : Line K} (h : L.val ≤ M.val) : L = M :=
  Subtype.ext (eq_of_le_of_finrank_eq h (L.property.2.trans M.property.2.symm))

end VertexAlgebraTools.Plane
