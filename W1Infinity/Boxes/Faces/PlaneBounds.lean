module

public import W1Infinity.Boxes.Faces.ThreeLines

/-!
# Upper and lower bounds on plane subspaces

Zero coordinates require containment in the corresponding
lines. A collection of required lines spans a space of dimension
the number of different indices, capped at two.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Plane

open Module Submodule Points
open scoped Classical

variable (K : Type*) [Field K]

/-- The upper space forbids each indicated coordinate. -/
def ceiling (N : Fin 3 → Prop) := differences K {i | ¬ N i}

/-- The lower space requires each indicated axis. -/
def floor (M : Fin 3 → Prop) : Submodule K (Fin 3 → K) := ⨆ i, ⨆ _ : M i, (axis K i).val

/-- The number of distinct indices, capped at two. -/
def base (M : Fin 3 → Prop) : ℕ :=
  if ∃ i j, M i ∧ M j ∧ i ≠ j then 2 else if ∃ i, M i then 1 else 0

/-- The upper condition as individual line inclusions. -/
theorem le_ceiling (N : Fin 3 → Prop) (L : Submodule K (Fin 3 → K)) :
    L ≤ ceiling K N ↔ L ≤ plane K ∧ ∀ i, N i → L ≤ (axis K i).val := by
  constructor
  · intro h
    refine ⟨h.trans (differences_mono K (Set.subset_univ _)), ?_⟩
    intro i hi
    rw [axis_eq]
    exact h.trans (differences_mono K (fun j hj he => hj (he.symm ▸ hi)))
  · rintro ⟨hp, h⟩ x hx
    refine ⟨fun i hi => ?_, (hp hx).2⟩
    have he := h i (Classical.byContradiction hi)
    rw [axis_eq] at he
    exact (he hx).1 i (by simp)

/-- The lower condition as individual line inclusions. -/
theorem floor_le (M : Fin 3 → Prop) (L : Submodule K (Fin 3 → K)) :
    floor K M ≤ L ↔ ∀ i, M i → (axis K i).val ≤ L := by
  simp only [floor, iSup_le_iff]

/-- Each subspace of the plane has dimension at most two. -/
theorem rank_le {L : Submodule K (Fin 3 → K)} (h : L ≤ plane K) : finrank K L ≤ 2 :=
  (finrank_mono h).trans_eq (rank_plane K)

/-- A subspace of full dimension is the plane. -/
theorem eq_plane {L : Submodule K (Fin 3 → K)} (h : L ≤ plane K) (he : finrank K L = 2) :
    L = plane K := eq_of_le_of_finrank_eq h (he.trans (rank_plane K).symm)

/-- The lower dimension depends only on the set of required indices. -/
theorem rank_floor (M : Fin 3 → Prop) : finrank K (floor K M) = base M := by
  have hp := (floor_le K M (floor K M)).mp le_rfl
  have h := rank_le K ((floor_le K M _).mpr fun i _ => (axis K i).property.1)
  unfold base
  split
  · rename_i hd
    obtain ⟨i, j, hi, hj, hn⟩ := hd
    have he : (axis K i).val < floor K M := by
      refine lt_of_le_not_ge (hp i hi) ?_
      intro ht
      exact hn (axis_injective K (line_eq K ((hp j hj).trans ht)).symm)
    have hl := finrank_lt_finrank_of_lt he
    rw [(axis K i).property.2] at hl
    omega
  · rename_i hd
    split
    · rename_i hs
      obtain ⟨i, hi⟩ := hs
      have he : floor K M = (axis K i).val := by
        refine le_antisymm ((floor_le K M _).mpr ?_) (hp i hi)
        intro j hj
        have : j = i := Classical.byContradiction fun hn => hd ⟨j, i, hj, hi, hn⟩
        rw [this]
      rw [he, (axis K i).property.2]
    · rename_i hs
      apply Submodule.finrank_eq_zero.mpr
      exact bot_unique ((floor_le K M _).mpr fun i hi => (hs ⟨i, hi⟩).elim)

end VertexAlgebraTools.Plane
