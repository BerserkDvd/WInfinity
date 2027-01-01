module

public import W1Infinity.Boxes.Counting.PTDiagrams
public import W1Infinity.Boxes.Faces.PlaneBinary

/-!
# The rules for the boxes from the sets of generators

A point `p` of `ℤ³` determines for every coordinate the set of the generators whose coordinate is at most `pᵢ`. The
sets that are not empty determine the coordinates that can occur, and two sets that intersect require the line of the
remaining index. This gives the two rules of `W1Infinity.Boxes.Counting.PTDiagrams`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.PT

open VertexAlgebraTools Octant Points Plane LegPoints

variable {Λ : Fin 3 → YoungDiagram} {m : ℕ}
  {K : Type*} [Field K] (h : Encloses Λ m)

/-- A pair of different indices is the transverse pair for some axis, in either order. -/
theorem pair_cases (a b : Fin 3) : a = b ∨ ∃ i, (a = i+1 ∧ b = i+2) ∨ (a = i+2 ∧ b = i+1) := by
  revert a b
  decide

include h

/-- The upper space is given by the negative-coordinate conditions. -/
theorem upper_eq (p : Point) :
    upper (pos (Λ := Λ) (m := m)) K p = ceiling K (Negative p) := by
  have he : active (slab (pos (Λ := Λ) (m := m)) p) = {i | ¬ Negative p i} :=
    Set.ext (active_iff h p)
  rw [upper, he, ceiling]

/-- The lower space is spanned by the lines for the missing indices. -/
theorem lower_eq (p : Point) :
    lower (pos (Λ := Λ) (m := m)) K p = Plane.floor K (Missing Λ p) := by
  let S := slab (pos (Λ := Λ) (m := m)) p
  apply le_antisymm
  · have he (i : Fin 3) (hi : (S (i+1) ∩ S (i+2)).Nonempty) :
        edge K (i+1) (i+2) ∈ Plane.floor K (Missing Λ p) := by
      have ht := (floor_le K (Missing Λ p) _).mp le_rfl i ((meet_iff h p i).mp hi)
      exact ht (Submodule.mem_span_singleton_self _)
    rw [lower, relations, Submodule.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    rcases pair_cases a b with heq|⟨i, ⟨rfl, rfl⟩|⟨rfl, rfl⟩⟩
    · simp [heq, edge]
    · exact he i hab
    · rw [edge_reverse]
      exact neg_mem (he i (Set.inter_comm _ _ ▸ hab))
  · rw [floor_le]
    intro i hi
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (relation K S ((meet_iff h p i).mpr hi))

/-- The plane flag conditions depend only on the three diagrams. -/
def flagEquiv (h : Encloses Λ m) (K : Type*) [Field K] (n : ℕ) :
    PlaneFlags (pos (Λ := Λ) (m := m)) K n ≃ Bounded Negative (Missing Λ) K n :=
  Equiv.cast (by
    unfold PlaneFlags Bounded
    rw [funext (upper_eq (K := K) h), funext (lower_eq (K := K) h)])

/-- Every size has finitely many flags over a finite field. -/
theorem finite_flags (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Finite (Bounded Negative (Missing Λ) K n) := by
  have := LegPoints.nonempty h
  obtain ⟨A⟩ := LegPoints.basis K h
  have := A.finite_flags bounded n
  exact Finite.of_equiv _ (flagEquiv h K n)

end W1Infinity.PT
