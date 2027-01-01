module

public import W1Infinity.Boxes.Octants.OctantSlabs

/-!
# Image of the surviving basis coordinates

The transposed row at a generator reads the corresponding
coordinate of the reconstructed vector. Reconstructing after
projection changes a vector only by internal differences.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples

variable {G : Type*} [Fintype G] {g : G → Exponent} {K : Type*} [Field K] {m : Exponent}

open Module Submodule Points
open scoped Classical

namespace Adapted

variable (A : Adapted g m K)

/-- The free slot is absent at every untagged degree. -/
theorem free_absent (p : Point) : ¬ Reaches (A.grading.trans.col none) (rev p) := by
  intro h
  have he : (-tag) none = 0 := (reaches_iff.mp h).1
  rw [free_tag] at he
  omega

/-- The result of projection has the required support. -/
theorem project_supported (p : Point) (x : G → K) :
    Supported A.grading.trans.col (rev p) (A.project p x) := fun _ h => ite_eq_right h

/-- For a supported tuple the projection of its reconstruction is the original tuple. -/
theorem project_reconstruct (p : Point) {x : Option A.index → K}
    (hx : Supported A.grading.trans.col (rev p) x) : A.project p (A.reconstruct x).val = x := by
  funext i
  by_cases hi : Reaches (A.grading.trans.col i) (rev p)
  · cases i with
    | none => exact (A.free_absent p hi).elim
    | some j => exact (ite_eq_left hi).trans (A.coordinates_reconstruct x j)
  · exact (ite_eq_right hi).trans (hx i hi).symm

/-- The active equations are precisely vanishing off the union of the slabs. -/
theorem valid_iff (p : Point) (x : Option A.index → K) :
    Valid A.grading.trans (rev p) x ↔ Supported A.grading.trans.col (rev p) x ∧
      (A.reconstruct x).val ∈ differences K (covered (slab g p)) := by
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, (A.reconstruct x).property.2⟩, ?_⟩
  · intro j hj
    rw [← A.transpose_row]
    exact h j (Classical.byContradiction fun he => hj ((excluded_row j p).mp he))
  · intro h j hj
    rw [A.transpose_row]
    exact h.1 j fun he => (excluded_row j p).mpr he hj

/-- A vector supported on the union projects to a valid tuple. -/
theorem valid_project (hm : ∀ j, g j ≤ m) (p : Point) {x : G → K}
    (hx : x ∈ differences K (covered (slab g p))) : Valid A.grading.trans (rev p) (A.project p x) := by
  have hs := A.project_supported p x
  refine (A.valid_iff p _).mpr ⟨hs, ?_⟩
  let y := A.reconstruct (A.project p x)
  have he : y.val - x ∈ internal K (slab g p) := by
    apply (A.project_kernel hm p ((differences K Set.univ).sub_mem y.property
      (differences_mono K (Set.subset_univ _) hx))).mp
    rw [map_sub, show A.project p y.val = A.project p x from A.project_reconstruct p hs, sub_self]
  have h := (differences K (covered (slab g p))).add_mem (internal_le K _ he) hx
  simpa only [sub_add_cancel] using h

/-- Projections are compatible with restriction in increasing point order. -/
theorem project_restrict {p q : Point} (h : p ≤ q) (x : G → K) :
    mask A.grading.trans.col (rev q) (A.project p x) = A.project q x :=
  mask_mask _ (reaches_rev.mpr h) _

end Adapted

end VertexAlgebraTools.Octant
