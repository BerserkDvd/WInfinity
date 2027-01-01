module

public import W1Infinity.Boxes.Octants.PointCover

/-!
# Comparing the two spaces of differences

Each round trip replaces a point by one in the same set,
or an index by one for an intersecting set. The resulting
errors are exactly the subspaces we divide out.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Points

open Submodule
open scoped Classical

variable (K : Type*) [Field K] {G I : Type*} [Fintype I] [Fintype G] {S : I → Set G} {f : I → G} {g : G → I}

/-- Choosing different representatives changes a vector by internal differences. -/
theorem Represents.change {T : I → Set G} {u : I → G} (hf : Represents S f) (hu : Represents T u)
    (hle : S ≤ T) {x : I → K} (hx : x ∈ differences K (active S)) :
    push K f x - push K u x ∈ internal K T := by
  refine push_sub_mem (s := active S) ?_ hx
  intro i hi
  have h := hle i (hf i hi)
  exact le_internal K T i (edge_mem K h (hu i ⟨_, h⟩))

/-- On indices the composite agrees with the identity modulo the relations. -/
theorem round_indices (hf : Represents S f) (hg : Assigns S g)
    {x : I → K} (hx : x ∈ differences K (active S)) :
    push K g (push K f x) - x ∈ relations K S := by
  rw [push_push]
  have h (i) (hi : i ∈ active S) : edge K ((g ∘ f) i) (id i) ∈ relations K S :=
    relation K S ⟨f i, hg _ ⟨i, hf i hi⟩, hf i hi⟩
  simpa only [push_id] using push_sub_mem h hx

/-- On points the composite agrees with the identity modulo internal differences. -/
theorem round_points (hf : Represents S f) (hg : Assigns S g)
    {x : G → K} (hx : x ∈ differences K (covered S)) :
    push K f (push K g x) - x ∈ internal K S := by
  rw [push_push]
  have h (j) (hj : j ∈ covered S) : edge K ((f ∘ g) j) (id j) ∈ internal K S :=
    le_internal K S (g j) (edge_mem K (hf _ ⟨j, hg j hj⟩) (hg j hj))
  simpa only [push_id] using push_sub_mem h hx

/-- A vector maps to internal differences exactly when it is a sum of relations. -/
theorem Represents.kernel [Nonempty I] (hf : Represents S f)
    {x : I → K} (hx : x ∈ differences K (active S)) :
    push K f x ∈ Points.internal K S ↔ x ∈ Points.relations K S := by
  obtain ⟨u, hu⟩ := assignments S
  refine ⟨fun h => ?_, fun h => hf.relations K h⟩
  have he : push K u (push K f x) ∈ Points.relations K S := hu.internal K h
  simpa using (Points.relations K S).sub_mem he (round_indices K hf hu hx)

/-- Every sum-zero vector on the union comes from the indices modulo internal differences. -/
theorem Represents.onto [Nonempty I] (hf : Represents S f)
    {x : G → K} (hx : x ∈ differences K (covered S)) :
    ∃ y ∈ differences K (active S), push K f y - x ∈ Points.internal K S := by
  obtain ⟨u, hu⟩ := assignments S
  exact ⟨_, hu.mem K hx, round_points K hf hu hx⟩

end VertexAlgebraTools.Points
