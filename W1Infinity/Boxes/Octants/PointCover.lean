module

public import W1Infinity.Boxes.Octants.PointTransport
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Differences for a finite cover

Each nonempty set supplies a point. Two indices are related
when the sets intersect. Transport along representatives takes
these relations to sums of internal differences.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Points

open Submodule
open scoped Classical

variable (K : Type*) [Field K] {G I : Type*} [Fintype I] [Fintype G] (S : I → Set G)

/-- Indices of the nonempty sets. -/
def active (S : I → Set G) : Set I := {i | (S i).Nonempty}

/-- The set of covered points. -/
def covered (S : I → Set G) : Set G := {x | ∃ i, x ∈ S i}

/-- The space of differences internal to the sets. -/
def internal : Submodule K (G → K) := ⨆ i, differences K (S i)

/-- Relations between indices of intersecting sets. -/
def relations : Submodule K (I → K) :=
  span K {x | ∃ i j, (S i ∩ S j).Nonempty ∧ edge K i j = x}

omit [Fintype G] [Fintype I] in
/-- Every pair of intersecting sets contributes a relation. -/
theorem relation {i j : I} (h : (S i ∩ S j).Nonempty) : edge K i j ∈ relations K S :=
  subset_span ⟨i, j, h, rfl⟩

omit [Fintype G] in
/-- All relations belong to the sum-zero space on active indices. -/
theorem relations_le : relations K S ≤ differences K (active S) := by
  rw [relations, span_le]
  rintro _ ⟨i, j, ⟨u, hu, hv⟩, rfl⟩
  exact edge_mem K ⟨u, hu⟩ ⟨u, hv⟩

omit [Fintype I] in
/-- Each internal difference space belongs to their sum. -/
theorem le_internal (i : I) : differences K (S i) ≤ internal K S := le_iSup (differences K ∘ S) i

omit [Fintype I] in
/-- All internal differences are supported on the union. -/
theorem internal_le : internal K S ≤ differences K (covered S) :=
  iSup_le fun i => differences_mono K (fun _ h => ⟨i, h⟩)

/-- Representatives of all nonempty sets, arbitrary elsewhere. -/
def Represents (S : I → Set G) (f : I → G) : Prop := ∀ i ∈ active S, f i ∈ S i

/-- Assignment of covered points to sets containing them. -/
def Assigns (S : I → Set G) (g : G → I) : Prop := ∀ j ∈ covered S, j ∈ S (g j)

omit [Fintype G] [Fintype I] in
/-- Representatives exist if the underlying point set is nonempty. -/
theorem representatives [Nonempty G] : ∃ f, Represents S f := by
  have h (i) : ∃ x, i ∈ active S → x ∈ S i := by
    by_cases hi : i ∈ active S
    · exact ⟨hi.choose, fun _ => hi.choose_spec⟩
    · exact ⟨Classical.arbitrary _, fun he => (hi he).elim⟩
  exact Classical.axiomOfChoice h

omit [Fintype G] [Fintype I] in
/-- Assignments exist if there is at least one index. -/
theorem assignments [Nonempty I] : ∃ g, Assigns S g := by
  have h (j) : ∃ i, j ∈ covered S → j ∈ S i := by
    by_cases hj : j ∈ covered S
    · obtain ⟨i, hi⟩ := hj
      exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.arbitrary _, fun he => (hj he).elim⟩
  exact Classical.axiomOfChoice h

variable {S} {f : I → G} {g : G → I}

/-- Representatives transport to the union. -/
theorem Represents.mem (h : Represents S f) {x : I → K} (hx : x ∈ differences K (active S)) :
    push K f x ∈ differences K (covered S) :=
  push_mem (f := f) (t := covered S) (fun i hi => ⟨i, h i hi⟩) hx

/-- Assignment transports to the active indices. -/
theorem Assigns.mem (h : Assigns S g) {x : G → K} (hx : x ∈ differences K (covered S)) :
    push K g x ∈ differences K (active S) :=
  push_mem (f := g) (t := active S) (fun j hj => ⟨j, h j hj⟩) hx

/-- Pass through a common point to split a relation into internal differences. -/
theorem Represents.relations (h : Represents S f) :
    Points.relations K S ≤ (internal K S).comap (push K f) := by
  rw [Points.relations, span_le]
  rintro _ ⟨i, j, ⟨u, hu, hv⟩, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, push_edge, ← edge_add K _ u]
  exact add_mem (le_internal K S i (edge_mem K (h i ⟨u, hu⟩) hu))
    (le_internal K S j (edge_mem K hv (h j ⟨u, hv⟩)))

omit [Fintype I] in
/-- Pass through a common set to express an internal difference by relations. -/
theorem Assigns.internal (h : Assigns S g) :
    Points.internal K S ≤ (relations K S).comap (push K g) := by
  apply iSup_le
  intro i
  apply differences_le
  intro u hu v hv
  rw [Submodule.mem_comap, push_edge, ← edge_add K _ i]
  exact add_mem (relation K S ⟨u, h u ⟨i, hu⟩, hu⟩) (relation K S ⟨v, hv, h v ⟨i, hv⟩⟩)

end VertexAlgebraTools.Points
