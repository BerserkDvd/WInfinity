module

public import W1Infinity.Boxes.Faces.PlanePatterns

/-!
# Reading dimensions and labels from a flag

Comparable lines are equal. A forced direction pins the
common value of the component, so different forces on a
component cannot occur.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Plane

open Octant Module
open scoped Classical

/-- Flags in the sum-zero plane with specified upper and lower directions. -/
abbrev Bounded (N M : Point → Fin 3 → Prop) (K : Type*) [Field K] :=
  Flags (fun p => ceiling K (N p)) (fun p => floor K (M p))

/-- Patterns with a line on every component, including forced components. -/
abbrev Decorated (N M : Point → Fin 3 → Prop) (K : Type*) [Field K] (n : ℕ) :=
  Σ d : Pattern N M n, Labels N M K d.val

variable {N M : Point → Fin 3 → Prop} {n : ℕ} {K : Type*} [Field K] (L : Bounded N M K n)

/-- Absolute dimensions before subtracting the lower bounds. -/
def dims (p : Point) := finrank K (L.val p)

/-- The upper bound ensures that every subspace lies in the plane. -/
theorem in_plane (p : Point) : L.val p ≤ plane K :=
  ((le_ceiling K _ _).mp (L.property.2.1 p).2).1

/-- At a site of dimension one we have a line. -/
def siteLine (x : Site (dims L)) : Line K := ⟨L.val x.val, in_plane L _, x.property⟩

/-- The line is constant on a component. -/
def readLine : Component (dims L) → Line K :=
  Quot.lift (siteLine L) (fun _ _ h => line_eq K (L.property.1 h))

/-- Any forced direction agrees with the value read on the component. -/
theorem forced (c : Component (dims L)) (i : Fin 3) (h : Forces N M (dims L) c i) :
    readLine L c = axis K i := by
  obtain ⟨x, rfl, hx|hx⟩ := h
  · exact line_eq K (((le_ceiling K _ _).mp (L.property.2.1 x.val).2).2 i hx)
  · exact (line_eq K (((floor_le K _ _).mp (L.property.2.1 x.val).1) i hx)).symm

/-- All the dimension, support and consistency rules hold. -/
theorem allowed : Allowed N M n (dims L) where
  mono _ _ h := Submodule.finrank_mono (L.property.1 h)
  bound p := rank_le K (in_plane L p)
  below p i hi := (Submodule.finrank_mono
    (((le_ceiling K _ _).mp (L.property.2.1 p).2).2 i hi)).trans_eq (axis K i).property.2
  above p i hi := (axis K i).property.2.symm.trans_le (Submodule.finrank_mono
    (((floor_le K _ _).mp (L.property.2.1 p).1) i hi))
  consistent c i j hi hj := axis_injective K ((forced L c i hi).symm.trans (forced L c j hj))
  size := by
    have ht := L.property.2.2
    simpa only [dims, rank_floor] using ht

/-- Read the complete decoration of a flag. -/
def read : Decorated N M K n := ⟨⟨_, allowed L⟩, readLine L, forced L⟩

end VertexAlgebraTools.Plane
