module

public import W1Infinity.Boxes.Octants.OctantImage
public import W1Infinity.Boxes.Octants.OctantFlags
public import W1Infinity.Boxes.Octants.OctantConvolution

/-!
# The transposed system as flags in a plane

Compose transport along representatives with the projection
to surviving coordinates. Its kernel consists of the differences
of intersecting indices. The choice of representatives disappears
after passing to those coordinates.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Triples

variable {G : Type*} [Fintype G] {g : G → Exponent} {K : Type*} [Field K] {m : Exponent}

open Module Submodule Points
open scoped Classical

/-- The upper subspace is the sum-zero space on the nonempty slabs. -/
def upper (g : G → Exponent) (K : Type*) [Field K] (p : Point) : Submodule K (Fin 3 → K) :=
  differences K (active (slab g p))

/-- The lower subspace is spanned by differences of intersecting slab indices. -/
def lower (g : G → Exponent) (K : Type*) [Field K] (p : Point) : Submodule K (Fin 3 → K) :=
  relations K (slab g p)

/-- The flags in the plane of sum zero determined by the slab data. -/
abbrev PlaneFlags (g : G → Exponent) (K : Type*) [Field K] := Flags (upper g K) (lower g K)

namespace Adapted

variable (A : Adapted g m K) (hm : ∀ j, g j ≤ m)
  {f : Point → Fin 3 → G} (hf : ∀ p, Represents (slab g p) (f p))

include hm hf in
/-- A projected representative is zero precisely for a sum of relations. -/
theorem transport_kernel (p : Point) {x : Fin 3 → K} (hx : x ∈ upper g K p) :
    A.project p (push K (f p) x) = 0 ↔ x ∈ lower g K p := by
  have he := (hf p).mem K hx
  rw [A.project_kernel hm p (differences_mono K (Set.subset_univ _) he)]
  exact (hf p).kernel K hx

include hm hf in
/-- Transport and projection realize every valid tuple and only valid tuples. -/
theorem transport_image (p : Point) (x : Option A.index → K) :
    Valid A.grading.trans (rev p) x ↔ ∃ y ∈ upper g K p, A.project p (push K (f p) y) = x := by
  constructor
  · intro hx
    obtain ⟨hs, hr⟩ := (A.valid_iff p x).mp hx
    obtain ⟨y, hy, he⟩ := (hf p).onto K hr
    have hz := (A.project_kernel hm p
      (differences_mono K (Set.subset_univ _) (internal_le K _ he))).mpr he
    rw [map_sub, A.project_reconstruct p hs, sub_eq_zero] at hz
    exact ⟨y, hy, hz⟩
  · rintro ⟨y, hy, rfl⟩
    exact A.valid_project hm p ((hf p).mem K hy)

include hm hf in
/-- Changing representatives on a larger set does not affect the surviving coordinates. -/
theorem transport_restrict {p q : Point} (h : p ≤ q) (x : Fin 3 → K) (hx : x ∈ upper g K p) :
    mask A.grading.trans.col (rev q) (A.project p (push K (f p) x)) = A.project q (push K (f q) x) := by
  have he := (hf p).change K (hf q) (slab_mono g h) hx
  have hz := (A.project_kernel hm q
    (differences_mono K (Set.subset_univ _) (internal_le K _ he))).mpr he
  rw [map_sub, sub_eq_zero] at hz
  exact (A.project_restrict h _).trans hz

/-- The quotient presentation of the tag zero slice. -/
def chart (hm : ∀ j, g j ≤ m) (hf : ∀ p, Represents (slab g p) (f p)) :
    Chart A.grading.trans (upper g K) (lower g K) where
  linear p := (A.project p).comp (push K (f p))
  le p := relations_le K (slab g p)
  mono _ _ h := differences_mono K (active_mono g h)
  kernel p _ hx := A.transport_kernel hm hf p hx
  image := A.transport_image hm hf
  restrict := A.transport_restrict hm hf

variable [Nonempty G]

/-- The tag zero part of the transposed system consists of plane flags. -/
def flagsEquiv (hm : ∀ j, g j ≤ m) (n : ℕ) : PlaneFlags g K n ≃ Slice A.grading.trans 0 n :=
  (A.chart hm (fun p => (representatives (slab g p)).choose_spec)).equiv n

include A hm in
/-- Over finite fields these flags form a finite set in every size. -/
theorem finite_flags [Finite K] (n : ℕ) : Finite (PlaneFlags g K n) := by
  have := finite_slice (w := A.grading.trans) rfl 0 n
  exact Finite.of_equiv _ (A.flagsEquiv hm n).symm

include hm in
/-- The full transpose count in terms of ordinary lower sets and flags. -/
theorem transpose_count [Finite K] (n : ℕ) :
    Nat.card (A.grading.trans.Graded n n) = ∑ s ∈ Finset.antidiagonal n,
      Nat.card (Lower (fun _ => True) s.1) * Nat.card (PlaneFlags g K s.2) := by
  rw [A.convolution]
  exact Finset.sum_congr rfl fun s _ => congrArg (_ * ·) (Nat.card_congr (A.flagsEquiv hm s.2).symm)

end Adapted

end VertexAlgebraTools.Octant
