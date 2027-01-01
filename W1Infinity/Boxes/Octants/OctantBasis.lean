module

public import W1Infinity.Boxes.Octants.OctantDifferences
public import VertexAlgebraTools.Algebra.IndexedBasis

/-!
# A basis adapted to all octants

The basis carries one multidegree per vector. Keep just the
vectors whose degrees are below a given bound to recover the
differences of points satisfying that bound.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Octant

open Module Submodule Triples

variable {G : Type*} [Fintype G] {g : G → Exponent} {m : Exponent} {K : Type*} [Field K]

/-- A basis of the zero-sum space, with the degrees where vectors appear. -/
structure Adapted (g : G → Exponent) (m : Exponent) (K : Type*) [Field K] where
  index : Type
  finite : Fintype index
  degree : index → Exponent
  basis : Basis index K (differences K (Set.univ : Set G))
  bound : ∀ j, degree j ≤ m
  span_eq : ∀ b, span K {v : G → K | ∃ j, degree j ≤ b ∧ (basis j).val = v} = space g K b

attribute [instance] Adapted.finite

/-- Existence for any finite family of compatible points inside the chosen cube. -/
theorem adapted_exists (K : Type*) [Field K] (h : Compatible g) (hm : ∀ j, g j ≤ m) :
    Nonempty (Adapted g m K) := by
  obtain ⟨L, hL⟩ := split g K h
  have ht : (Finset.Iic m).sup L = differences K (Set.univ : Set G) := by
    rw [(hL m).1, space, show {j | g j ≤ m} = Set.univ from Set.eq_univ_of_forall hm]
  obtain ⟨A, _, d, B, hd, hB⟩ := (hL m).2.basis ht
  have he (j) : d j ≤ m := Finset.mem_Iic.mp (hd j)
  refine ⟨⟨A, inferInstance, d, B, he, fun b => ?_⟩⟩
  have e := hB (Finset.Iic (b ⊓ m)) (Finset.Iic_subset_Iic.mpr inf_le_right)
  rw [(hL _).1, space] at e
  simpa only [space, Finset.mem_Iic, le_inf_iff, he, hm, and_true] using e

namespace Adapted

variable (A : Adapted g m K)

/-- Each row is supported below its own degree. -/
theorem support (j : A.index) (i : G) (h : (A.basis j).val i ≠ 0) : g i ≤ A.degree j := by
  have hj : (A.basis j).val ∈ space g K (A.degree j) := by
    rw [← A.span_eq]
    exact subset_span ⟨j, le_rfl, rfl⟩
  by_contra he
  exact h (hj.1 i he)

/-- One zero row makes the presentation matrix square. -/
theorem card [Nonempty G] : Fintype.card G = Fintype.card (Option A.index) := by
  classical
  let f : (G → K) →ₗ[K] K := {
    toFun := fun x => ∑ i, x i
    map_add' := by simp [Finset.sum_add_distrib]
    map_smul' := by simp [Finset.mul_sum] }
  have hf : Function.Surjective f := by
    obtain ⟨i⟩ := ‹Nonempty G›
    exact fun r => ⟨Pi.single i r, by simp [f, Pi.single_apply]⟩
  have hk : LinearMap.ker f = differences K (Set.univ : Set G) := by
    ext x
    rw [LinearMap.mem_ker, mem_differences]
    simp [f]
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, hk, finrank_top, finrank_self, finrank_eq_card_basis A.basis, finrank_pi] at h
  rw [Fintype.card_option, add_comm, h]

end Adapted

end VertexAlgebraTools.Octant
