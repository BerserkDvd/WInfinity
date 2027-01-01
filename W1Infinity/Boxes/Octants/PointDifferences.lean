module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Differences of point vectors

The sum of the spaces on two intersecting sets is the whole
space on their union. For three supports the distributive law
holds provided pairwise intersections imply a triple intersection.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable (K : Type*) [Field K] {G : Type*} [Fintype G]

/-- Vectors of coordinate sum zero supported on a given set. -/
def differences (A : Set G) : Submodule K (G → K) where
  carrier := {x | (∀ i, i ∉ A → x i = 0) ∧ ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h, hx⟩ ⟨k, hy⟩
    exact ⟨fun i hi => by simp [h i hi, k i hi], by simp [Finset.sum_add_distrib, hx, hy]⟩
  smul_mem' := by
    rintro r x ⟨h, hx⟩
    exact ⟨fun i hi => by simp [h i hi], by simp [← Finset.mul_sum, hx]⟩

variable {K} {A B C : Set G} {x : G → K}

/-- Unpack the support and the single linear equation. -/
theorem mem_differences :
    x ∈ differences K A ↔ (∀ i, i ∉ A → x i = 0) ∧ ∑ i, x i = 0 := Iff.rfl

variable (K)

/-- Enlarging the support. -/
theorem differences_mono (h : A ⊆ B) : differences K A ≤ differences K B :=
  fun _ hx => ⟨fun i hi => hx.1 i (fun ha => hi (h ha)), hx.2⟩

/-- No vector other than zero is supported on the empty set. -/
theorem differences_empty : differences K (∅ : Set G) = ⊥ := by
  apply bot_unique
  exact fun x hx => show x = 0 from funext fun i => hx.1 i (by simp)

/-- The difference of two point vectors is in the space whenever both points are present. -/
theorem single_sub_mem [DecidableEq G] {j k : G} (hj : j ∈ A) (hk : k ∈ A) (c : K) :
    (Pi.single j c : G → K) - Pi.single k c ∈ differences K A := by
  refine ⟨fun i hi => ?_, ?_⟩
  · have h : i ≠ j := fun e => hi (e ▸ hj)
    have h' : i ≠ k := fun e => hi (e ▸ hk)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']
  · simp [Finset.sum_sub_distrib, Pi.single_apply]

/-- Intersections do not require any connectivity hypotheses. -/
theorem differences_inter (A B : Set G) :
    differences K A ⊓ differences K B = differences K (A ∩ B) := by
  refine le_antisymm ?_ (le_inf (differences_mono K Set.inter_subset_left) (differences_mono K Set.inter_subset_right))
  rintro x ⟨ha, hb⟩
  refine ⟨fun i hi => ?_, ha.2⟩
  by_cases h : i ∈ A
  · exact hb.1 i fun e => hi ⟨h, e⟩
  · exact ha.1 i h

/-- Transfer the coordinate sum through one shared point. -/
theorem differences_union (h : (A ∩ B).Nonempty) :
    differences K (A ∪ B) = differences K A ⊔ differences K B := by
  classical
  obtain ⟨k, hk, hk'⟩ := h
  refine le_antisymm ?_ (sup_le (differences_mono K Set.subset_union_left) (differences_mono K Set.subset_union_right))
  intro x hx
  let y : G → K := fun i => if i ∈ A then x i else 0
  let z : G → K := y - Pi.single k (∑ i, y i)
  have hz : z ∈ differences K A := by
    refine ⟨fun i hi => ?_, ?_⟩
    · have h : i ≠ k := fun e => hi (e ▸ hk)
      simp [z, y, hi, Pi.single_eq_of_ne h]
    · simp [z, Finset.sum_sub_distrib, Pi.single_apply]
  have hb : x-z ∈ differences K B := by
    refine ⟨fun i hi => ?_, ?_⟩
    · have h : i ≠ k := fun e => hi (e ▸ hk')
      by_cases ha : i ∈ A
      · simp [z, y, ha, Pi.single_eq_of_ne h]
      · rw [Pi.sub_apply, hx.1 i (by simp [ha, hi]), hz.1 i ha, sub_zero]
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx.2, hz.2, sub_zero]
  exact Submodule.mem_sup.mpr ⟨z, hz, _, hb, add_sub_cancel _ _⟩

/-- Distribution over two other summands under the triple intersection condition. -/
theorem differences_distribute
    (h : (A ∩ B).Nonempty → (A ∩ C).Nonempty → (B ∩ C).Nonempty → (A ∩ B ∩ C).Nonempty) :
    differences K A ⊓ (differences K B ⊔ differences K C) ≤
      differences K (A ∩ B) ⊔ differences K (A ∩ C) := by
  by_cases hc : (B ∩ C).Nonempty
  · rw [← differences_union K hc, differences_inter, Set.inter_union_distrib_left]
    by_cases ha : (A ∩ B).Nonempty
    · by_cases hb : (A ∩ C).Nonempty
      · obtain ⟨i, ⟨hi, hj⟩, hk⟩ := h ha hb hc
        exact (differences_union K (A := A ∩ B) (B := A ∩ C) ⟨i, ⟨hi, hj⟩, hi, hk⟩).le
      · simp [Set.not_nonempty_iff_eq_empty.mp hb]
    · simp [Set.not_nonempty_iff_eq_empty.mp ha]
  rintro x ⟨hx, hmem⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
  have he (i) (hi : i ∉ A) : y i = 0 ∧ z i = 0 := by
    have he := hx.1 i hi
    rw [Pi.add_apply] at he
    by_cases hb : i ∈ B
    · have hzi := hz.1 i fun hci => hc ⟨i, hb, hci⟩
      rw [hzi, add_zero] at he
      exact ⟨he, hzi⟩
    · rw [hy.1 i hb, zero_add] at he
      exact ⟨hy.1 i hb, he⟩
  rw [← differences_inter, ← differences_inter]
  exact Submodule.mem_sup.mpr ⟨y, ⟨⟨fun i hi => (he i hi).1, hy.2⟩, hy⟩,
    z, ⟨⟨fun i hi => (he i hi).2, hz.2⟩, hz⟩, rfl⟩

end VertexAlgebraTools
