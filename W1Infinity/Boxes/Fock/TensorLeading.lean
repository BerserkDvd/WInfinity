module

public import W1Infinity.Boxes.TensorProducts.TensorSpectrum
import Mathlib.RingTheory.Flat.Basic

/-!
# Independence from the least degree in a tensor factor

A family of pure tensors of independent vectors stays independent if one
adds to each vector a sum of tensors of strictly larger second degree.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.TensorSpectrum

open VertexAlgebraTools TensorProduct

variable {K M N I J : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {L : Module.End K N}

private theorem higher_disjoint (n : ℕ) {x : M ⊗[K] N}
    (hx : L.lTensor M x = (n : K) • x) (ht : x ∈ tensorGE M L (n+1)) : x = 0 := by
  let D : Module.End K (M ⊗[K] N) := L.lTensor M
  let H := fun j : {j : ℕ // (n : ℤ)+1 ≤ j} => D.eigenspace (j.val : K)
  have hT : tensorGE M L (n+1) ≤ ⨆ j, H j := by
    apply Submodule.map₂_le.mpr
    intro m _ y hy
    suffices energyGE L (n+1) ≤ (⨆ j, H j).comap (TensorProduct.mk K M N m) from this hy
    apply iSup_le
    intro j z hz
    apply Submodule.mem_iSup_of_mem j
    apply Module.End.mem_eigenspace_iff.mpr
    change L.lTensor M (m ⊗ₜ[K] z) = (j.val : K) • (m ⊗ₜ[K] z)
    rw [LinearMap.lTensor_tmul, Module.End.mem_eigenspace_iff.mp hz, tmul_smul]
  exact VertexAlgebraTools.eq_zero_of_mem_iSup (L := D)
    (μ := fun j : {j : ℕ // (n : ℤ)+1 ≤ j} => (j.val : K))
    (fun j => Nat.cast_injective.ne (by omega)) hx (hT ht)

/-- Corrections of strictly larger degree in the second factor preserve independence. -/
theorem independent_of_tensorGE {x : I → M} {y : J → N} (hx : LinearIndependent K x)
    (hy : LinearIndependent K y) (d : J → ℕ) (hd : ∀ j, L (y j) = (d j : K) • y j)
    {u : I × J → M ⊗[K] N} (hu : ∀ i j, u (i, j) - x i ⊗ₜ[K] y j ∈ tensorGE M L ((d j : ℤ)+1)) :
    LinearIndependent K u := by
  classical
  let w := fun k : I × J => x k.1 ⊗ₜ[K] y k.2
  have hw : LinearIndependent K w := hx.tmul_of_flat_left hy
  refine linearIndependent_iff'.mpr fun t c he => ?_
  by_contra! hn
  obtain ⟨i, hi, hc⟩ := hn
  obtain ⟨k, hk, hmin⟩ := (t.filter fun j => c j ≠ 0).exists_min_image
    (fun j => d j.2) ⟨i, Finset.mem_filter.mpr ⟨hi, hc⟩⟩
  let n := d k.2
  let g := fun j : I × J => if d j.2 = n then c j else 0
  have heig : L.lTensor M (∑ j ∈ t, g j • w j) = (n : K) • ∑ j ∈ t, g j • w j := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : d j.2 = n
    · simp only [map_smul, w, LinearMap.lTensor_tmul, hd, h, tmul_smul, smul_comm (g j) (n : K)]
    · simp [g, h]
  have ht : ∑ j ∈ t, g j • w j ∈ tensorGE M L (n+1) := by
    rw [← sub_zero (∑ j ∈ t, g j • w j), ← he, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j hj => ?_
    by_cases h : d j.2 = n
    · have h₁ := hu j.1 j.2
      rw [h] at h₁
      rw [show g j = c j from ite_eq_left h, ← smul_sub]
      rw [← neg_sub]
      exact Submodule.smul_mem _ _ (neg_mem h₁)
    · rw [show g j = 0 from ite_eq_right h, zero_smul, zero_sub]
      by_cases hj' : c j = 0
      · rw [hj', zero_smul, neg_zero]; exact zero_mem _
      have hle : n ≤ d j.2 := hmin j (Finset.mem_filter.mpr ⟨hj, hj'⟩)
      have h₁ := tensorGE_antitone (M := M) (L := L) (show (n : ℤ)+1 ≤ (d j.2 : ℤ)+1 by omega) (hu j.1 j.2)
      have h₂ := tmul_mem_tensorGE (x j.1) (mem_energyGE (show (n : ℤ)+1 ≤ d j.2 by omega) (hd j.2))
      exact neg_mem (Submodule.smul_mem _ _ ((Submodule.sub_mem_iff_left _ h₂).mp h₁))
  have hzero := linearIndependent_iff'.mp hw t g (higher_disjoint n heig ht) k (Finset.mem_filter.mp hk).1
  exact (Finset.mem_filter.mp hk).2 ((show g k = c k from ite_eq_left rfl).symm.trans hzero)

end W1Infinity.TensorSpectrum
