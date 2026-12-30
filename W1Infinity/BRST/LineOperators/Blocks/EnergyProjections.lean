module

public import W1Infinity.BRST.LineOperators.Blocks.EnergyOperators

import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Tactic.Module

/-!
# The components of a vector with respect to an energy operator

Let `E` be a diagonalizable operator with the eigenvalues `0, 1, 2, …` on a vector space `V` over a field of
characteristic zero. Every vector is a finite sum of eigenvectors, its components.

* `energyProj h m`: the projection to the component of the energy `m`, that is, to the eigenspace with the eigenvalue
  `m`. A vector vanishes if all its components vanish (`eq_zero_of_energyProj`).
* `energyProj_comm`: let `G` be a linear map that changes the energy by the integer `d`. Then the component of the
  energy `m + d` of `G v` is the image of the component of the energy `m` of `v`. If `n < d`, the component of the
  energy `n` of `G v` vanishes (`energyProj_comm_zero`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools

open Module.End (eigenspace mem_eigenspace_iff)

variable {K V V' : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {E : Module.End K V} {E' : Module.End K V'} (h : ⨆ n : ℕ, eigenspace E (n : K) = ⊤)
  (h' : ⨆ n : ℕ, eigenspace E' (n : K) = ⊤)

include h in
/-- The space is the direct sum of the eigenspaces. -/
theorem isInternal_eigenspace : DirectSum.IsInternal fun n : ℕ => eigenspace E (n : K) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.eigenspaces_iSupIndep E).comp Nat.cast_injective) h

/-- **The projection to the eigenspace** with the eigenvalue `m`. -/
def energyProj (m : ℕ) : Module.End K V :=
  (eigenspace E (m : K)).subtype ∘ₗ DirectSum.component K ℕ (fun n : ℕ => eigenspace E (n : K)) m ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun n : ℕ => eigenspace E (n : K))
      (isInternal_eigenspace h)).symm.toLinearMap

/-- An eigenvector with the eigenvalue `n` has only one component, for the energy `n`. -/
theorem energyProj_of_eq {n : ℕ} {v : V} (hv : E v = (n : K) • v) (m : ℕ) :
    energyProj h m v = if n = m then v else 0 := by
  have h1 : (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun n : ℕ => eigenspace E (n : K))
      (isInternal_eigenspace h)).symm v = DirectSum.lof K ℕ (fun n : ℕ => eigenspace E (n : K)) n
        ⟨v, mem_eigenspace_iff.mpr hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (fun n : ℕ => eigenspace E (n : K)) n ⟨v, mem_eigenspace_iff.mpr hv⟩).symm
  change ((DirectSum.component K ℕ (fun n : ℕ => eigenspace E (n : K)) m) ((LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun n : ℕ => eigenspace E (n : K)) (isInternal_eigenspace h)).symm v) : V) = _
  rw [h1, DirectSum.component.of]
  split_ifs with hn
  · subst hn
    rfl
  · rfl

omit [CharZero K] in
include h in
/-- Two linear maps agree if they agree on the eigenvectors with the eigenvalues `0, 1, 2, …`. -/
theorem linearMap_ext_energy {W : Type*} [AddCommGroup W] [Module K W] {f g : V →ₗ[K] W}
    (hfg : ∀ (n : ℕ) (v : V), E v = (n : K) • v → f v = g v) : f = g := by
  refine LinearMap.ext fun v => ?_
  have h1 : (⨆ n : ℕ, eigenspace E (n : K)) ≤ LinearMap.eqLocus f g := iSup_le fun n v hv =>
    hfg n v (mem_eigenspace_iff.mp hv)
  rw [h] at h1
  exact h1 trivial

/-- The components of a vector are eigenvectors. -/
theorem energy_energyProj (m : ℕ) (v : V) : E (energyProj h m v) = (m : K) • energyProj h m v := by
  refine LinearMap.congr_fun (linearMap_ext_energy h fun n v hv => ?_ :
    E ∘ₗ energyProj h m = (m : K) • energyProj h m) v
  rw [LinearMap.comp_apply, LinearMap.smul_apply, energyProj_of_eq h hv]
  split_ifs with hn
  · rw [hv, hn]
  · rw [map_zero, smul_zero]

/-- The component of the energy `m` of `E v` is `m` times the component of the energy `m` of `v`. -/
theorem energyProj_energy (m : ℕ) (v : V) : energyProj h m (E v) = (m : K) • energyProj h m v := by
  refine LinearMap.congr_fun (linearMap_ext_energy h fun n v hv => ?_ :
    energyProj h m ∘ₗ E = (m : K) • energyProj h m) v
  rw [LinearMap.comp_apply, LinearMap.smul_apply, hv, map_smul, energyProj_of_eq h hv]
  split_ifs with hn
  · rw [hn]
  · rw [smul_zero, smul_zero]

/-- **A vector vanishes if all its components vanish.** -/
theorem eq_zero_of_energyProj {v : V} (hv : ∀ m, energyProj h m v = 0) : v = 0 := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun n : ℕ => eigenspace E (n : K)) (isInternal_eigenspace h)
  refine e.symm.injective (((DirectSum.ext_component_iff K).mpr fun m => ?_).trans (map_zero e.symm).symm)
  rw [map_zero]
  exact Subtype.ext (hv m)

section Comm

variable {G : V →ₗ[K] V'} {d : ℤ} (hG : ∀ v, E' (G v) = G (E v) + (d : K) • G v)
include hG

omit [CharZero K] in
private theorem energy_apply {k : ℕ} {v : V} (hv : E v = (k : K) • v) : E' (G v) = ((k + d : ℤ) : K) • G v := by
  rw [hG, hv, map_smul]
  push_cast
  module

/-- **A map that changes the energy by `d`** maps the component of the energy `m` to the component of the energy
`m + d`. -/
theorem energyProj_comm {m n : ℕ} (hmn : (n : ℤ) = m + d) (v : V) :
    energyProj h' n (G v) = G (energyProj h m v) := by
  refine LinearMap.congr_fun (linearMap_ext_energy h fun k v hv => ?_ : energyProj h' n ∘ₗ G = G ∘ₗ energyProj h m) v
  have h1 := energy_apply hG hv
  rw [LinearMap.comp_apply, LinearMap.comp_apply, energyProj_of_eq h hv]
  by_cases hk : 0 ≤ (k : ℤ) + d
  · obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [energyProj_of_eq h' (n := l) (by rw [h1, hl, Int.cast_natCast])]
    by_cases hkm : k = m
    · rw [ite_eq_left (by omega), ite_eq_left hkm]
    · rw [ite_eq_right (by omega), ite_eq_right hkm, map_zero]
  · rw [eq_zero_of_energy h' (by omega) h1, map_zero]
    split_ifs
    · exact (eq_zero_of_energy h' (by omega) h1).symm
    · rw [map_zero]

include h in
/-- If a map raises the energy by `d`, the components of its values of the energies `n < d` vanish. -/
theorem energyProj_comm_zero {n : ℕ} (hn : (n : ℤ) < d) (v : V) : energyProj h' n (G v) = 0 := by
  refine LinearMap.congr_fun (linearMap_ext_energy h fun k v hv => ?_ : energyProj h' n ∘ₗ G = 0) v
  have h1 := energy_apply hG hv
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ (k : ℤ) + d)
  rw [LinearMap.comp_apply, energyProj_of_eq h' (n := l) (by rw [h1, hl, Int.cast_natCast]), ite_eq_right (by omega)]
  rfl

end Comm

end W1Infinity.BRST
