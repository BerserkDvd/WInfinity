module

public import W1Infinity.WInfty

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The operator product of the stress tensor with the field of spin three

For all parameters and over every base ring, `T₍₀₎V = ∂V` (`stress_zero`), `T₍₁₎V = 3V` (`stress_one_spin3`), and

* `T₍₂₎V = 0` (`stress_two_spin3`);
* `T₍₃₎V = -(σ₂ + σ₃²ψ²) J` (`stress_three_spin3`);
* `T₍ₖ₎V = 0` for `k ≥ 4` (`stress_spin3_of_ge`).

By the duality `J ↦ -J`, `T ↦ T`, `V ↦ -V` the product `T₍₂₎V` is a multiple of `∂J` and `T₍₄₎V` vanishes. The other
coefficients follow from the products with `J`, over the ring of universal parameters, where `ψ` may be cancelled.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R)

/-- `J₍₁₎(T₍ₖ₎V) = 2 T₍ₖ₎T + J₍ₖ₎V`. -/
theorem current_one_stress_spin3 (k : ℤ) :
    prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) (prod (𝕜 := R) k (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ)) =
      (2 : R) • prod (𝕜 := R) k (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) +
        prod (𝕜 := R) k (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) := by
  have h := comm_formula_nat (R := R) (J ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) 1 k
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right, Nat.choose_self, one_smul,
    current_zero, current_one_stress, current_one_spin3, map_zero, LinearMap.zero_apply, zero_add,
    map_smul] at h
  have e : (1 : ℤ) + k - 1 = k := by ring
  rwa [e] at h

/-- `J₍₂₎(T₍₂₎V) = 0`. -/
theorem current_two_stress_spin3 : prod (𝕜 := R) 2 (J ε₁ ε₂ ψ)
    (prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ)) = 0 := by
  have h := comm_formula_nat (R := R) (J ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) 2 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, current_zero, current_one_stress,
    current_two_stress, current_two_spin3, map_zero, LinearMap.zero_apply, zero_add, smul_zero,
    add_zero] at h
  have e : (2 : ℤ) + 2 - 1 = 3 := by ring
  rw [e, current_three_spin3, smul_zero] at h
  exact h

/-- By duality `T₍₂₎V` is a multiple of `∂J`. -/
private theorem stress_two_spin3_eq_smul : ∃ c : R,
    prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = c • T (𝕜 := R) (J ε₁ ε₂ ψ) := by
  have hw := prod_mem_wt (stress_mem_wt ε₁ ε₂ ψ) (spin3_mem_wt ε₁ ε₂ ψ) 2
  norm_num at hw
  obtain ⟨α, β, γ, hx⟩ := exists_weight_two hw
  have hD : dualHom ε₁ ε₂ ψ (prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ)) =
      -prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) := by
    rw [VertexAlgHom.map_prod, dualHom_spin3, dualHom_stress, map_neg]
  -- write the product as `y + γ' ∂J`, where the duality fixes `y = α T + β' JJ`
  obtain ⟨β', γ', hx'⟩ : ∃ β' γ' : R, prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) =
      (α • stress ε₁ ε₂ ψ + β' • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)) +
        γ' • T (𝕜 := R) (J ε₁ ε₂ ψ) := by
    refine ⟨β + α * (ratHalf R * (ε₁ * ε₂)),
      γ + α * (ratHalf R * (sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂)), ?_⟩
    rw [hx]
    unfold stress
    module
  have hy : dualHom ε₁ ε₂ ψ (α • stress ε₁ ε₂ ψ +
      β' • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)) =
      α • stress ε₁ ε₂ ψ + β' • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) := by
    rw [map_add, map_smul, map_smul, VertexAlgHom.map_prod, dualHom_stress, dualHom_J, map_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  generalize α • stress ε₁ ε₂ ψ + β' • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = y at hx' hy
  rw [hx', map_add, map_smul, VertexAlgHom.map_T, hy, dualHom_J, map_neg] at hD
  have hy0 : y = 0 := eq_zero_of_eq_neg (R := R) (by linear_combination (norm := module) hD)
  exact ⟨γ', by rw [hx', hy0, zero_add]⟩

/-- `T₍₂₎V = 0`. -/
theorem stress_two_spin3 : prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = 0 := by
  have hU : prod (𝕜 := Par) 2 (stress Par.e₁ Par.e₂ Par.ψ) (spin3 Par.e₁ Par.e₂ Par.ψ) = 0 := by
    obtain ⟨c, hc⟩ := stress_two_spin3_eq_smul Par.e₁ Par.e₂ Par.ψ
    have h := current_two_stress_spin3 Par.e₁ Par.e₂ Par.ψ
    rw [hc, map_smul, (isCurrent_J Par.e₁ Par.e₂ Par.ψ).two_T, smul_smul] at h
    have h1 := smul_vac_eq_zero h
    have h2 : c = 0 := (mul_eq_zero.mp h1).resolve_right
      (mul_ne_zero two_ne_zero (MvPolynomial.X_ne_zero _))
    rw [hc, h2, zero_smul]
  have h := congrArg (ofUniv ε₁ ε₂ ψ) hU
  rwa [(ofUniv_isVertexHom _ _ _).map_prod, map_stress, map_spin3, map_zero] at h

/-- `T₍₃₎V = -(σ₂ + σ₃²ψ²) J`. -/
theorem stress_three_spin3 : prod (𝕜 := R) 3 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) =
    (-(sigma₂ ε₁ ε₂ + sigma₃ ε₁ ε₂ ^ 2 * ψ ^ 2)) • J ε₁ ε₂ ψ := by
  have hU : prod (𝕜 := Par) 3 (stress Par.e₁ Par.e₂ Par.ψ) (spin3 Par.e₁ Par.e₂ Par.ψ) =
      (-(sigma₂ Par.e₁ Par.e₂ + sigma₃ Par.e₁ Par.e₂ ^ 2 * Par.ψ ^ 2)) • J Par.e₁ Par.e₂ Par.ψ := by
    have hw := prod_mem_wt (stress_mem_wt Par.e₁ Par.e₂ Par.ψ) (spin3_mem_wt Par.e₁ Par.e₂ Par.ψ) 3
    norm_num at hw
    obtain ⟨c, hc⟩ := exists_smul_J hw
    have h := current_one_stress_spin3 Par.e₁ Par.e₂ Par.ψ 3
    rw [hc, map_smul, current_one, stress_three, current_three_spin3, add_zero, smul_smul, smul_smul,
      ← sub_eq_zero, ← sub_smul] at h
    have h1 := smul_vac_eq_zero h
    have h2 : (c + (sigma₂ Par.e₁ Par.e₂ + sigma₃ Par.e₁ Par.e₂ ^ 2 * Par.ψ ^ 2)) * Par.ψ = 0 := by
      unfold centralCharge at h1
      linear_combination h1 + (-(sigma₂ Par.e₁ Par.e₂ * Par.ψ) -
        sigma₃ Par.e₁ Par.e₂ ^ 2 * Par.ψ ^ 3) * two_mul_ratHalf (R := Par)
    have h3 := (mul_eq_zero.mp h2).resolve_right (MvPolynomial.X_ne_zero _)
    rw [hc, eq_neg_of_add_eq_zero_left h3]
  have h := congrArg (ofUniv ε₁ ε₂ ψ) hU
  rwa [(ofUniv_isVertexHom _ _ _).map_prod, map_smulₛₗ, map_gen, map_stress, map_spin3, map_neg,
    map_add, map_mul, map_pow, map_pow, map_sigma₂, map_sigma₃, paramHom_e₁, paramHom_e₂,
    paramHom_ψ] at h

/-- The products of `V` and `T` of weight zero vanish by duality. -/
theorem spin3_four_stress : prod (𝕜 := R) 4 (spin3 ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = 0 ∧
    prod (𝕜 := R) 4 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = 0 := by
  have key : ∀ x ∈ wt R ε₁ ε₂ ψ 0, dualHom ε₁ ε₂ ψ x = -x → x = 0 := fun x hx h => by
    obtain ⟨c, rfl⟩ : ∃ c : R, x = c • vac (𝕜 := R) := ⟨_, eq_smul_vac hx⟩
    exact eq_zero_of_eq_neg (R := R) (by rwa [map_smul, VertexAlgHom.map_vac] at h)
  constructor
  · refine key _ (prod_mem_wt (spin3_mem_wt ε₁ ε₂ ψ) (stress_mem_wt ε₁ ε₂ ψ) 4) ?_
    rw [VertexAlgHom.map_prod, dualHom_spin3, dualHom_stress, map_neg, LinearMap.neg_apply]
  · refine key _ (prod_mem_wt (stress_mem_wt ε₁ ε₂ ψ) (spin3_mem_wt ε₁ ε₂ ψ) 4) ?_
    rw [VertexAlgHom.map_prod, dualHom_spin3, dualHom_stress, map_neg]

/-- `T₍ₖ₎V = 0` for `k ≥ 4`. -/
theorem stress_spin3_of_ge {k : ℤ} (hk : 4 ≤ k) :
    prod (𝕜 := R) k (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = 0 := by
  rcases hk.eq_or_lt with rfl | hk
  · exact (spin3_four_stress ε₁ ε₂ ψ).2
  · exact prod_eq_zero_of_wt (by omega) (stress_mem_wt ε₁ ε₂ ψ) (spin3_mem_wt ε₁ ε₂ ψ)

end W1Infinity.W1Inf
