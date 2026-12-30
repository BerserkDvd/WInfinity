module

public import W1Infinity.LowSpin

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The field of spin three

`J` is a free current of level `ψ` (`isCurrent_J`). The vector

`V = u₃ - ε₁ε₂ J u₂ + (ε₁ε₂)²/3 JJJ - (σ₃ψ + 2ε₃)/2 ∂T - σ₃/2 J∂J - (σ₃ψ + ε₃)(σ₃ψ + 2ε₃)/6 ∂²J`

(`spin3`) has conformal weight three and satisfies

`J₍₀₎V = 0`, `J₍₁₎V = 2T`, `J₍₂₎V = J₍₃₎V = 0`.

Together with `J` and `T` it generates `W_{1+∞}` (see `W1Infinity.Generation`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Defs

variable (ε₁ ε₂ ψ : R)

/-- The field of spin three. -/
def spin3 : W1Inf R ε₁ ε₂ ψ :=
  gen ε₁ ε₂ ψ 2 - (ε₁ * ε₂) • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ 1) +
    (ratThird R * (ε₁ * ε₂) ^ 2) •
      prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ)) -
    (ratHalf R * (sigma₃ ε₁ ε₂ * ψ + 2 * eps₃ ε₁ ε₂)) • T (𝕜 := R) (stress ε₁ ε₂ ψ) -
    (ratHalf R * sigma₃ ε₁ ε₂) • prod (𝕜 := R) (-1) (J ε₁ ε₂ ψ) (T (𝕜 := R) (J ε₁ ε₂ ψ)) -
    (ratHalf R * ratThird R * ((sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂) *
      (sigma₃ ε₁ ε₂ * ψ + 2 * eps₃ ε₁ ε₂))) • T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))

end Defs

section Map

variable {S : Type*} [CommRing S] [Algebra ℚ S] {ε₁ ε₂ ψ : R} {ε₁' ε₂' ψ' : S} (f : R →+* S)
  (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ψ = ψ')

@[simp] theorem map_spin3 : map f h₁ h₂ h₃ (spin3 ε₁ ε₂ ψ) = spin3 ε₁' ε₂' ψ' := by
  have h := map_isVertexHom f h₁ h₂ h₃
  unfold spin3
  rw [map_sub, map_sub, map_sub, map_add, map_sub, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ, map_smulₛₗ,
    map_smulₛₗ]
  simp only [h.map_prod, h.map_T, map_gen, map_stress, map_mul, map_add, map_pow, map_ratHalf,
    map_ratThird, map_sigma₃, map_eps₃, map_ofNat, h₁, h₂, h₃]

end Map

variable (ε₁ ε₂ ψ : R)

/-- `J` is a free current of level `ψ`. -/
theorem isCurrent_J : IsCurrent (R := R) (J ε₁ ε₂ ψ) ψ where
  zero := current_zero ε₁ ε₂ ψ _
  one := current_one ε₁ ε₂ ψ
  ge_two k hk := current_of_weight ε₁ ε₂ ψ (d := 1) (by exact_mod_cast J_mem_wt) (by omega)

/-! ### `J` and `T` -/

theorem current_one_gen_one : prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ 1) =
    (1 - lamOf ε₁ ε₂ ψ) • J ε₁ ε₂ ψ := by
  have h := current_gen ε₁ ε₂ ψ (s := 1) (j := 0) (by norm_num)
  rw [currCoeff_zero] at h
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, Nat.sub_self] at h
  rw [h]
  congr 1
  ring

theorem current_two_gen_one : prod (𝕜 := R) 2 (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ 1) =
    (ψ * (-eps₃ ε₁ ε₂ * (lamOf ε₁ ε₂ ψ - 1))) • vac (𝕜 := R) := by
  have h := current_gen_vac ε₁ ε₂ ψ 1
  have e : ((1 : ℕ) : ℤ) + 1 = 2 := by norm_num
  rw [e] at h
  refine h.trans ?_
  congr 1
  rw [Finset.prod_range_one]
  push_cast
  ring

theorem current_one_gen_two : prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ 2) =
    (2 - lamOf ε₁ ε₂ ψ) • gen ε₁ ε₂ ψ 1 := by
  have h := current_gen ε₁ ε₂ ψ (s := 2) (j := 0) (by norm_num)
  rw [currCoeff_zero] at h
  simp only [Nat.cast_zero, zero_add, Nat.cast_ofNat] at h
  rw [h]
  congr 1
  ring

theorem current_two_gen_two : prod (𝕜 := R) 2 (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ 2) =
    (eps₃ ε₁ ε₂ * ((lamOf ε₁ ε₂ ψ - 1) * (lamOf ε₁ ε₂ ψ - 2))) • J ε₁ ε₂ ψ := by
  have h := current_gen ε₁ ε₂ ψ (s := 2) (j := 1) (by norm_num)
  rw [currCoeff_one] at h
  have e : ((1 : ℕ) : ℤ) + 1 = 2 := by norm_num
  rw [e] at h
  refine h.trans ?_
  congr 1
  push_cast
  ring

theorem current_three_gen_two : prod (𝕜 := R) 3 (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ 2) =
    (ψ * (eps₃ ε₁ ε₂ ^ 2 * ((lamOf ε₁ ε₂ ψ - 1) * (lamOf ε₁ ε₂ ψ - 2)))) • vac (𝕜 := R) := by
  have h := current_gen_vac ε₁ ε₂ ψ 2
  have e : ((2 : ℕ) : ℤ) + 1 = 3 := by norm_num
  rw [e] at h
  refine h.trans ?_
  congr 1
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  push_cast
  ring

omit [Algebra ℚ R] in
theorem lamOf_eq : lamOf ε₁ ε₂ ψ = -(ε₁ * ε₂ * ψ) := by unfold lamOf; ring

theorem current_one_stress : prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = J ε₁ ε₂ ψ := by
  have h := isCurrent_J ε₁ ε₂ ψ
  unfold stress
  rw [map_sub, map_sub, map_smul, map_smul, h.one_sq, h.one_T, current_one_gen_one, lamOf_eq]
  have h2 := two_mul_ratHalf (R := R)
  match_scalars
  linear_combination (-(ε₁ * ε₂ * ψ)) * h2

theorem current_two_stress : prod (𝕜 := R) 2 (J ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = 0 := by
  have h := isCurrent_J ε₁ ε₂ ψ
  unfold stress
  rw [map_sub, map_sub, map_smul, map_smul, h.two_sq, h.two_T, current_two_gen_one, lamOf_eq]
  have h2 := two_mul_ratHalf (R := R)
  match_scalars
  unfold sigma₃
  linear_combination (-(ε₁ * ε₂ * eps₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂) * ψ) * h2

theorem current_three_stress : prod (𝕜 := R) 3 (J ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = 0 :=
  current_of_weight ε₁ ε₂ ψ (d := 2) (by exact_mod_cast stress_mem_wt ε₁ ε₂ ψ) (by norm_num)

/-! ### `J` and `V` -/

theorem spin3_mem_wt : spin3 ε₁ ε₂ ψ ∈ wt R ε₁ ε₂ ψ 3 := by
  have hJ := J_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)
  have h0 := gen_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 2
  have h1 := prod_mem_wt hJ (gen_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) 1) (-1)
  have h2 := prod_mem_wt hJ (prod_mem_wt hJ hJ (-1)) (-1)
  have h3 := T_mem_wt (stress_mem_wt ε₁ ε₂ ψ)
  have h4 := prod_mem_wt hJ (T_mem_wt hJ) (-1)
  have h5 := T_mem_wt (T_mem_wt hJ)
  norm_num at h0 h1 h2 h3 h4 h5
  unfold spin3
  exact sub_mem (sub_mem (sub_mem (add_mem (sub_mem h0 (Submodule.smul_mem _ _ h1))
    (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h4))
    (Submodule.smul_mem _ _ h5)

/-- `J₍₁₎V = 2T`. -/
theorem current_one_spin3 : prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) =
    (2 : R) • stress ε₁ ε₂ ψ := by
  have h := isCurrent_J ε₁ ε₂ ψ
  have e1 : prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) (T (𝕜 := R) (stress ε₁ ε₂ ψ)) = T (𝕜 := R) (J ε₁ ε₂ ψ) := by
    rw [VertexAlgebraTools.prod_T_right, current_one_stress, sub_self, current_zero, smul_zero, add_zero]
  unfold spin3
  rw [map_sub, map_sub, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul,
    h.one_cube, h.one_mul_T, h.one_TT, e1, h.one_neg_one, current_one_gen_one, current_one_gen_two,
    lamOf_eq, map_smul]
  unfold stress sigma₃
  have h2 := two_mul_ratHalf (R := R)
  have h3 := three_mul_ratThird (R := R)
  match_scalars
  · ring
  · linear_combination (ε₁ * ε₂) * h2 + ((ε₁ * ε₂) ^ 2 * ψ) * h3
  · ring

/-- `J₍₂₎V = 0`. -/
theorem current_two_spin3 : prod (𝕜 := R) 2 (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = 0 := by
  have h := isCurrent_J ε₁ ε₂ ψ
  have e1 : prod (𝕜 := R) 2 (J ε₁ ε₂ ψ) (T (𝕜 := R) (stress ε₁ ε₂ ψ)) = (2 : R) • J ε₁ ε₂ ψ := by
    have e : (2 : ℤ) - 1 = 1 := by norm_num
    rw [VertexAlgebraTools.prod_T_right, current_two_stress, map_zero, zero_add, e, current_one_stress]
    push_cast; rfl
  unfold spin3
  rw [map_sub, map_sub, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul,
    h.two_cube, h.two_mul_T, h.two_TT, e1, h.two_neg_one, current_two_gen_one, current_two_gen_two,
    lamOf_eq, map_smul, prod_neg_one_vac]
  unfold sigma₃
  have h2 := two_mul_ratHalf (R := R)
  match_scalars
  linear_combination (-(ε₁ * ε₂ * eps₃ ε₁ ε₂ * ψ + 2 * eps₃ ε₁ ε₂) -
    ε₁ * ε₂ * eps₃ ε₁ ε₂ * ψ) * h2

/-- `J₍₃₎V = 0`. -/
theorem current_three_spin3 : prod (𝕜 := R) 3 (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = 0 := by
  have h := isCurrent_J ε₁ ε₂ ψ
  have e1 : prod (𝕜 := R) 3 (J ε₁ ε₂ ψ) (T (𝕜 := R) (stress ε₁ ε₂ ψ)) = 0 := by
    have e : (3 : ℤ) - 1 = 2 := by norm_num
    rw [VertexAlgebraTools.prod_T_right, current_three_stress, map_zero, zero_add, e, current_two_stress, smul_zero]
  have e2 : prod (𝕜 := R) 3 (J ε₁ ε₂ ψ) (gen ε₁ ε₂ ψ 1) = 0 :=
    current_of_weight ε₁ ε₂ ψ (d := 2) (by exact_mod_cast gen_mem_wt 1) (by norm_num)
  unfold spin3
  rw [map_sub, map_sub, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul,
    h.three_cube, h.three_mul_T, h.three_TT, e1, h.three_neg_one, e2, current_three_gen_two,
    lamOf_eq, map_zero]
  unfold sigma₃
  have h2 := two_mul_ratHalf (R := R)
  have h3 := three_mul_ratThird (R := R)
  match_scalars
  linear_combination (-((ε₁ * ε₂ * eps₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂) *
    (ε₁ * ε₂ * eps₃ ε₁ ε₂ * ψ + 2 * eps₃ ε₁ ε₂)) * ψ) * h2 +
    (-((ε₁ * ε₂ * eps₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂) *
    (ε₁ * ε₂ * eps₃ ε₁ ε₂ * ψ + 2 * eps₃ ε₁ ε₂)) * ψ * (2 * ratHalf R)) * h3

/-- `J₍ₖ₎V = 0` for `k ≥ 4`. -/
theorem current_spin3_of_ge {k : ℤ} (hk : 4 ≤ k) :
    prod (𝕜 := R) k (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = 0 :=
  current_of_weight ε₁ ε₂ ψ (d := 3) (by exact_mod_cast spin3_mem_wt ε₁ ε₂ ψ)
    (by push_cast; omega)

/-- `L₀V = 3V`. -/
theorem stress_one_spin3 : prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) =
    (3 : R) • spin3 ε₁ ε₂ ψ := by
  have h := stress_one ε₁ ε₂ ψ (d := 3) (x := spin3 ε₁ ε₂ ψ)
    (by exact_mod_cast spin3_mem_wt ε₁ ε₂ ψ)
  exact_mod_cast h

end W1Inf

end W1Infinity
