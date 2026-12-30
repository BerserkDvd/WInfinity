module

public import W1Infinity.Spin3Stress

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The norm of the field of spin three

`V₍₅₎V = (1/6)(4σ₂²ψ + 5σ₂σ₃²ψ³ + σ₃⁴ψ⁵ - 3σ₃²ψ²)` (`spin3_five`). The coproduct gives a functional equation
for this number as a function of `ψ` (`spin3Pair_add`), and for one free boson it is `2/(3ψ)`. This
determines it for `N` free bosons, hence for all parameters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The value of `V₍₅₎V`. -/
def spin3Norm (ε₁ ε₂ ψ : R) : R := ratInv R 6 * (4 * sigma₂ ε₁ ε₂ ^ 2 * ψ +
  5 * sigma₂ ε₁ ε₂ * sigma₃ ε₁ ε₂ ^ 2 * ψ ^ 3 + sigma₃ ε₁ ε₂ ^ 4 * ψ ^ 5 -
  3 * sigma₃ ε₁ ε₂ ^ 2 * ψ ^ 2)

theorem map_spin3Norm {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (ε₁ ε₂ ψ : R) :
    f (spin3Norm ε₁ ε₂ ψ) = spin3Norm (f ε₁) (f ε₂) (f ψ) := by
  unfold spin3Norm
  simp only [map_mul, map_sub, map_add, map_pow, map_ratInv, map_sigma₂, map_sigma₃, map_ofNat]

section Equation

variable (ε₁ ε₂ ψ χ : R)

/-! #### Pairings of low spin -/

theorem spin3_ge_J {k : ℕ} (hk : 2 ≤ k) :
    prod (𝕜 := R) (k : ℤ) (spin3 ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := by
  rw [skew_formula]
  refine finiteSum_eq_zero fun j => ?_
  have e : (k : ℤ) + j = ((k + j : ℕ) : ℤ) := by push_cast; rfl
  have h : prod (𝕜 := R) ((k + j : ℕ) : ℤ) (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = 0 := by
    rcases Nat.lt_or_ge (k + j) 4 with h4 | h4
    · have hc : k + j = 2 ∨ k + j = 3 := by omega
      rcases hc with h | h
      · rw [h]; exact current_two_spin3 ε₁ ε₂ ψ
      · rw [h]; exact current_three_spin3 ε₁ ε₂ ψ
    · exact current_spin3_of_ge ε₁ ε₂ ψ (by exact_mod_cast h4)
  rw [e, h, Function.iterate_fixed (map_zero (T (𝕜 := R))), smul_zero]

/-- The number `V₍₅₎V`. -/
def spin3Pair : R :=
  vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) 5 (spin3 ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ))

theorem spin3_five_eq : prod (𝕜 := R) 5 (spin3 ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) =
    spin3Pair ε₁ ε₂ ψ • vac (𝕜 := R) :=
  eq_smul_vac (prod_mem_wt (spin3_mem_wt ε₁ ε₂ ψ) (spin3_mem_wt ε₁ ε₂ ψ) 5)

/-- The norm of `V + αT(T) + β∂²J`. -/
theorem combo_five (α β : R) :
    prod (𝕜 := R) 5 (spin3 ε₁ ε₂ ψ + α • T (𝕜 := R) (stress ε₁ ε₂ ψ) +
        β • T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ)))
      (spin3 ε₁ ε₂ ψ + α • T (𝕜 := R) (stress ε₁ ε₂ ψ) +
        β • T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))) =
      (spin3Pair ε₁ ε₂ ψ - 10 * α ^ 2 * centralCharge ε₁ ε₂ ψ + 120 * β ^ 2 * ψ) •
        vac (𝕜 := R) := by
  have hJ := isCurrent_J ε₁ ε₂ ψ
  have hV := spin3_mem_wt ε₁ ε₂ ψ
  have hS := stress_mem_wt ε₁ ε₂ ψ
  have hj := J_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)
  have n4 : (5 : ℤ) - 1 = 4 := by norm_num
  have n3 : (4 : ℤ) - 1 = 3 := by norm_num
  have n2 : (3 : ℤ) - 1 = 2 := by norm_num
  have n1 : (2 : ℤ) - 1 = 1 := by norm_num
  have a1 : prod (𝕜 := R) 5 (spin3 ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = 0 :=
    prod_eq_zero_of_wt (by norm_num) hV hS
  have a2 : prod (𝕜 := R) 5 (spin3 ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := spin3_ge_J ε₁ ε₂ ψ (k := 5) (by omega)
  have a3 : prod (𝕜 := R) 4 (spin3 ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := spin3_ge_J ε₁ ε₂ ψ (k := 4) (by omega)
  have a4 : prod (𝕜 := R) 3 (spin3 ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := spin3_ge_J ε₁ ε₂ ψ (k := 3) (by omega)
  have b1 : prod (𝕜 := R) 4 (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = 0 :=
    prod_eq_zero_of_wt (by norm_num) hS hS
  have b2 : prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := stress_current ε₁ ε₂ ψ (by norm_num)
  have b3 : prod (𝕜 := R) 3 (stress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := stress_current ε₁ ε₂ ψ (by norm_num)
  have b4 : prod (𝕜 := R) 4 (stress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := stress_current ε₁ ε₂ ψ (by norm_num)
  have c1 : prod (𝕜 := R) 5 (spin3 ε₁ ε₂ ψ) (T (𝕜 := R) (stress ε₁ ε₂ ψ)) = 0 := by
    rw [VertexAlgebraTools.prod_T_right, a1, n4, (spin3_four_stress ε₁ ε₂ ψ).1, map_zero, smul_zero, add_zero]
  have c2 : prod (𝕜 := R) 5 (spin3 ε₁ ε₂ ψ) (T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))) = 0 := by
    simp only [VertexAlgebraTools.prod_T_right, n4, n3, a2, a3, a4, map_zero, smul_zero, add_zero]
  have c3 : prod (𝕜 := R) 5 (T (𝕜 := R) (stress ε₁ ε₂ ψ)) (spin3 ε₁ ε₂ ψ) = 0 := by
    rw [prod_T_left, n4, (spin3_four_stress ε₁ ε₂ ψ).2, smul_zero]
  have c4 : prod (𝕜 := R) 5 (T (𝕜 := R) (stress ε₁ ε₂ ψ)) (T (𝕜 := R) (stress ε₁ ε₂ ψ)) =
      (-10 * centralCharge ε₁ ε₂ ψ) • vac (𝕜 := R) := by
    rw [prod_T_left, VertexAlgebraTools.prod_T_right, n4, n3, b1, stress_three, map_zero, zero_add, smul_smul,
      smul_smul]
    congr 1
    have h2 := two_mul_ratHalf (R := R)
    push_cast
    linear_combination (-10 * centralCharge ε₁ ε₂ ψ) * h2
  have c5 : prod (𝕜 := R) 5 (T (𝕜 := R) (stress ε₁ ε₂ ψ)) (T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))) =
      0 := by
    simp only [prod_T_left, VertexAlgebraTools.prod_T_right, n4, n3, n2, b2, b3, b4, map_zero, smul_zero, add_zero]
  have c6 : prod (𝕜 := R) 5 (T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))) (spin3 ε₁ ε₂ ψ) = 0 := by
    simp only [prod_T_left, n4, n3, current_three_spin3, smul_zero]
  have c7 : prod (𝕜 := R) 5 (T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))) (T (𝕜 := R) (stress ε₁ ε₂ ψ)) =
      0 := by
    simp only [prod_T_left, VertexAlgebraTools.prod_T_right, n4, n3, n2, current_three_stress, current_two_stress,
      map_zero, smul_zero, add_zero]
  have c8 : prod (𝕜 := R) 5 (T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ)))
      (T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))) = (120 * ψ) • vac (𝕜 := R) := by
    rw [prod_T_left, prod_T_left, n4, n3, hJ.three_TT, smul_smul, smul_smul]
    congr 1; push_cast; ring
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, c1, c2, c3, c4, c5, c6, c7,
    c8, spin3_five_eq]
  module

/-! #### The functional equation -/

/-- The product of the vacuum coefficients on a tensor product. -/
def vacCoeff₂ : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap ∘ₗ
    TensorProduct.map (vacCoeff R ε₁ ε₂ ψ) (vacCoeff R ε₁ ε₂ χ)

variable {ε₁ ε₂ ψ χ}

theorem vacCoeff₂_tmul (x : W1Inf R ε₁ ε₂ ψ) (y : W1Inf R ε₁ ε₂ χ) : vacCoeff₂ ε₁ ε₂ ψ χ (x ⊗ₜ y) =
    vacCoeff R ε₁ ε₂ ψ x * vacCoeff R ε₁ ε₂ χ y := rfl

/-- The vacuum coefficient of a product in a tensor product has one contribution. -/
theorem vacCoeff₂_prod {a c : W1Inf R ε₁ ε₂ ψ} {b d : W1Inf R ε₁ ε₂ χ} {p q : ℤ}
    (ha : a ∈ wt R ε₁ ε₂ ψ p) (hc : c ∈ wt R ε₁ ε₂ ψ q) (n r r' : ℤ) (hr : r = p + q - 1)
    (hr' : n - 1 - r = r') :
    vacCoeff₂ ε₁ ε₂ ψ χ (prod (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)) =
      vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) r a c) * vacCoeff R ε₁ ε₂ χ (prod (𝕜 := R) r' b d) := by
  obtain ⟨A, B, hA, hB⟩ := exists_prod_tmul_bounds (R := R) n a c b d
  rw [prod_tmul n a c b d hA hB, map_sum]
  have h0 : ∀ k : ℤ, k ≠ r → vacCoeff₂ ε₁ ε₂ ψ χ
      (prod (𝕜 := R) k a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - k) b d) = 0 := fun k hk => by
    rw [vacCoeff₂_tmul, vacCoeff_of_wt (by omega) (prod_mem_wt ha hc k), zero_mul]
  rw [Finset.sum_eq_single r (fun k _ hk => h0 k hk) fun hn => ?_, vacCoeff₂_tmul, hr']
  rcases lt_or_ge r A with h | h
  · rw [hA r h, map_zero]
  · rw [hB r (by simp only [Finset.mem_Icc, not_and, not_le] at hn; exact hn h), map_zero]

theorem coprod_spin3_split : coprod ε₁ ε₂ ψ χ (spin3 ε₁ ε₂ (ψ + χ)) =
    (spin3 ε₁ ε₂ ψ + (-(ratHalf R * sigma₃ ε₁ ε₂ * χ)) • T (𝕜 := R) (stress ε₁ ε₂ ψ) +
      (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (χ * (χ - ψ))) •
        T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))) ⊗ₜ vac (𝕜 := R) +
    vac (𝕜 := R) ⊗ₜ (spin3 ε₁ ε₂ χ + (ratHalf R * sigma₃ ε₁ ε₂ * ψ) • T (𝕜 := R) (stress ε₁ ε₂ χ) +
      (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (ψ * (ψ - χ))) •
        T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ χ))) +
    (ratHalf R * sigma₃ ε₁ ε₂) • (J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ)) +
    (-(ratHalf R * sigma₃ ε₁ ε₂)) • (T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] J ε₁ ε₂ χ) := by
  rw [coprod_spin3]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  module

variable (ε₁ ε₂ ψ χ)

/-- **The functional equation for `V₍₅₎V`.** -/
theorem spin3Pair_add : spin3Pair ε₁ ε₂ (ψ + χ) = spin3Pair ε₁ ε₂ ψ + spin3Pair ε₁ ε₂ χ -
    10 * (ratHalf R * sigma₃ ε₁ ε₂ * χ) ^ 2 * centralCharge ε₁ ε₂ ψ -
    10 * (ratHalf R * sigma₃ ε₁ ε₂ * ψ) ^ 2 * centralCharge ε₁ ε₂ χ +
    120 * (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (χ * (χ - ψ))) ^ 2 * ψ +
    120 * (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (ψ * (ψ - χ))) ^ 2 * χ -
    4 * (ratHalf R * sigma₃ ε₁ ε₂) ^ 2 * ψ * χ := by
  have h := congrArg (fun x => vacCoeff₂ ε₁ ε₂ ψ χ (coprod ε₁ ε₂ ψ χ x))
    (spin3_five_eq ε₁ ε₂ (ψ + χ))
  rw [VertexAlgHom.map_prod, map_smul, VertexAlgHom.map_vac, coprod_spin3_split, map_smul,
    vac_tensor, vacCoeff₂_tmul, vacCoeff_vac, vacCoeff_vac, mul_one, smul_eq_mul, mul_one] at h
  rw [← h]
  clear h
  -- weights
  have hJ := fun ψ : R => isCurrent_J ε₁ ε₂ ψ
  have hj := fun ψ : R => J_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)
  have hTj : ∀ ψ : R, T (𝕜 := R) (J ε₁ ε₂ ψ) ∈ wt R ε₁ ε₂ ψ 2 := fun ψ => T_mem_wt (hj ψ)
  have hcombo : ∀ ψ α β : R, spin3 ε₁ ε₂ ψ + α • T (𝕜 := R) (stress ε₁ ε₂ ψ) +
      β • T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ)) ∈ wt R ε₁ ε₂ ψ 3 := fun ψ α β =>
    add_mem (add_mem (spin3_mem_wt ε₁ ε₂ ψ) (Submodule.smul_mem _ _ (T_mem_wt (stress_mem_wt ε₁ ε₂ ψ))))
      (Submodule.smul_mem _ _ (T_mem_wt (hTj ψ)))
  have hv := fun ψ : R => vac_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ)
  have hL := combo_five ε₁ ε₂ ψ (-(ratHalf R * sigma₃ ε₁ ε₂ * χ))
    (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (χ * (χ - ψ)))
  have hL' := hcombo ψ (-(ratHalf R * sigma₃ ε₁ ε₂ * χ))
    (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (χ * (χ - ψ)))
  have hR := combo_five ε₁ ε₂ χ (ratHalf R * sigma₃ ε₁ ε₂ * ψ)
    (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (ψ * (ψ - χ)))
  have hR' := hcombo χ (ratHalf R * sigma₃ ε₁ ε₂ * ψ)
    (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (ψ * (ψ - χ)))
  set L := spin3 ε₁ ε₂ ψ + (-(ratHalf R * sigma₃ ε₁ ε₂ * χ)) • T (𝕜 := R) (stress ε₁ ε₂ ψ) +
    (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (χ * (χ - ψ))) •
      T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ)) with hLdef
  set R' := spin3 ε₁ ε₂ χ + (ratHalf R * sigma₃ ε₁ ε₂ * ψ) • T (𝕜 := R) (stress ε₁ ε₂ χ) +
    (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (ψ * (ψ - χ))) •
      T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ χ)) with hRdef
  -- products with the vacuum
  have v0 : ∀ {ψ : R} (n : ℤ) (x : W1Inf R ε₁ ε₂ ψ), n ≠ -1 →
      prod (𝕜 := R) n (vac (𝕜 := R)) x = 0 := fun n x hn => vac_prod_ne _ _ hn
  have v1 : ∀ {ψ : R} (n : ℤ) (x : W1Inf R ε₁ ε₂ ψ), 0 ≤ n →
      prod (𝕜 := R) n x (vac (𝕜 := R)) = 0 := fun n x hn => prod_vac_nonneg n x hn
  -- products of the current
  have t3 : ∀ ψ : R, prod (𝕜 := R) 3 (T (𝕜 := R) (J ε₁ ε₂ ψ)) (T (𝕜 := R) (J ε₁ ε₂ ψ)) =
      (-6 * ψ) • vac (𝕜 := R) := fun ψ => by
    have e : (3 : ℤ) - 1 = 2 := by norm_num
    rw [prod_T_left, e, (hJ ψ).two_T, smul_smul]; congr 1; push_cast; ring
  have t2 : ∀ ψ : R, prod (𝕜 := R) 2 (T (𝕜 := R) (J ε₁ ε₂ ψ)) (J ε₁ ε₂ ψ) =
      (-2 * ψ) • vac (𝕜 := R) := fun ψ => by
    have e : (2 : ℤ) - 1 = 1 := by norm_num
    rw [prod_T_left, e, (hJ ψ).one, smul_smul]; congr 1; push_cast; ring
  -- the sixteen contributions
  have LL := vacCoeff₂_prod (b := vac (𝕜 := R) (V := W1Inf R ε₁ ε₂ χ)) (d := vac (𝕜 := R)) hL' hL'
    5 5 (-1) (by norm_num) (by norm_num)
  have LR := vacCoeff₂_prod (b := vac (𝕜 := R)) (d := R') hL' (hv ψ) 5 2 2 (by norm_num) (by norm_num)
  have LA := vacCoeff₂_prod (b := vac (𝕜 := R)) (d := T (𝕜 := R) (J ε₁ ε₂ χ)) hL' (hj ψ) 5 3 1
    (by norm_num) (by norm_num)
  have LB := vacCoeff₂_prod (b := vac (𝕜 := R)) (d := J ε₁ ε₂ χ) hL' (hTj ψ) 5 4 0
    (by norm_num) (by norm_num)
  have RL := vacCoeff₂_prod (b := R') (d := vac (𝕜 := R)) (hv ψ) hL' 5 2 2 (by norm_num) (by norm_num)
  have RR := vacCoeff₂_prod (b := R') (d := R') (hv ψ) (hv ψ) 5 (-1) 5 (by norm_num) (by norm_num)
  have RA := vacCoeff₂_prod (b := R') (d := T (𝕜 := R) (J ε₁ ε₂ χ)) (hv ψ) (hj ψ) 5 0 4
    (by norm_num) (by norm_num)
  have RB := vacCoeff₂_prod (b := R') (d := J ε₁ ε₂ χ) (hv ψ) (hTj ψ) 5 1 3
    (by norm_num) (by norm_num)
  have AL := vacCoeff₂_prod (b := T (𝕜 := R) (J ε₁ ε₂ χ)) (d := vac (𝕜 := R)) (hj ψ) hL' 5 3 1
    (by norm_num) (by norm_num)
  have AR := vacCoeff₂_prod (b := T (𝕜 := R) (J ε₁ ε₂ χ)) (d := R') (hj ψ) (hv ψ) 5 0 4
    (by norm_num) (by norm_num)
  have AA := vacCoeff₂_prod (b := T (𝕜 := R) (J ε₁ ε₂ χ)) (d := T (𝕜 := R) (J ε₁ ε₂ χ)) (hj ψ) (hj ψ)
    5 1 3 (by norm_num) (by norm_num)
  have AB := vacCoeff₂_prod (b := T (𝕜 := R) (J ε₁ ε₂ χ)) (d := J ε₁ ε₂ χ) (hj ψ) (hTj ψ)
    5 2 2 (by norm_num) (by norm_num)
  have BL := vacCoeff₂_prod (b := J ε₁ ε₂ χ) (d := vac (𝕜 := R)) (hTj ψ) hL' 5 4 0
    (by norm_num) (by norm_num)
  have BR := vacCoeff₂_prod (b := J ε₁ ε₂ χ) (d := R') (hTj ψ) (hv ψ) 5 1 3
    (by norm_num) (by norm_num)
  have BA := vacCoeff₂_prod (b := J ε₁ ε₂ χ) (d := T (𝕜 := R) (J ε₁ ε₂ χ)) (hTj ψ) (hj ψ)
    5 2 2 (by norm_num) (by norm_num)
  have BB := vacCoeff₂_prod (b := J ε₁ ε₂ χ) (d := J ε₁ ε₂ χ) (hTj ψ) (hTj ψ)
    5 3 1 (by norm_num) (by norm_num)
  rw [hL, vac_neg_one, map_smul, vacCoeff_vac, vacCoeff_vac] at LL
  rw [hR, vac_neg_one, map_smul, vacCoeff_vac, vacCoeff_vac] at RR
  rw [v1 _ _ (by norm_num), map_zero, zero_mul] at LR
  rw [v0 _ _ (by norm_num), map_zero, mul_zero] at LA LB
  rw [v0 _ _ (by norm_num), map_zero, zero_mul] at RL RA RB
  rw [v1 _ _ (by norm_num), map_zero, mul_zero] at AL BL
  rw [v1 _ _ (by norm_num), map_zero, zero_mul] at AR BR
  rw [(hJ ψ).one, t3, map_smul, map_smul, vacCoeff_vac, vacCoeff_vac] at AA
  rw [(hJ ψ).two_T, t2, map_smul, map_smul, vacCoeff_vac, vacCoeff_vac] at AB
  rw [(hJ χ).two_T, t2, map_smul, map_smul, vacCoeff_vac, vacCoeff_vac] at BA
  rw [(hJ χ).one, t3, map_smul, map_smul, vacCoeff_vac, vacCoeff_vac] at BB
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LL, LR, LA, LB, RL, RR, RA,
    RB, AL, AR, AA, AB, BL, BR, BA, BB, smul_eq_mul]
  ring

end Equation

/-! ### The value for free bosons and for all parameters -/

theorem map_spin3Pair {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (ε₁ ε₂ ψ : R) :
    f (spin3Pair ε₁ ε₂ ψ) = spin3Pair (f ε₁) (f ε₂) (f ψ) := by
  have h := congrArg (vacCoeff S (f ε₁) (f ε₂) (f ψ))
    ((map_isVertexHom f (rfl : f ε₁ = f ε₁) (rfl : f ε₂ = f ε₂) (rfl : f ψ = f ψ)).map_prod 5
      (spin3 ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ))
  rw [map_spin3] at h
  exact h

section Rational

variable (a b : ℚˣ)

theorem ratInv_rat (n : ℕ) : ratInv ℚ n = (n : ℚ)⁻¹ := rfl

theorem half_rat : ratHalf ℚ = 1 / 2 := rfl

theorem third_rat : ratThird ℚ = 1 / 3 := rfl

theorem level₃_rat : level₃ a b = -((a : ℚ)⁻¹ * (b : ℚ)⁻¹) := by unfold level₃; push_cast; rfl

/-- The value for one free boson. -/
theorem spin3Pair_one : spin3Pair (a : ℚ) b (level₃ a b) = spin3Norm (a : ℚ) b (level₃ a b) := by
  have h1 : spin3Pair (a : ℚ) b (((1 : ℕ) : ℚ) * level₃ a b) =
      2 / 3 * (level₃ a b)⁻¹ := by
    have h := congrArg (toFock a b 1) (spin3_five_eq (a : ℚ) b (((1 : ℕ) : ℚ) * level₃ a b))
    rw [VertexAlgHom.map_prod, map_smul, VertexAlgHom.map_vac, toFock_one_spin3, map_smul, map_smul,
      LinearMap.smul_apply, (boson_current (level₃ a b : ℚ) (0 : Fin 1)).cube_five_cube] at h
    have h' := congrArg FreeBosons.counit h
    rw [map_smul, map_smul, map_smul, map_smul, FreeBosons.vac_eq,
      FreeBosons.counit_vac, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at h'
    rw [← h', third_rat]
    have ha := a.ne_zero
    have hb := b.ne_zero
    rw [level₃_rat]
    field_simp
    norm_num
  rw [Nat.cast_one, one_mul] at h1
  rw [h1]
  have ha := a.ne_zero
  have hb := b.ne_zero
  unfold spin3Norm sigma₂ sigma₃ eps₃
  rw [level₃_rat, ratInv_rat]
  field_simp
  ring

/-- The value for `N` free bosons. -/
theorem spin3Pair_nat (N : ℕ) : spin3Pair (a : ℚ) b ((N : ℚ) * level₃ a b) =
    spin3Norm (a : ℚ) b ((N : ℚ) * level₃ a b) := by
  induction N with
  | zero =>
    have h := spin3Pair_add (a : ℚ) b 0 0
    rw [add_zero] at h
    have h0 : spin3Pair (a : ℚ) b 0 = 0 := by
      unfold centralCharge at h
      linear_combination -h
    rw [Nat.cast_zero, zero_mul, h0]
    unfold spin3Norm
    ring
  | succ N ih =>
    have e : ((N + 1 : ℕ) : ℚ) * level₃ a b = N * level₃ a b + level₃ a b := by push_cast; ring
    rw [e, spin3Pair_add, ih, spin3Pair_one]
    unfold spin3Norm centralCharge
    rw [ratInv_rat, half_rat, third_rat]
    ring

end Rational

/-- The norm of the field of spin three. -/
theorem spin3Pair_eq (ε₁ ε₂ ψ : R) : spin3Pair ε₁ ε₂ ψ = spin3Norm ε₁ ε₂ ψ := by
  have h : spin3Pair Par.e₁ Par.e₂ Par.ψ - spin3Norm Par.e₁ Par.e₂ Par.ψ = 0 := by
    refine par_eq_zero 0 fun a b N _ => ?_
    rw [map_sub, map_spin3Pair, map_spin3Norm, paramHom_e₁, paramHom_e₂, paramHom_ψ, spin3Pair_nat,
      sub_self]
  have h1 := congrArg (paramHom ε₁ ε₂ ψ) (sub_eq_zero.mp h)
  rwa [map_spin3Pair, map_spin3Norm, paramHom_e₁, paramHom_e₂, paramHom_ψ] at h1

/-- **`V₍₅₎V = (1/6)(4σ₂²ψ + 5σ₂σ₃²ψ³ + σ₃⁴ψ⁵ - 3σ₃²ψ²)`.** -/
theorem spin3_five (ε₁ ε₂ ψ : R) : prod (𝕜 := R) 5 (spin3 ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) =
    spin3Norm ε₁ ε₂ ψ • vac (𝕜 := R) := by
  rw [spin3_five_eq, spin3Pair_eq]

end W1Inf

end W1Infinity
