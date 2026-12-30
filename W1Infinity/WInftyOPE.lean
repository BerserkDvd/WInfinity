module

public import W1Infinity.WInftyConstants

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The operator products of `W_∞` in terms of `(ε₁, ε₂, ψ)`

For every `ℚ`-algebra `R` and invertible `ψ`, the algebra `W_∞` is the member of the universal
two-parameter family of operator products with

* central charge `c - 1 = -1 - σ₂ψ - σ₃²ψ³`;
* `μ = -(8 + 4σ₂ψ + σ₃²ψ³)/(2ψ)` (`muOf`);
* `ρ = 1/(2ψ)` (`rhoOf`)

(`wInftyOPE`). All operator products of `T'` and `W` follow from these by the closure theorem.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra

/-! ### Base change of the operator products -/

/-- Transport the OPE identities along a semilinear vertex homomorphism whose image stress tensor generates
translation on the target. -/
theorem WInfinityOPE.map {R S V W : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    {σ : R →+* S} [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W] [Module S W]
    [VertexAlgebra S W] {c μ ρ : R} {τ w : V} (h : WInfinityOPE R c μ ρ τ w) {φ : V →ₛₗ[σ] W}
    (hφ : IsVertexHom φ) (h0 : ∀ x : W, prod (𝕜 := S) 0 (φ τ) x = T (𝕜 := S) x) :
    WInfinityOPE S (σ c) (σ μ) (σ ρ) (φ τ) (φ w) where
  T_zero := h0
  TT_one := by rw [← hφ.map_prod, h.TT_one, map_smulₛₗ, map_ofNat]
  TT_two := by rw [← hφ.map_prod, h.TT_two, map_zero]
  TT_three := by rw [← hφ.map_prod, h.TT_three, map_smulₛₗ, hφ.map_vac, map_mul, map_ratInv]
  TT_ge n hn := by rw [← hφ.map_prod, h.TT_ge n hn, map_zero]
  TW_one := by rw [← hφ.map_prod, h.TW_one, map_smulₛₗ, map_ofNat]
  TW_ge n hn := by rw [← hφ.map_prod, h.TW_ge n hn, map_zero]
  WW_three := by rw [← hφ.map_prod, h.WW_three, map_smulₛₗ, map_mul, map_ofNat]
  WW_four := by rw [← hφ.map_prod, h.WW_four, map_zero]
  WW_five := by
    rw [← hφ.map_prod, h.WW_five, map_smulₛₗ, hφ.map_vac, map_mul, map_mul, map_ratInv]
  WW_ge n hn := by rw [← hφ.map_prod, h.WW_ge n hn, map_zero]
  WW₄_three := by
    rw [← hφ.map_prod, ← hφ.map_prod, h.WW₄_three, map_smulₛₗ]
    simp only [map_sub, map_mul, map_add, map_ofNat]
  WW₄_ge n hn := by rw [← hφ.map_prod, ← hφ.map_prod, h.WW₄_ge n hn, map_zero]
  WW₄_zero := by
    rw [← hφ.map_prod, ← hφ.map_prod, h.WW₄_zero]
    simp only [map_add, map_sub, map_smulₛₗ, hφ.map_T, hφ.map_prod, map_mul, map_ratInv, map_ofNat,
      map_one]

namespace W1Inf

/-! ### The norm of `W` -/

section Norm

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ : R) (ψ : Rˣ)

/-- `(JB)₍₅₎y = B₍₃₎(J₍₁₎y)` for `B` of weight two and `y` of weight three with `J₍ⱼ₎y = 0` for `j ≥ 2`. -/
theorem mulJ_five {B y : W1Inf R ε₁ ε₂ (ψ : R)} (hB : B ∈ wt R ε₁ ε₂ (ψ : R) 2)
    (hy : y ∈ wt R ε₁ ε₂ (ψ : R) 3)
    (h2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (j : ℤ) (J ε₁ ε₂ (ψ : R)) y = 0) :
    prod (𝕜 := R) 5 (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) B) y =
      prod (𝕜 := R) 3 B (prod (𝕜 := R) 1 (J ε₁ ε₂ (ψ : R)) y) := by
  have h5 : ∀ j : ℕ, prod (𝕜 := R) (5 + (j : ℤ)) B y = 0 := fun j =>
    prod_eq_zero_of_wt (by omega) hB hy
  rw [normal_formula, finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h5, h2 j hj, map_zero, map_zero, add_zero], Finset.sum_range_succ, Finset.sum_range_one]
  have e0 : prod (𝕜 := R) ((0 : ℕ) : ℤ) (J ε₁ ε₂ (ψ : R)) y = 0 := current_zero ε₁ ε₂ (ψ : R) y
  have e1 : (5 : ℤ) - 1 - ((1 : ℕ) : ℤ) = 3 := by norm_num
  rw [h5, h5, e0, map_zero, map_zero, map_zero, zero_add, zero_add, zero_add, e1, Nat.cast_one]

/-- For `y`, `z` of weight three `y₍₅₎z = 0` implies `z₍₅₎y = 0`, by the skew-symmetry formula. -/
theorem five_eq_zero {y z : W1Inf R ε₁ ε₂ (ψ : R)} (hy : y ∈ wt R ε₁ ε₂ (ψ : R) 3)
    (hz : z ∈ wt R ε₁ ε₂ (ψ : R) 3) (h : prod (𝕜 := R) 5 y z = 0) : prod (𝕜 := R) 5 z y = 0 := by
  rw [skew_formula]
  refine finiteSum_eq_zero fun j => ?_
  have h1 : prod (𝕜 := R) (5 + (j : ℤ)) y z = 0 := by
    rcases j with _ | j
    · rw [Nat.cast_zero, add_zero, h]
    · exact prod_eq_zero_of_wt (by push_cast; omega) hy hz
  rw [h1, Function.iterate_fixed (map_zero (T (𝕜 := R))), smul_zero]

/-- The norm of `W`. -/
theorem primaryW_five : prod (𝕜 := R) 5 (primaryW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) =
    (spin3Norm ε₁ ε₂ (ψ : R) - 2 * ((ψ⁻¹ : Rˣ) : R) * (centralCharge ε₁ ε₂ (ψ : R) - 1) -
      2 * ratThird R * ((ψ⁻¹ : Rˣ) : R)) • vac (𝕜 := R) := by
  have hJ := isCurrent_J ε₁ ε₂ (ψ : R)
  have hj := J_mem_wt (R := R) (ε₁ := ε₁) (ε₂ := ε₂) (ψ := (ψ : R))
  have hT := stressW_mem_wt ε₁ ε₂ ψ
  have hW := primaryW_mem_wt ε₁ ε₂ ψ
  have hJJ : prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)) ∈ wt R ε₁ ε₂ (ψ : R) 2 :=
    prod_mem_wt hj hj (-1)
  set A := prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (stressW ε₁ ε₂ ψ) with hA
  set B := prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R))
    (J ε₁ ε₂ (ψ : R))) with hB
  have hAw : A ∈ wt R ε₁ ε₂ (ψ : R) 3 := prod_mem_wt hj hT (-1)
  have hBw : B ∈ wt R ε₁ ε₂ (ψ : R) 3 := prod_mem_wt hj hJJ (-1)
  -- the positive modes of `J` on the three vectors
  have w1 : prod (𝕜 := R) 1 (J ε₁ ε₂ (ψ : R)) (primaryW ε₁ ε₂ ψ) = 0 := current_primaryW ε₁ ε₂ ψ 1
  have a1 : prod (𝕜 := R) 1 (J ε₁ ε₂ (ψ : R)) A = (ψ : R) • stressW ε₁ ε₂ ψ := by
    have e : prod (𝕜 := R) 1 (J ε₁ ε₂ (ψ : R)) (stressW ε₁ ε₂ ψ) = 0 := current_stressW ε₁ ε₂ ψ 1
    rw [hA, hJ.one_neg_one, e, map_zero, zero_add]
  have a2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (j : ℤ) (J ε₁ ε₂ (ψ : R)) A = 0 := fun j hj =>
    hJ.ge_two_mul hj (current_stressW ε₁ ε₂ ψ j)
  have b2 : ∀ j : ℕ, 2 ≤ j → prod (𝕜 := R) (j : ℤ) (J ε₁ ε₂ (ψ : R)) B = 0 := fun j hj =>
    hJ.ge_two_cube hj
  -- the pairings
  have AW : prod (𝕜 := R) 5 A (primaryW ε₁ ε₂ ψ) = 0 := by
    rw [hA, mulJ_five ε₁ ε₂ ψ hT hW fun j _ => current_primaryW ε₁ ε₂ ψ j, w1, map_zero]
  have BW : prod (𝕜 := R) 5 B (primaryW ε₁ ε₂ ψ) = 0 := by
    rw [hB, mulJ_five ε₁ ε₂ ψ hJJ hW fun j _ => current_primaryW ε₁ ε₂ ψ j, w1, map_zero]
  have WA := five_eq_zero ε₁ ε₂ ψ hAw hW AW
  have WB := five_eq_zero ε₁ ε₂ ψ hBw hW BW
  have AA : prod (𝕜 := R) 5 A A = ((ψ : R) * (ratHalf R * (centralCharge ε₁ ε₂ (ψ : R) - 1))) •
      vac (𝕜 := R) := by
    have e : prod (𝕜 := R) 3 (stressW ε₁ ε₂ ψ) (stressW ε₁ ε₂ ψ) =
        (ratHalf R * (centralCharge ε₁ ε₂ (ψ : R) - 1)) • vac (𝕜 := R) :=
      congrArg Subtype.val (virasoroW ε₁ ε₂ ψ).omega_three
    nth_rewrite 1 [hA]
    rw [mulJ_five ε₁ ε₂ ψ hT hAw a2, a1, map_smul, e, smul_smul]
  have BA : prod (𝕜 := R) 5 B A = 0 := by
    have e : prod (𝕜 := R) 3 (prod (𝕜 := R) (-1) (J ε₁ ε₂ (ψ : R)) (J ε₁ ε₂ (ψ : R)))
        (stressW ε₁ ε₂ ψ) = 0 := by
      rw [normal_formula]
      refine finiteSum_eq_zero fun j => ?_
      have e1 : (3 : ℤ) + j = ((3 + j : ℕ) : ℤ) := by push_cast; rfl
      rw [e1, current_stressW, current_stressW, map_zero, map_zero, add_zero]
    rw [hB, mulJ_five ε₁ ε₂ ψ hJJ hAw a2, a1, map_smul, e, smul_zero]
  have AB := five_eq_zero ε₁ ε₂ ψ hBw hAw BA
  have BB : prod (𝕜 := R) 5 B B = (6 * (ψ : R) ^ 3) • vac (𝕜 := R) := hJ.cube_five_cube
  -- expand `V = W + (2/ψ) A + (1/(3ψ²)) B`
  have hV : spin3 ε₁ ε₂ (ψ : R) = primaryW ε₁ ε₂ ψ + (2 * ((ψ⁻¹ : Rˣ) : R)) • A +
      (ratThird R * ((ψ⁻¹ : Rˣ) : R) ^ 2) • B := by
    unfold primaryW; rw [hA, hB]; module
  have key := spin3_five ε₁ ε₂ (ψ : R)
  rw [hV] at key
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, AW, BW, WA, WB, AA, BA, AB,
    BB, smul_zero, add_zero, zero_add] at key
  have h1 := inv_mul_unit ψ
  have h2 := two_mul_ratHalf (R := R)
  have h3 := three_mul_ratThird (R := R)
  set ψ' := ((ψ⁻¹ : Rˣ) : R)
  have key' : prod (𝕜 := R) 5 (primaryW ε₁ ε₂ ψ) (primaryW ε₁ ε₂ ψ) =
      spin3Norm ε₁ ε₂ (ψ : R) • vac (𝕜 := R) -
      (2 * ψ' * (2 * ψ' * ((ψ : R) * (ratHalf R * (centralCharge ε₁ ε₂ (ψ : R) - 1)))) +
        ratThird R * ψ' ^ 2 * (ratThird R * ψ' ^ 2 * (6 * (ψ : R) ^ 3))) • vac (𝕜 := R) := by
    rw [← key]; module
  rw [key', ← sub_smul]
  congr 1
  have e3 : ψ' ^ 4 * (ψ : R) ^ 3 = ψ' := by
    linear_combination (ψ' * (ψ' ^ 2 * (ψ : R) ^ 2 + ψ' * ψ + 1)) * h1
  linear_combination (-(4 * ratHalf R * ψ' * (centralCharge ε₁ ε₂ (ψ : R) - 1))) * h1 -
    (2 * ψ' * (centralCharge ε₁ ε₂ (ψ : R) - 1)) * h2 - (6 * ratThird R ^ 2) * e3 -
    (2 * ratThird R * ψ') * h3

end Norm

/-! ### Base change of `W_∞` -/

section Map

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
  {ε₁ ε₂ : R} {ψ : Rˣ} {ε₁' ε₂' : S} {ψ' : Sˣ} (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂')
  (h₃ : f (ψ : R) = ψ')

/-- Base change of `W_∞`. -/
def wMap : WInf ε₁ ε₂ ψ →ₛₗ[f] WInf ε₁' ε₂' ψ' where
  toFun x := ⟨map f h₁ h₂ h₃ x.1, fun n => by
    have h := map_isVertexHom f h₁ h₂ h₃
    have e : map f h₁ h₂ h₃ (J ε₁ ε₂ (ψ : R)) = J ε₁' ε₂' (ψ' : S) := map_gen f h₁ h₂ h₃ 0
    rw [← e, ← h.map_prod, x.2 n, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smulₛₗ _ _ _)

/-- The specialization map on the commutant preserves the vacuum and all vertex products. -/
theorem wMap_isVertexHom : IsVertexHom (wMap f h₁ h₂ h₃) where
  map_vac := Subtype.ext (map_isVertexHom f h₁ h₂ h₃).map_vac
  map_prod n x y := Subtype.ext ((map_isVertexHom f h₁ h₂ h₃).map_prod n x.1 y.1)

include h₃ in
omit [Algebra ℚ R] [Algebra ℚ S] in
/-- A parameter map carrying one unit level to another also carries their inverses to one another. -/
theorem map_inv_unit : f ((ψ⁻¹ : Rˣ) : R) = ((ψ'⁻¹ : Sˣ) : S) := by
  have h : Units.map f.toMonoidHom ψ = ψ' := Units.ext h₃
  rw [← h, ← map_inv]; rfl

/-- Specialization preserves the conformal vector of the commutant. -/
theorem wMap_wT : wMap f h₁ h₂ h₃ (wT ε₁ ε₂ ψ) = wT ε₁' ε₂' ψ' := by
  apply Subtype.ext
  change map f h₁ h₂ h₃ (stressW ε₁ ε₂ ψ) = stressW ε₁' ε₂' ψ'
  have h := map_isVertexHom f h₁ h₂ h₃
  have e : map f h₁ h₂ h₃ (J ε₁ ε₂ (ψ : R)) = J ε₁' ε₂' (ψ' : S) := map_gen f h₁ h₂ h₃ 0
  unfold stressW
  rw [map_sub, map_smulₛₗ, h.map_prod, map_stress, e, map_mul, map_ratHalf, map_inv_unit f h₃]

/-- Specialization preserves the spin-three primary of the commutant. -/
theorem wMap_wW : wMap f h₁ h₂ h₃ (wW ε₁ ε₂ ψ) = wW ε₁' ε₂' ψ' := by
  apply Subtype.ext
  have hT : map f h₁ h₂ h₃ (stressW ε₁ ε₂ ψ) = stressW ε₁' ε₂' ψ' :=
    congrArg Subtype.val (wMap_wT f h₁ h₂ h₃)
  change map f h₁ h₂ h₃ (primaryW ε₁ ε₂ ψ) = primaryW ε₁' ε₂' ψ'
  have h := map_isVertexHom f h₁ h₂ h₃
  have e : map f h₁ h₂ h₃ (J ε₁ ε₂ (ψ : R)) = J ε₁' ε₂' (ψ' : S) := map_gen f h₁ h₂ h₃ 0
  unfold primaryW
  rw [map_sub, map_sub, map_smulₛₗ, map_smulₛₗ, h.map_prod, h.map_prod, h.map_prod, map_spin3, hT, e,
    map_mul, map_mul, map_pow, map_ratThird, map_inv_unit f h₃, map_ofNat]

end Map

/-! ### The constants -/

section Constants

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The constant `μ` of `W_∞`: `W₍₃₎W = 2μT'`. -/
def muOf (ε₁ ε₂ : R) (ψ : Rˣ) : R := -(ratHalf R * ((ψ⁻¹ : Rˣ) : R) *
  (8 + 4 * sigma₂ ε₁ ε₂ * ψ + sigma₃ ε₁ ε₂ ^ 2 * (ψ : R) ^ 3))

/-- The constant `ρ` of `W_∞`. -/
def rhoOf (ψ : Rˣ) : R := ratHalf R * ((ψ⁻¹ : Rˣ) : R)

/-- The spin-three coefficient `μ` commutes with specialization at a unit level. -/
theorem map_muOf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {ε₁ ε₂ : R} {ψ : Rˣ} {ψ' : Sˣ}
    (h₃ : f (ψ : R) = ψ') : f (muOf ε₁ ε₂ ψ) = muOf (f ε₁) (f ε₂) ψ' := by
  unfold muOf
  simp only [map_neg, map_mul, map_add, map_pow, map_ratHalf, map_sigma₂, map_sigma₃, map_ofNat,
    map_inv_unit f h₃, h₃]

/-- The coefficient `ρ` commutes with specialization at a unit level. -/
theorem map_rhoOf {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {ψ : Rˣ} {ψ' : Sˣ}
    (h₃ : f (ψ : R) = ψ') : f (rhoOf ψ) = rhoOf ψ' := by
  unfold rhoOf
  rw [map_mul, map_ratHalf, map_inv_unit f h₃]

/-- The norm of `W` in terms of `μ` and the central charge. -/
theorem norm_eq_mu (ε₁ ε₂ : R) (ψ : Rˣ) :
    spin3Norm ε₁ ε₂ (ψ : R) - 2 * ((ψ⁻¹ : Rˣ) : R) * (centralCharge ε₁ ε₂ (ψ : R) - 1) -
      2 * ratThird R * ((ψ⁻¹ : Rˣ) : R) =
      ratInv R 3 * (muOf ε₁ ε₂ ψ * (centralCharge ε₁ ε₂ (ψ : R) - 1)) := by
  have h1 := inv_mul_unit ψ
  have h6 := mul_ratInv R (n := 6) (by norm_num)
  push_cast at h6
  have e2 : ratHalf R = 3 * ratInv R 6 := by
    unfold ratHalf ratInv
    rw [← map_ofNat (algebraMap ℚ R) 3, ← map_mul]; norm_num
  have e3 : ratThird R = 2 * ratInv R 6 := by
    unfold ratThird ratInv
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have e3' : ratInv R 3 = 2 * ratInv R 6 := by
    unfold ratInv
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  unfold muOf spin3Norm centralCharge
  rw [e2, e3, e3']
  set ι := ratInv R 6
  set ψ' := ((ψ⁻¹ : Rˣ) : R)
  set a := sigma₂ ε₁ ε₂
  set b := sigma₃ ε₁ ε₂
  linear_combination (-(ι * (4 * a ^ 2 * ψ + 5 * a * b ^ 2 * (ψ : R) ^ 3 + b ^ 4 * (ψ : R) ^ 5 -
    3 * b ^ 2 * (ψ : R) ^ 2))) * h1 - (2 * ψ' * (a * ψ + b ^ 2 * (ψ : R) ^ 3 + 1) +
      ι * ψ' * (8 + 4 * a * ψ + b ^ 2 * (ψ : R) ^ 3) * (a * ψ + b ^ 2 * (ψ : R) ^ 3 + 1)) * h6

end Constants

/-! ### The universal ring `ℚ[ε₁, ε₂, ψ, ψ⁻¹]` -/

section Universal

/-- `ℚ[ε₁, ε₂, ψ, ψ⁻¹]`. -/
abbrev ParInv : Type := Localization.Away Par.ψ

/-- The universal level is nonzero in the polynomial parameter ring. -/
theorem ψ_ne_zero : (Par.ψ : Par) ≠ 0 := MvPolynomial.X_ne_zero _

/-- The powers of the universal level are non-zero-divisors in the parameter ring. -/
theorem parInv_le : Submonoid.powers Par.ψ ≤ nonZeroDivisors Par :=
  powers_le_nonZeroDivisors_of_noZeroDivisors ψ_ne_zero

instance : IsDomain ParInv := IsLocalization.isDomain_localization parInv_le

/-- Localizing at the level embeds the original polynomial parameter ring. -/
theorem parInv_injective : Function.Injective (algebraMap Par ParInv) :=
  IsLocalization.injective ParInv parInv_le

/-- `ψ` as a unit of the universal ring. -/
def ψInv : ParInvˣ := (IsLocalization.Away.algebraMap_isUnit Par.ψ).unit

/-- The chosen unit of the localization has underlying scalar the image of the universal level. -/
theorem coe_ψInv : (ψInv : ParInv) = algebraMap Par ParInv Par.ψ := IsUnit.unit_spec _

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The specialization of the universal ring at `(ε₁, ε₂, ψ)`. -/
def specInv (ε₁ ε₂ : R) (ψ : Rˣ) : ParInv →+* R :=
  IsLocalization.Away.lift Par.ψ (g := paramHom ε₁ ε₂ (ψ : R)) (by rw [paramHom_ψ]; exact ψ.isUnit)

/-- On the original parameter ring, specialization after localization is ordinary parameter evaluation. -/
theorem specInv_algebraMap (ε₁ ε₂ : R) (ψ : Rˣ) (P : Par) :
    specInv ε₁ ε₂ ψ (algebraMap Par ParInv P) = paramHom ε₁ ε₂ (ψ : R) P :=
  IsLocalization.Away.lift_eq _ _ _

/-- Specialization sends the distinguished unit of the localization to the chosen level. -/
theorem specInv_ψInv (ε₁ ε₂ : R) (ψ : Rˣ) : specInv ε₁ ε₂ ψ (ψInv : ParInv) = ψ := by
  rw [coe_ψInv, specInv_algebraMap, paramHom_ψ]

/-- The operator products over the universal ring. -/
theorem wInftyOPE_univ : WInfinityOPE ParInv
    (centralCharge (algebraMap Par ParInv Par.e₁) (algebraMap Par ParInv Par.e₂) ψInv - 1)
    (muOf (algebraMap Par ParInv Par.e₁) (algebraMap Par ParInv Par.e₂) ψInv) (rhoOf ψInv)
    (wT (algebraMap Par ParInv Par.e₁) (algebraMap Par ParInv Par.e₂) ψInv)
    (wW (algebraMap Par ParInv Par.e₁) (algebraMap Par ParInv Par.e₂) ψInv) := by
  obtain ⟨μ, ρ, h⟩ := exists_wInftyOPE (algebraMap Par ParInv Par.e₁) (algebraMap Par ParInv Par.e₂)
    ψInv
  -- the central charge is not zero
  have hc : centralCharge (algebraMap Par ParInv Par.e₁) (algebraMap Par ParInv Par.e₂)
      (ψInv : ParInv) - 1 ≠ 0 := by
    rw [coe_ψInv, ← map_centralCharge, ← map_one (algebraMap Par ParInv), ← map_sub]
    intro h0
    have h1 := parInv_injective (h0.trans (map_zero _).symm)
    have h2 := congrArg (paramHom (0 : ℚ) 0 0) h1
    rw [map_sub, map_centralCharge, paramHom_e₁, paramHom_e₂, paramHom_ψ, map_one, map_zero] at h2
    norm_num [centralCharge] at h2
  have hμ : μ = muOf (algebraMap Par ParInv Par.e₁) (algebraMap Par ParInv Par.e₂) ψInv := by
    have h1 := congrArg Subtype.val h.WW_five
    have h2 := (primaryW_five (algebraMap Par ParInv Par.e₁) (algebraMap Par ParInv Par.e₂)
      ψInv).symm.trans h1
    rw [norm_eq_mu] at h2
    have h3 := smul_vac_eq_zero (sub_eq_zero.mpr h2 |> (sub_smul _ _ _).trans)
    have h4 := mul_ratInv ParInv (n := 3) (by norm_num)
    push_cast at h4
    refine mul_right_cancel₀ hc ?_
    linear_combination (-3 : ParInv) * h3 - ((μ - muOf (algebraMap Par ParInv Par.e₁)
      (algebraMap Par ParInv Par.e₂) ψInv) * (centralCharge (algebraMap Par ParInv Par.e₁)
        (algebraMap Par ParInv Par.e₂) (ψInv : ParInv) - 1)) * h4
  have hρ : 2 * (ψInv : ParInv) * ρ - 1 = 0 := by
    obtain ⟨k, P, hP⟩ := IsLocalization.Away.surj Par.ψ (2 * (ψInv : ParInv) * ρ - 1)
    have hP0 : P = 0 := by
      refine par_eq_zero 3 fun a b N hN3 => ?_
      have hN : (N : ℚ) * level₃ a b ≠ 0 := by
        refine mul_ne_zero (by exact_mod_cast (by omega : N ≠ 0)) fun h0 => ?_
        have h1 := mul_level₃ a b
        rw [h0, mul_zero] at h1
        norm_num at h1
      let g := specInv (a : ℚ) b (Units.mk0 _ hN)
      have h₁ : g (algebraMap Par ParInv Par.e₁) = a := by
        rw [specInv_algebraMap, paramHom_e₁]
      have h₂ : g (algebraMap Par ParInv Par.e₂) = b := by
        rw [specInv_algebraMap, paramHom_e₂]
      have h₃ : g (ψInv : ParInv) = (Units.mk0 _ hN : ℚˣ) := specInv_ψInv _ _ _
      have hO := h.map (wMap_isVertexHom g h₁ h₂ h₃) (by
        rw [wMap_wT]; exact (primaryThree_wInfty (a : ℚ) b (Units.mk0 _ hN)).T_zero)
      rw [wMap_wT, wMap_wW] at hO
      have hr := rho_fock a b N hN hN3 hO
      have h5 := congrArg g hP
      rw [map_mul, map_pow, map_sub, map_mul, map_mul, map_one, map_ofNat, h₃] at h5
      have h6 : g (algebraMap Par ParInv P) = paramHom (a : ℚ) b (N * level₃ a b) P :=
        specInv_algebraMap _ _ _ _
      rw [← h6, ← h5, Units.val_mk0, hr, sub_self, zero_mul]
    rw [hP0, map_zero] at hP
    exact (mul_eq_zero.mp hP).resolve_right (pow_ne_zero _ fun h0 => ψ_ne_zero
      (parInv_injective (h0.trans (map_zero _).symm)))
  have hρ' : ρ = rhoOf ψInv := by
    have h1 := inv_mul_unit ψInv
    have h2 := two_mul_ratHalf (R := ParInv)
    unfold rhoOf
    linear_combination (ratHalf ParInv * ((ψInv⁻¹ : ParInvˣ) : ParInv)) * hρ -
      (2 * ratHalf ParInv * ρ) * h1 - ρ * h2
  rw [← hμ, ← hρ']
  exact h

/-- **The operator products of `W_∞`** at the parameters `(ε₁, ε₂, ψ)`, over any `ℚ`-algebra. -/
theorem wInftyOPE (ε₁ ε₂ : R) (ψ : Rˣ) : WInfinityOPE R (centralCharge ε₁ ε₂ (ψ : R) - 1)
    (muOf ε₁ ε₂ ψ) (rhoOf ψ) (wT ε₁ ε₂ ψ) (wW ε₁ ε₂ ψ) := by
  let g := specInv ε₁ ε₂ ψ
  have h₁ : g (algebraMap Par ParInv Par.e₁) = ε₁ := by rw [specInv_algebraMap, paramHom_e₁]
  have h₂ : g (algebraMap Par ParInv Par.e₂) = ε₂ := by rw [specInv_algebraMap, paramHom_e₂]
  have h₃ : g (ψInv : ParInv) = ψ := specInv_ψInv _ _ _
  have h := wInftyOPE_univ.map (wMap_isVertexHom g h₁ h₂ h₃) (by
    rw [wMap_wT]; exact (primaryThree_wInfty ε₁ ε₂ ψ).T_zero)
  rwa [wMap_wT, wMap_wW, map_sub, map_centralCharge, map_one, map_muOf g h₃, map_rhoOf g h₃, h₁, h₂,
    h₃] at h

end Universal

end W1Inf

end W1Infinity
