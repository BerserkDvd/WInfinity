module

public import W1Infinity.BosonOPE
public import W1Infinity.VertexAlgebra.Current

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The stress tensor in free bosons

For `N` free bosons of level `φ`, `p φ = -1`, put
`ω_N = u₂ - (p/2) u₁₍₋₁₎u₁ + (q(N-1)/2) T u₁` with `u_s = miura p q φ N s`. By induction on `N`:

* `bosonStress_zero`: `ω₍₀₎ = T`;
* `bosonStress_one`: `ω₍₁₎ u_s = s u_s`;
* `bosonStress_current`: `ω₍ₖ₎ u₁ = 0` for `k ≥ 2`;
* `bosonStress_three`: `ω₍₃₎ ω = c/2` with `c = N - q²φ(N³ - N)`.

The field `u₁`, the sum of the bosons, is a current of level `Nφ` (`isCurrent_miura`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R : Type*} [CommRing R] [Algebra ℚ R]

variable {p q φ : R}

local notation "F" => MultiHeisenbergVOA R
local notation "u" => miura p q φ
local notation "e" => MultiHeisenbergVOA.embedSucc
local notation "h₂" => half R

variable (p q φ) in
/-- The stress tensor of `N` free bosons with background charge. -/
def bosonStress (N : ℕ) : F N φ :=
  u N 2 - (h₂ * p) • prod (𝕜 := R) (-1) (u N 1) (u N 1) +
    (h₂ * q * ((N : R) - 1)) • T (𝕜 := R) (u N 1)

variable (hp : p * φ = -1)
include hp

theorem bosonStress_succ (N : ℕ) :
    bosonStress p q φ (N + 1) = e (bosonStress p q φ N) -
      (h₂ * p) • prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0) +
      (h₂ * q * N) • T (𝕜 := R) (MultiHeisenbergVOA.J 0) -
      (h₂ * q) • T (𝕜 := R) (e (u N 1)) := by
  unfold bosonStress
  have hc : prod (𝕜 := R) (-1) (e (u N 1)) (MultiHeisenbergVOA.J (0 : Fin (N + 1))) =
      prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (e (u N 1)) := by
    have h := embed_creation (R := R) (φ := φ) (-1) (u N 1) (-1) (vac (𝕜 := R))
    rwa [prod_vac_neg_one, prod_vac_neg_one] at h
  have hs := miura_succ_succ p q φ N 1
  rw [hs, miura_one_succ hp]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, embed_prod, hc, ← embed_T]
  have h2 := two_mul_half (R := R)
  have e1 : p • prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J (0 : Fin (N + 1))) (e (u N 1)) =
      (h₂ * p + h₂ * p) • prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (e (u N 1)) := by
    congr 1; linear_combination (-p) * h2
  have e2 : q • T (𝕜 := R) (e (u N 1)) = (h₂ * q + h₂ * q) • T (𝕜 := R) (e (u N 1)) := by
    congr 1; linear_combination (-q) * h2
  rw [e1, e2]
  push_cast
  module

/-- Nonnegative modes of `ω_{N+1}` on the old bosons. -/
theorem bosonStress_embed (N : ℕ) {k : ℤ} (hk : 0 ≤ k) (w : F N φ) :
    prod (𝕜 := R) k (bosonStress p q φ (N + 1)) (e w) =
      e (prod (𝕜 := R) k (bosonStress p q φ N) w) +
        (h₂ * q * k) • e (prod (𝕜 := R) (k - 1) (u N 1) w) := by
  have h1 : (k : R) • prod (𝕜 := R) (k - 1) (MultiHeisenbergVOA.J (0 : Fin (N + 1))) (e w) = 0 := by
    rcases hk.eq_or_lt with rfl | hk
    · rw [Int.cast_zero, zero_smul]
    · rw [J₀_embed (by omega), smul_zero]
  rw [bosonStress_succ hp, map_sub, map_add, map_sub, map_smul, map_smul, map_smul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, embed_prod, J₀_sq_embed hk, smul_zero, sub_zero,
    prod_T_left, prod_T_left, neg_smul, h1, neg_zero, smul_zero, add_zero, embed_prod]
  module

/-- Nonnegative modes of `ω_{N+1}` on the new boson. -/
theorem bosonStress_J₀ (N : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    prod (𝕜 := R) k (bosonStress p q φ (N + 1)) (MultiHeisenbergVOA.J 0) =
      prod (𝕜 := R) (k - 2) (MultiHeisenbergVOA.J 0) (vac (𝕜 := R)) -
        (if k = 2 then q * N * φ else 0) • vac (𝕜 := R) := by
  have h2 := two_mul_half (R := R)
  have h1 : (k : R) • prod (𝕜 := R) (k - 1) (MultiHeisenbergVOA.J (0 : Fin (N + 1)))
      (MultiHeisenbergVOA.J (κ := φ) 0) = (if k = 2 then 2 * φ else 0) • vac (𝕜 := R) := by
    rcases hk.eq_or_lt with rfl | hk
    · rw [Int.cast_zero, zero_smul, ite_eq_right (by omega), zero_smul]
    · rw [J₀_mode_J₀ (by omega)]
      by_cases h : k = 2
      · subst h; rw [ite_eq_left (by omega), ite_eq_left rfl, smul_smul]; push_cast; rfl
      · rw [ite_eq_right (by omega), ite_eq_right h, zero_smul, smul_zero]
  have h3 : (k : R) • prod (𝕜 := R) (k - 1) (e (u N 1)) (MultiHeisenbergVOA.J (κ := φ) 0) = 0 := by
    rcases hk.eq_or_lt with rfl | hk
    · rw [Int.cast_zero, zero_smul]
    · rw [embed_J₀ (by omega), smul_zero]
  rw [bosonStress_succ hp, map_sub, map_add, map_sub, map_smul, map_smul, map_smul,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, embed_J₀ hk, J₀_sq_J₀ hk, prod_T_left, prod_T_left,
    neg_smul, neg_smul, h1, h3, neg_zero, smul_zero, sub_zero, smul_smul]
  have e1 : h₂ * p * (2 * φ) = -1 := by linear_combination (p * φ) * h2 + hp
  rw [e1]
  by_cases h : k = 2
  · rw [ite_eq_left h, ite_eq_left h]
    have e2 : (h₂ * q * N) • -((2 * φ) • vac (𝕜 := R) (V := F (N + 1) φ)) =
        -((q * N * φ) • vac (𝕜 := R)) := by
      rw [smul_neg, smul_smul]
      congr 2; linear_combination (q * N * φ) * h2
    rw [e2]; module
  · rw [ite_eq_right h, ite_eq_right h]; module

/-- `ω₍₀₎` is the translation. -/
theorem bosonStress_zero (N : ℕ) (v : F N φ) :
    prod (𝕜 := R) 0 (bosonStress p q φ N) v = T (𝕜 := R) v := by
  refine stress_zero_eq_T (allWords_J φ) (fun i => ?_) v
  clear v
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [bosonStress_J₀ hp N (le_refl 0), ite_eq_right (by omega), zero_smul, sub_zero, zero_sub,
        prod_neg_two_vac]
    · have h1 : MultiHeisenbergVOA.J (𝕜 := R) (κ := φ) i.succ = e (MultiHeisenbergVOA.J i) :=
        (MultiHeisenbergVOA.renameBosons_J _ _).symm
      rw [h1, bosonStress_embed hp N (le_refl 0), Int.cast_zero, mul_zero, zero_smul, add_zero,
        ih, embed_T]

/-- The fields `u_s` have conformal weight `s`. -/
theorem bosonStress_one (N s : ℕ) :
    prod (𝕜 := R) 1 (bosonStress p q φ N) (u N s) = (s : R) • u N s := by
  induction N generalizing s with
  | zero =>
    cases s with
    | zero => rw [miura_zero, map_neg, map_smul, prod_vac_nonneg _ _ (by omega), smul_zero, neg_zero,
        Nat.cast_zero, zero_smul]
    | succ s => rw [miura_rank_zero, map_zero, smul_zero]
  | succ N ih =>
    cases s with
    | zero => rw [miura_zero, map_neg, map_smul, prod_vac_nonneg _ _ (by omega), smul_zero, neg_zero,
        Nat.cast_zero, zero_smul]
    | succ s =>
      have hb : ∀ w : F N φ, prod (𝕜 := R) 1 (bosonStress p q φ (N + 1)) (e w) =
          e (prod (𝕜 := R) 1 (bosonStress p q φ N) w) := by
        intro w
        rw [bosonStress_embed hp N (by omega), sub_self, miura_one_zero hp, map_zero, smul_zero,
          add_zero]
      have h1 : prod (𝕜 := R) 1 (bosonStress p q φ (N + 1)) (MultiHeisenbergVOA.J 0) =
          (1 : R) • MultiHeisenbergVOA.J 0 := by
        rw [bosonStress_J₀ hp N (by omega), ite_eq_right (by omega), zero_smul, sub_zero, one_smul]
        exact prod_vac_neg_one _
      have hz := bosonStress_zero (q := q) hp (N + 1)
      rw [miura_succ_succ, map_sub, map_add, map_smul, map_smul, hb, ih,
        stress_one_mode (hz _) h1, hb, ih, stress_one_T (hz _), hb, ih]
      simp only [map_smul]
      push_cast
      module

/-- `(u₁)₍₁₎u₁ = Nφ`. The other nonnegative modes vanish (`miura_one_zero`, `miura_one_ge_two`). -/
theorem miura_one_one (N : ℕ) :
    prod (𝕜 := R) 1 (u N 1) (u N 1) = ((N : R) * φ) • vac (𝕜 := R) := by
  have h := miura_current (q := q) hp N 1 0
  rw [ite_eq_left (le_refl _), Nat.sub_self, miura_zero, currCoeff_zero] at h
  have h' : prod (𝕜 := R) 1 (u N 1) (u N 1) =
      -((N : R) - ((1 : ℕ) : R) + 1) • -(φ • vac (𝕜 := R)) := h
  rw [h']; push_cast; module

theorem miura_one_ge_two (N : ℕ) {k : ℤ} (hk : 2 ≤ k) :
    prod (𝕜 := R) k (u N 1) (u N 1) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = ((j + 1 : ℕ) : ℤ) + 1 := ⟨(k - 2).toNat, by omega⟩
  have h := miura_current (q := q) hp N 1 (j + 1)
  rwa [ite_eq_right (by omega)] at h

/-- The sum of `N` free bosons of level `φ` is a current of level `N φ`. -/
theorem isCurrent_miura (N : ℕ) : IsCurrent (R := R) (u N 1) ((N : R) * φ) where
  zero := miura_one_zero hp N _
  one := miura_one_one hp N
  ge_two k hk := miura_one_ge_two hp N (by exact_mod_cast hk)

/-- `ω₍ₖ₎u₁ = 0` for `k ≥ 2`: the current is primary. -/
theorem bosonStress_current (N : ℕ) {k : ℤ} (hk : 2 ≤ k) :
    prod (𝕜 := R) k (bosonStress p q φ N) (u N 1) = 0 := by
  induction N with
  | zero => rw [miura_rank_zero, map_zero]
  | succ N ih =>
    rw [miura_one_succ hp, map_add, bosonStress_embed hp N (by omega), ih, map_zero, zero_add,
      bosonStress_J₀ hp N (by omega), prod_vac_nonneg _ _ (by omega), zero_sub]
    by_cases h : k = 2
    · subst h
      have e1 : (2 : ℤ) - 1 = 1 := by ring
      rw [e1, miura_one_one hp, ite_eq_left rfl, map_smul, embed_vac, smul_smul, ← neg_smul,
        ← add_smul]
      have e2 : h₂ * q * ((2 : ℤ) : R) * (N * φ) + -(q * N * φ) = 0 := by
        have h2 := two_mul_half (R := R)
        push_cast
        linear_combination (q * N * φ) * h2
      rw [e2, zero_smul]
    · rw [miura_one_ge_two hp N (by omega), map_zero, smul_zero, ite_eq_right h, zero_smul,
        neg_zero, add_zero]

/-- `(u₁)₍₂₎ω = 0`. -/
theorem current_bosonStress_two (N : ℕ) :
    prod (𝕜 := R) 2 (u N 1) (bosonStress p q φ N) = 0 := by
  have hc := miura_current (q := q) hp N 2 1
  rw [ite_eq_left (le_refl _), Nat.sub_self, miura_zero, currCoeff_one] at hc
  have hc' : prod (𝕜 := R) 2 (u N 1) (u N 2) =
      (q * (((N : R) - ((2 : ℕ) : R) + 1) * ((N : R) - ((2 : ℕ) : R) + 2))) •
        -(φ • vac (𝕜 := R)) := hc
  have hq : prod (𝕜 := R) 2 (u N 1) (prod (𝕜 := R) (-1) (u N 1) (u N 1)) = 0 := by
    have h := comm_formula_nat (R := R) (u N 1) (u N 1) (u N 1) 2 (-1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    have h' : prod (𝕜 := R) 2 (u N 1) (prod (𝕜 := R) (-1) (u N 1) (u N 1)) = _ := h
    rw [h']
    simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
    rw [miura_one_ge_two hp N (le_refl 2), miura_one_zero hp, miura_one_one hp, map_zero, map_zero,
      LinearMap.zero_apply, smul_zero, map_smul, LinearMap.smul_apply,
      vac_prod_ne _ _ (by omega), smul_zero, smul_zero, map_zero, LinearMap.zero_apply, smul_zero]
    simp
  unfold bosonStress
  rw [map_add, map_sub, map_smul, map_smul, hc', hq, smul_zero, sub_zero, prod_T_right,
    miura_one_ge_two hp N (le_refl 2), map_zero, zero_add]
  have e1 : (2 : ℤ) - 1 = 1 := by ring
  rw [e1, miura_one_one hp, smul_smul, smul_smul, smul_neg, smul_smul, ← neg_smul, ← add_smul]
  convert zero_smul R (vac (𝕜 := R) (V := F N φ)) using 2
  have h2 := two_mul_half (R := R)
  push_cast
  linear_combination (q * ((N : R) - 1) * (N * φ)) * h2

/-- The central charge: `ω₍₃₎ω = (N - q²φ(N³ - N))/2`. -/
theorem bosonStress_three (N : ℕ) :
    prod (𝕜 := R) 3 (bosonStress p q φ N) (bosonStress p q φ N) =
      (h₂ * ((N : R) - q ^ 2 * φ * ((N : R) ^ 3 - N))) • vac (𝕜 := R) := by
  have h2 := two_mul_half (R := R)
  induction N with
  | zero =>
    have h0 : bosonStress p q φ 0 = 0 := by
      unfold bosonStress
      rw [miura_rank_zero, miura_rank_zero, map_zero, map_zero]; simp
    rw [h0, map_zero]; simp
  | succ N ih =>
    -- the action on the four terms of `bosonStress_succ`
    have ω₀ := fun {k : ℤ} (hk : 0 ≤ k) => bosonStress_J₀ (q := q) hp N hk
    have a1 : prod (𝕜 := R) 3 (bosonStress p q φ (N + 1)) (e (bosonStress p q φ N)) =
        (h₂ * ((N : R) - q ^ 2 * φ * ((N : R) ^ 3 - N))) • vac (𝕜 := R) := by
      rw [bosonStress_embed hp N (by omega), ih, map_smul, embed_vac]
      have e1 : (3 : ℤ) - 1 = 2 := by ring
      rw [e1, current_bosonStress_two hp, map_zero, smul_zero, add_zero]
    have a2 : prod (𝕜 := R) 3 (bosonStress p q φ (N + 1))
        (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0)) =
        φ • vac (𝕜 := R) := by
      have h := comm_formula_nat (R := R) (bosonStress p q φ (N + 1)) (MultiHeisenbergVOA.J 0)
        (MultiHeisenbergVOA.J 0) 3 (-1)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at h
      have h' : prod (𝕜 := R) 3 (bosonStress p q φ (N + 1))
        (prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0)) = _ := h
      rw [h']
      simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      rw [ω₀ (by omega : (0 : ℤ) ≤ 3), ω₀ (le_refl 0), ω₀ (by omega : (0 : ℤ) ≤ 1),
        ω₀ (by omega : (0 : ℤ) ≤ 2)]
      have hC1 : Nat.choose 3 1 = 3 := by decide
      have hC2 : Nat.choose 3 2 = 3 := by decide
      have c1 : ¬ ((3 : ℤ) = 2) := by omega
      have c2 : ¬ ((0 : ℤ) = 2) := by omega
      have c3 : ¬ ((1 : ℤ) = 2) := by omega
      simp only [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_true, zero_smul, sub_zero,
        Nat.choose_zero_right, Nat.choose_self, hC1, hC2, Nat.cast_one, one_smul, zero_sub]
      have d1 : (3 : ℤ) - 2 = 1 := by ring
      have d2 : (3 : ℤ) + -1 = 2 := by ring
      have d3 : (2 : ℤ) - 1 = 1 := by ring
      have d4 : (1 : ℤ) - 2 = -1 := by ring
      have d5 : (2 : ℤ) - 2 = 0 := by ring
      have d6 : (2 : ℤ) - 3 = -1 := by ring
      rw [d1, d2, d3, d4, d5, d6, prod_vac_nonneg _ _ (by omega : (0 : ℤ) ≤ 1), map_zero, zero_add,
        prod_neg_two_vac, prod_vac_neg_one, prod_vac_nonneg _ _ (le_refl (0 : ℤ)), zero_sub, map_neg,
        map_smul, LinearMap.neg_apply, LinearMap.smul_apply, vac_prod_ne _ _ (by omega), smul_zero,
        neg_zero, smul_zero, add_zero, map_zero, LinearMap.zero_apply, add_zero, prod_T_left, d3,
        J₀_mode_J₀ (by omega : (0 : ℤ) ≤ 1), ite_eq_left rfl]
      push_cast
      module
    have a3 : prod (𝕜 := R) 3 (bosonStress p q φ (N + 1)) (T (𝕜 := R) (MultiHeisenbergVOA.J 0)) =
        (-(3 * (q * N * φ))) • vac (𝕜 := R) := by
      have e1 : (3 : ℤ) - 1 = 2 := by ring
      have d1 : (3 : ℤ) - 2 = 1 := by ring
      have d5 : (2 : ℤ) - 2 = 0 := by ring
      rw [prod_T_right, e1, ω₀ (by omega : (0 : ℤ) ≤ 3), ω₀ (by omega : (0 : ℤ) ≤ 2),
        ite_eq_right (by omega), ite_eq_left rfl, d1, d5,
        prod_vac_nonneg _ _ (by omega : (0 : ℤ) ≤ 1), prod_vac_nonneg _ _ (le_refl (0 : ℤ)),
        zero_smul, sub_zero, map_zero, zero_add, zero_sub, smul_neg, smul_smul, neg_smul]
      push_cast; rfl
    have a4 : prod (𝕜 := R) 3 (bosonStress p q φ (N + 1)) (T (𝕜 := R) (e (u N 1))) =
        (3 * (q * N * φ)) • vac (𝕜 := R) := by
      have e1 : (3 : ℤ) - 1 = 2 := by ring
      have e2 : (2 : ℤ) - 1 = 1 := by ring
      rw [prod_T_right, e1, bosonStress_embed hp N (by omega), bosonStress_embed hp N (by omega),
        bosonStress_current hp N (by omega), bosonStress_current hp N (by omega), e1, e2,
        miura_one_ge_two hp N (le_refl 2), miura_one_one hp]
      simp only [map_zero, smul_zero, zero_add, map_smul, embed_vac, smul_smul]
      congr 1
      push_cast
      linear_combination (3 * (q * N * φ)) * h2
    conv_lhs => rw [bosonStress_succ hp N, ← bosonStress_succ (q := q) hp N]
    have key : prod (𝕜 := R) 3 (bosonStress p q φ (N + 1)) (bosonStress p q φ (N + 1)) =
        prod (𝕜 := R) 3 (bosonStress p q φ (N + 1)) (e (bosonStress p q φ N) -
          (h₂ * p) • prod (𝕜 := R) (-1) (MultiHeisenbergVOA.J 0) (MultiHeisenbergVOA.J 0) +
          (h₂ * q * N) • T (𝕜 := R) (MultiHeisenbergVOA.J 0) -
          (h₂ * q) • T (𝕜 := R) (e (u N 1))) := by
      rw [← bosonStress_succ hp N]
    rw [key, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, a1, a2, a3, a4]
    simp only [smul_smul, ← sub_smul, ← add_smul]
    congr 1
    push_cast
    linear_combination (-h₂) * hp

end W1Infinity
