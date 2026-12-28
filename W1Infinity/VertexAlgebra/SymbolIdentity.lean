module

public import W1Infinity.VertexAlgebra.SpinContent
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# An identity for symbols that determines the parameter `ρ`

A symbol map `Φ` sends the normally ordered product to a commutative product and kills derivatives
and the products `a₍₀₎b` (`SymbolMap`). In a vertex algebra with the operator products of `W_∞` the
products `W₍₁₎W⁵` and `W⁴₍₁₎W⁴` then satisfy

`5 Φ(W⁴₍₁₎W⁴) = 4 Φ(W₍₁₎W⁵) + ρ (64 Φ(T)Φ(W⁴) - 288 Φ(W)²)`

(`WInfinityOPE.symbol_identity`). For free bosons all terms are explicit in power sums, and the
identity gives `ρ = -p/(2N)` (`rho_of_power_sums`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

section Identity

variable {R V A : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [CommRing A] [Algebra R A]

/-- A map to a commutative algebra that is multiplicative for `₍₋₁₎` and kills derivatives and `₍₀₎`. -/
structure SymbolMap (Φ : V →ₗ[R] A) : Prop where
  map_T : ∀ x : V, Φ (T (𝕜 := R) x) = 0
  map_mul : ∀ x y : V, Φ (prod (𝕜 := R) (-1) x y) = Φ x * Φ y
  map_zero_prod : ∀ x y : V, Φ (prod (𝕜 := R) 0 x y) = 0

variable {Φ : V →ₗ[R] A} (hΦ : SymbolMap Φ)

include hΦ in
theorem SymbolMap.map_neg_two (x y : V) : Φ (prod (𝕜 := R) (-2) x y) = 0 := by
  have h := hΦ.map_mul (T (𝕜 := R) x) y
  rw [hΦ.map_T, zero_mul, prod_T_left] at h
  have e : (-1 : ℤ) - 1 = -2 := by norm_num
  rw [e] at h
  push_cast at h
  rwa [neg_neg, one_smul] at h

variable {c μ ρ : R} {τ w : V}

/-- `W₍ₘ₎` and `T₍ₙ₎` commute up to a mode of `W`, for all integers `m`, `n`. -/
theorem PrimaryThree.mode_int (h : PrimaryThree R c τ w) (m n : ℤ) (x : V) :
    prod (𝕜 := R) m w (prod (𝕜 := R) n τ x) =
      prod (𝕜 := R) n τ (prod (𝕜 := R) m w x) +
        ((m : R) - 2 * (n : R)) • prod (𝕜 := R) (m + n - 1) w x := by
  rw [comm_formula, finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h.w_ge hj, map_zero, LinearMap.zero_apply, smul_zero], Finset.sum_range_succ,
    Finset.sum_range_one]
  have e0 : prod (𝕜 := R) ((0 : ℕ) : ℤ) w τ = (2 : R) • T (𝕜 := R) w := h.w_zero
  have e1 : prod (𝕜 := R) ((1 : ℕ) : ℤ) w τ = (3 : R) • w := h.w_one
  rw [e0, e1, genChoose_zero_right, genChoose_one_right, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply, prod_T_left, Nat.cast_zero, sub_zero, Nat.cast_one]
  push_cast
  module

theorem WInfinityOPE.primaryThree (h : WInfinityOPE R c μ ρ τ w) : PrimaryThree R c τ w :=
  ⟨h.T_zero, h.TT_one, h.TT_two, h.TT_three, h.TT_ge, h.TW_one, h.TW_ge⟩

/-- `(W₍₁₎W)₍₁₎x = W₍₂₎(W₍₀₎x) - W₍₀₎(W₍₂₎x)`. -/
theorem WInfinityOPE.W₄_one (h : WInfinityOPE R c μ ρ τ w) (x : V) :
    prod (𝕜 := R) 1 (prod (𝕜 := R) 1 w w) x =
      prod (𝕜 := R) 2 w (prod (𝕜 := R) 0 w x) - prod (𝕜 := R) 0 w (prod (𝕜 := R) 2 w x) := by
  -- derivatives act on the first factor by lowering the mode
  have hT : ∀ (n : ℤ) (y : V), prod (𝕜 := R) n (T (𝕜 := R) y) x =
      (-(n : R)) • prod (𝕜 := R) (n - 1) y x := fun n y => prod_T_left _ _ _
  have hv : ∀ s : ℕ, 5 ≤ s → ∀ t : ℕ, 1 ≤ t →
      ((T (𝕜 := R))^[t]) (prod (𝕜 := R) (s : ℤ) w w) = 0 := by
    intro s hs t ht
    rcases Nat.lt_or_ge s 6 with h6 | h6
    · have e : s = 5 := by omega
      obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have e5 : prod (𝕜 := R) (s : ℤ) w w = (ratInv R 3 * (μ * c)) • vac (𝕜 := R) := by
        rw [e]; exact h.WW_five
      rw [e5, Function.iterate_succ_apply, map_smul, T_vac, smul_zero, SpinFamily.iter_T_zero]
    · rw [h.WW_ge s h6, SpinFamily.iter_T_zero]
  have h4 : prod (𝕜 := R) 4 w w = 0 := h.WW_four
  have hT0 : ∀ y : V, prod (𝕜 := R) 0 (T (𝕜 := R) y) x = 0 := fun y => by
    rw [hT, Int.cast_zero, neg_zero, zero_smul]
  have n1 : (2 : ℤ) - 1 = 1 := by norm_num
  have n0 : (1 : ℤ) - 1 = 0 := by norm_num
  -- the mode `(W₍₂₎W)₍₀₎` vanishes
  have two : prod (𝕜 := R) 0 (prod (𝕜 := R) 2 w w) x = 0 := by
    have e := skew_even (R := R) w w (k := 2) (by decide) fun s hs =>
      hv (2 + s) (by omega) s (by omega)
    have e1 : prod (𝕜 := R) ((2 + 2 : ℕ) : ℤ) w w = 0 := h4
    have e2 : T (𝕜 := R) (T (𝕜 := R) (T (𝕜 := R) (prod (𝕜 := R) ((2 + 3 : ℕ) : ℤ) w w))) = 0 :=
      hv (2 + 3) (by omega) 3 (by omega)
    rw [e1, e2, map_zero, map_zero, smul_zero, smul_zero, sub_zero, add_zero] at e
    have e3 := congrArg (fun y => prod (𝕜 := R) 0 y x) e
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hT0, add_zero] at e3
    refine eq_zero_of_natCast_smul (R := R) (n := 2) (by norm_num) ?_
    rw [Nat.cast_ofNat, two_smul]
    nth_rewrite 1 [show prod (𝕜 := R) 0 (prod (𝕜 := R) 2 w w) x =
      -prod (𝕜 := R) 0 (prod (𝕜 := R) 2 w w) x from e3]
    exact neg_add_cancel _
  have zero : prod (𝕜 := R) 2 (prod (𝕜 := R) 0 w w) x =
      -prod (𝕜 := R) 1 (prod (𝕜 := R) 1 w w) x := by
    have e := skew_even (R := R) w w (k := 0) (by decide) fun s hs => by
      rcases Nat.lt_or_ge s 5 with h5 | h5
      · have e4 : s = 4 := by omega
        have e5 : prod (𝕜 := R) ((0 + s : ℕ) : ℤ) w w = 0 := by rw [e4]; exact h4
        rw [e5, SpinFamily.iter_T_zero]
      · exact hv (0 + s) (by omega) s (by omega)
    have e3 := congrArg (fun y => prod (𝕜 := R) 2 y x) e
    simp only [map_add, map_sub, map_neg, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, hT 2, n1, hT 1, n0, hT0, smul_zero, add_zero] at e3
    have e2 : prod (𝕜 := R) 0 (prod (𝕜 := R) ((0 + 2 : ℕ) : ℤ) w w) x = 0 := two
    rw [e2, smul_zero, smul_zero, smul_zero, sub_zero] at e3
    refine eq_of_natCast_smul (R := R) (n := 2) (by norm_num) ?_
    rw [Nat.cast_ofNat, two_smul]
    nth_rewrite 1 [show prod (𝕜 := R) 2 (prod (𝕜 := R) 0 w w) x = _ from e3]
    have e6 : prod (𝕜 := R) ((0 + 1 : ℕ) : ℤ) w w = prod (𝕜 := R) 1 w w := rfl
    rw [e6]
    push_cast
    module
  have key := comm_formula_nat (R := R) w w x 2 0
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at key
  have k0 : prod (𝕜 := R) (((2 : ℕ) : ℤ) + 0 - ((0 : ℕ) : ℤ)) (prod (𝕜 := R) ((0 : ℕ) : ℤ) w w) x =
      prod (𝕜 := R) 2 (prod (𝕜 := R) 0 w w) x := by norm_num
  have k1 : prod (𝕜 := R) (((2 : ℕ) : ℤ) + 0 - ((1 : ℕ) : ℤ)) (prod (𝕜 := R) ((1 : ℕ) : ℤ) w w) x =
      prod (𝕜 := R) 1 (prod (𝕜 := R) 1 w w) x := by norm_num
  have k2 : prod (𝕜 := R) (((2 : ℕ) : ℤ) + 0 - ((2 : ℕ) : ℤ)) (prod (𝕜 := R) ((2 : ℕ) : ℤ) w w) x =
      prod (𝕜 := R) 0 (prod (𝕜 := R) 2 w w) x := by norm_num
  have k3 : prod (𝕜 := R) ((2 : ℕ) : ℤ) w (prod (𝕜 := R) 0 w x) =
      prod (𝕜 := R) 2 w (prod (𝕜 := R) 0 w x) := rfl
  have k4 : prod (𝕜 := R) ((2 : ℕ) : ℤ) w x = prod (𝕜 := R) 2 w x := rfl
  rw [k0, k1, k2, k3, k4, zero, two, smul_zero, add_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, Nat.cast_ofNat] at key
  rw [key]
  module

include hΦ in
/-- **The identity that determines `ρ`.** -/
theorem WInfinityOPE.symbol_identity (h : WInfinityOPE R c μ ρ τ w) :
    (5 : R) • Φ (prod (𝕜 := R) 1 (prod (𝕜 := R) 1 w w) (prod (𝕜 := R) 1 w w)) =
      (4 : R) • Φ (prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w (prod (𝕜 := R) 1 w w))) +
        ρ • ((64 : R) • (Φ τ * Φ (prod (𝕜 := R) 1 w w)) - (288 : R) • (Φ w * Φ w)) := by
  have h0 := h.primaryThree
  have n1 : (2 : ℤ) - 1 = 1 := by norm_num
  have n0 : (1 : ℤ) - 1 = 0 := by norm_num
  -- the action of `W₍₂₎` on derivatives
  have hd : ∀ y : V, Φ (prod (𝕜 := R) 2 w (T (𝕜 := R) y)) = (2 : R) • Φ (prod (𝕜 := R) 1 w y) := by
    intro y
    rw [prod_T_right, n1, map_add, hΦ.map_T, zero_add, map_smul]; push_cast; rfl
  have hd1 : ∀ y : V, Φ (prod (𝕜 := R) 1 w (T (𝕜 := R) y)) = 0 := by
    intro y
    rw [prod_T_right, n0, map_add, hΦ.map_T, zero_add, map_smul, hΦ.map_zero_prod, smul_zero]
  have t1 : Φ (prod (𝕜 := R) 2 w (prod (𝕜 := R) (-1) τ (T (𝕜 := R) w))) =
      (2 : R) • (Φ τ * Φ (prod (𝕜 := R) 1 w w)) := by
    have e : (2 : ℤ) + -1 - 1 = 0 := by norm_num
    rw [h0.mode_int, e, map_add, map_smul, hΦ.map_zero_prod, smul_zero, add_zero, hΦ.map_mul, hd,
      mul_smul_comm]
  have t2 : Φ (prod (𝕜 := R) 2 w (prod (𝕜 := R) (-1) (T (𝕜 := R) τ) w)) =
      (6 : R) • (Φ w * Φ w) := by
    have e : (2 : ℤ) + (-1 - 1) - 1 = -1 := by norm_num
    have e' : (-1 : ℤ) - 1 = -2 := by norm_num
    rw [prod_T_left, map_smul, h0.mode_int, e, map_smul, map_add, map_smul, hΦ.map_mul, e',
      hΦ.map_neg_two, zero_add, smul_smul]
    congr 1
    push_cast
    ring
  rw [h.W₄_one, map_sub, hΦ.map_zero_prod, sub_zero, h.WW₄_zero]
  simp only [map_add, map_sub, map_smul, hd, hd1, t1, t2, smul_zero, add_zero]
  have r5 := mul_ratInv R (n := 5) (by norm_num)
  push_cast at r5
  match_scalars
  · linear_combination 4 * r5
  · linear_combination (64 * ρ) * r5
  · linear_combination (-(288 * ρ)) * r5

end Identity

/-! ### Power sums -/

section PowerSums

variable {A : Type*} [CommRing A] [Algebra ℚ A] {N : ℕ} (x : Fin N → A)

/-- The power sums `∑ₖ xₖʳ`. -/
def powSum (r : ℕ) : A := ∑ k, x k ^ r

omit [Algebra ℚ A] in
theorem sum_expand (c₀ c₁ c₂ c₃ c₄ c₅ c₆ : A) :
    ∑ k, (c₀ + c₁ * x k + c₂ * x k ^ 2 + c₃ * x k ^ 3 + c₄ * x k ^ 4 + c₅ * x k ^ 5 + c₆ * x k ^ 6) =
      N * c₀ + c₁ * powSum x 1 + c₂ * powSum x 2 + c₃ * powSum x 3 + c₄ * powSum x 4 +
        c₅ * powSum x 5 + c₆ * powSum x 6 := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, powSum, pow_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {x} {D : Fin N → Derivation ℚ A A} {u : ℚ}
  (hD : ∀ k j, D k (x j) = (if j = k then 1 else 0) - algebraMap ℚ A u)

include hD in
theorem deriv_powSum (k : Fin N) (r : ℕ) : D k (powSum x (r + 1)) =
    ((r : A) + 1) * (x k ^ r - algebraMap ℚ A u * powSum x r) := by
  unfold powSum
  rw [map_sum, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have h : ∀ j, D k (x j ^ (r + 1)) = (if j = k then ((r : A) + 1) * x j ^ r else 0) -
      ((r : A) + 1) * (algebraMap ℚ A u * x j ^ r) := by
    intro j
    rw [Derivation.leibniz_pow, hD, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    split
    · push_cast; ring
    · push_cast; ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ k,
    ite_eq_left (Finset.mem_univ k)]

/-- For centred variables, the identity of symbols determines `ρ` up to the factor
`P₂P₄ - P₂³/N - P₃²`. -/
theorem rho_of_power_sums (hD : ∀ k j, D k (x j) = (if j = k then 1 else 0) - algebraMap ℚ A u)
    (hu : (N : ℚ) * u = 1) (h1 : powSum x 1 = 0) {ρ p φ : ℚ} (hp : p * φ = -1)
    {t s F₄ F₅ I₄₆ I₄₄ : A} (ht : t = algebraMap ℚ A (-(p / 2)) * powSum x 2)
    (hs : s = algebraMap ℚ A (p ^ 2 / 3) * powSum x 3)
    (h4 : F₄ = algebraMap ℚ A φ * ∑ k, D k s * D k s)
    (h5 : F₅ = algebraMap ℚ A φ * ∑ k, D k s * D k F₄)
    (h46 : I₄₆ = algebraMap ℚ A φ * ∑ k, D k s * D k F₅)
    (h44 : I₄₄ = algebraMap ℚ A φ * ∑ k, D k F₄ * D k F₄)
    (hid : 5 * I₄₄ = 4 * I₄₆ + algebraMap ℚ A ρ * (64 * (t * F₄) - 288 * (s * s))) :
    algebraMap ℚ A (32 * ρ * p ^ 4 + 16 * p ^ 5 * u) *
      (powSum x 2 * powSum x 4 - algebraMap ℚ A u * powSum x 2 ^ 3 - powSum x 3 ^ 2) = 0 := by
  set U := algebraMap ℚ A u with hU
  set P := algebraMap ℚ A p with hP
  set F := algebraMap ℚ A φ with hF
  have hC : ∀ (k : Fin N) (a : ℚ) (y : A), D k (algebraMap ℚ A a * y) = algebraMap ℚ A a * D k y := by
    intro k a y
    rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
  have hUN : (N : A) * U = 1 := by
    rw [hU, ← map_natCast (algebraMap ℚ A), ← map_mul, hu, map_one]
  have hPF : P * F = -1 := by rw [hP, hF, ← map_mul, hp, map_neg, map_one]
  have h3 : algebraMap ℚ A (1 / 3) * 3 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 3, ← map_mul]; norm_num
  have h2 : algebraMap ℚ A (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num
  -- derivatives of the power sums
  have d2 : ∀ k, D k (powSum x 2) = 2 * x k := fun k => by
    have h := deriv_powSum hD k 1
    rw [h1, mul_zero, sub_zero, pow_one] at h
    rw [h]; push_cast; ring
  have d3 : ∀ k, D k (powSum x 3) = 3 * (x k ^ 2 - U * powSum x 2) := fun k => by
    rw [deriv_powSum hD k 2]; push_cast; ring
  have d4 : ∀ k, D k (powSum x 4) = 4 * (x k ^ 3 - U * powSum x 3) := fun k => by
    rw [deriv_powSum hD k 3]; push_cast; ring
  have d5 : ∀ k, D k (powSum x 5) = 5 * (x k ^ 4 - U * powSum x 4) := fun k => by
    rw [deriv_powSum hD k 4]; push_cast; ring
  -- the gradient of `s`
  have hs' : s = algebraMap ℚ A (1 / 3) * (P ^ 2 * powSum x 3) := by
    rw [hs, hP, ← map_pow, ← mul_assoc, ← map_mul]; congr 2; ring
  have ds : ∀ k, D k s = P ^ 2 * (x k ^ 2 - U * powSum x 2) := fun k => by
    rw [hs', hC, hP, ← map_pow, hC, d3, map_pow]
    linear_combination (algebraMap ℚ A p ^ 2 * (x k ^ 2 - U * powSum x 2)) * h3
  -- `F₄` and its gradient
  have e4 : F₄ = algebraMap ℚ A (-p ^ 3) * (powSum x 4 - algebraMap ℚ A u * powSum x 2 ^ 2) := by
    have e := sum_expand x (P ^ 4 * (U * powSum x 2) ^ 2) 0 (-(2 * P ^ 4 * (U * powSum x 2))) 0
      (P ^ 4) 0 0
    rw [h4, Finset.sum_congr rfl fun k _ => show D k s * D k s = P ^ 4 * (U * powSum x 2) ^ 2 +
      0 * x k + -(2 * P ^ 4 * (U * powSum x 2)) * x k ^ 2 + 0 * x k ^ 3 + P ^ 4 * x k ^ 4 +
      0 * x k ^ 5 + 0 * x k ^ 6 by rw [ds]; ring, e, map_neg, map_pow, ← hP, ← hU]
    linear_combination (P ^ 3 * (powSum x 4 - U * powSum x 2 ^ 2)) * hPF +
      (F * P ^ 4 * U * powSum x 2 ^ 2) * hUN
  have hsq : ∀ (k : Fin N) (y : A), D k (y ^ 2) = 2 * y * D k y := fun k y => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have dF4 : ∀ k, D k F₄ = -(4 * P ^ 3) * (x k ^ 3 - U * powSum x 3 - U * powSum x 2 * x k) :=
    fun k => by
      rw [e4, hC, map_sub, hC, d4, hsq, d2, map_neg, map_pow, ← hP, ← hU]; ring
  -- `F₅` and its gradient
  have e5 : F₅ = algebraMap ℚ A (4 * p ^ 4) *
      (powSum x 5 - algebraMap ℚ A (2 * u) * (powSum x 2 * powSum x 3)) := by
    have e := sum_expand x (-(4 * P ^ 5) * (U * powSum x 2 * (U * powSum x 3)))
      (-(4 * P ^ 5) * (U * powSum x 2 * (U * powSum x 2))) (-(4 * P ^ 5) * (-(U * powSum x 3)))
      (-(4 * P ^ 5) * (-(U * powSum x 2) - U * powSum x 2)) 0 (-(4 * P ^ 5)) 0
    rw [h5, Finset.sum_congr rfl fun k _ => show D k s * D k F₄ =
      -(4 * P ^ 5) * (U * powSum x 2 * (U * powSum x 3)) +
      -(4 * P ^ 5) * (U * powSum x 2 * (U * powSum x 2)) * x k +
      -(4 * P ^ 5) * (-(U * powSum x 3)) * x k ^ 2 +
      -(4 * P ^ 5) * (-(U * powSum x 2) - U * powSum x 2) * x k ^ 3 + 0 * x k ^ 4 +
      -(4 * P ^ 5) * x k ^ 5 + 0 * x k ^ 6 by rw [ds, dF4]; ring, e, h1, map_mul, map_mul, map_pow,
      map_ofNat, map_ofNat, ← hP, ← hU]
    linear_combination (-4 * P ^ 4 * (powSum x 5 - 2 * U * powSum x 2 * powSum x 3)) * hPF +
      (-4 * F * P ^ 5 * U * powSum x 2 * powSum x 3) * hUN
  have dF5 : ∀ k, D k F₅ = 4 * P ^ 4 * (5 * (x k ^ 4 - U * powSum x 4) -
      2 * U * (2 * x k * powSum x 3 + 3 * powSum x 2 * (x k ^ 2 - U * powSum x 2))) := fun k => by
    rw [e5, hC, map_sub, hC, d5, Derivation.leibniz, d2, d3, map_mul, map_mul, map_pow, map_ofNat,
      map_ofNat, ← hP, ← hU, smul_eq_mul, smul_eq_mul]
    ring
  -- the two products
  have e46 : I₄₆ = -(4 * P ^ 5) * (5 * powSum x 6 - 11 * U * powSum x 2 * powSum x 4 -
      4 * U * powSum x 3 ^ 2 + 6 * U ^ 2 * powSum x 2 ^ 3) := by
    have e := sum_expand x
      (4 * P ^ 6 * (-(U * powSum x 2)) * (-(5 * U * powSum x 4) + 6 * U ^ 2 * powSum x 2 ^ 2))
      (4 * P ^ 6 * (-(U * powSum x 2)) * (-(4 * U * powSum x 3)))
      (4 * P ^ 6 * (-(5 * U * powSum x 4) + 6 * U ^ 2 * powSum x 2 ^ 2 +
        (-(U * powSum x 2)) * (-(6 * U * powSum x 2))))
      (4 * P ^ 6 * (-(4 * U * powSum x 3)))
      (4 * P ^ 6 * (-(6 * U * powSum x 2) + 5 * (-(U * powSum x 2)))) 0 (4 * P ^ 6 * 5)
    rw [h46, Finset.sum_congr rfl fun k _ => show D k s * D k F₅ =
      4 * P ^ 6 * (-(U * powSum x 2)) * (-(5 * U * powSum x 4) + 6 * U ^ 2 * powSum x 2 ^ 2) +
      4 * P ^ 6 * (-(U * powSum x 2)) * (-(4 * U * powSum x 3)) * x k +
      4 * P ^ 6 * (-(5 * U * powSum x 4) + 6 * U ^ 2 * powSum x 2 ^ 2 +
        (-(U * powSum x 2)) * (-(6 * U * powSum x 2))) * x k ^ 2 +
      4 * P ^ 6 * (-(4 * U * powSum x 3)) * x k ^ 3 +
      4 * P ^ 6 * (-(6 * U * powSum x 2) + 5 * (-(U * powSum x 2))) * x k ^ 4 + 0 * x k ^ 5 +
      4 * P ^ 6 * 5 * x k ^ 6 by rw [ds, dF5]; ring, e, h1]
    linear_combination (4 * P ^ 5 * (5 * powSum x 6 - 11 * U * powSum x 2 * powSum x 4 -
      4 * U * powSum x 3 ^ 2 + 6 * U ^ 2 * powSum x 2 ^ 3)) * hPF +
      (4 * F * P ^ 6 * (5 * U * powSum x 2 * powSum x 4 - 6 * U ^ 2 * powSum x 2 ^ 3)) * hUN
  have e44 : I₄₄ = -(16 * P ^ 5) * (powSum x 6 - U * powSum x 3 ^ 2 -
      2 * U * powSum x 2 * powSum x 4 + U ^ 2 * powSum x 2 ^ 3) := by
    have e := sum_expand x (16 * P ^ 6 * (U * powSum x 3) ^ 2)
      (16 * P ^ 6 * (2 * (U * powSum x 3) * (U * powSum x 2))) (16 * P ^ 6 * (U * powSum x 2) ^ 2)
      (16 * P ^ 6 * (-(2 * (U * powSum x 3)))) (16 * P ^ 6 * (-(2 * (U * powSum x 2)))) 0
      (16 * P ^ 6)
    rw [h44, Finset.sum_congr rfl fun k _ => show D k F₄ * D k F₄ =
      16 * P ^ 6 * (U * powSum x 3) ^ 2 +
      16 * P ^ 6 * (2 * (U * powSum x 3) * (U * powSum x 2)) * x k +
      16 * P ^ 6 * (U * powSum x 2) ^ 2 * x k ^ 2 +
      16 * P ^ 6 * (-(2 * (U * powSum x 3))) * x k ^ 3 +
      16 * P ^ 6 * (-(2 * (U * powSum x 2))) * x k ^ 4 + 0 * x k ^ 5 +
      16 * P ^ 6 * x k ^ 6 by rw [dF4]; ring, e, h1]
    linear_combination (16 * P ^ 5 * (powSum x 6 - U * powSum x 3 ^ 2 -
      2 * U * powSum x 2 * powSum x 4 + U ^ 2 * powSum x 2 ^ 3)) * hPF +
      (16 * F * P ^ 6 * U * powSum x 3 ^ 2) * hUN
  have ht' : t = -(algebraMap ℚ A (1 / 2) * P) * powSum x 2 := by
    rw [ht, hP, ← map_mul, ← map_neg]; congr 2; ring
  rw [map_neg, map_pow, ← hP, ← hU] at e4
  rw [e44, e46, ht', e4, hs'] at hid
  rw [map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_ofNat, map_ofNat, ← hP, ← hU]
  linear_combination (-1 : A) * hid -
    (32 * algebraMap ℚ A ρ * P ^ 4 * powSum x 2 * (powSum x 4 - U * powSum x 2 ^ 2)) * h2 +
    (32 * algebraMap ℚ A ρ * P ^ 4 * powSum x 3 ^ 2 * (algebraMap ℚ A (1 / 3) * 3 + 1)) * h3

end PowerSums

end W1Infinity
