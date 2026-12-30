module

public import W1Infinity.Calogero.PairCorrelators
public import VertexAlgebraTools.DifferentialOperators.TwoPairs
public import VertexAlgebraTools.Series.Hypergeometric

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Four-point functions of degenerate fields

The correlator of two pairs `φ⁻(x₀)φ⁺(x'₀)` and `φ⁻(x₁)φ⁺(x'₁)` of degenerate fields of `W_{1+∞}`, each pair in the
channel of the vacuum, is the product of the two-point functions with a function of the cross ratio

`η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`.

* `pairCorrelator_two_same`: for two pairs of the same kind `k` it is the hypergeometric function
  `₂F₁(-εₖ₊₁/εₖ, -εₖ₊₂/εₖ; -λₖ; η)`.
* `pairCorrelator_two_ne`: for two pairs of different kinds `k` and `l` it is `1 - η/λⱼ`, where `j` is the third
  direction.

If one pair is expanded, the coefficients are the correlators of the `W`-currents with the other pair:

* `pairCorrelator_current_ne`: let the pair have the kind `k`, and let `U⁽ˡ⁾_s(x₁)`, `s ≥ 1`, be a coefficient of the
  Miura operator of another kind `l`. Their correlator, divided by the two-point function of the pair, is
  `-λₗ(λₗ-1)⋯(λₗ-s+1) λⱼ⁻¹ (x'₀ - x₀)/((x₀ - x₁)(x'₀ - x₁)ˢ)`.
* `pairCorrelator_two_ne_succ`: the two-point functions of the coefficients of two Miura operators of different kinds.

Here `1 + λ` has to be different from `0, 1, 2, …` for the kinds that occur, and for two pairs of the same kind `k` also
`εₖ` has to be invertible.

For `W_N` these functions are known. Fateev and Litvinov, arXiv:0709.3806, (2.35)–(2.41), express four-point functions
with a degenerate field by hypergeometric functions, for every central charge. Papadodimas and Raju, arXiv:1108.3077,
§3.1, write out four-point functions with two pairs of degenerate fields for the minimal models, the cosets
`SU(N)_κ × SU(N)₁ / SU(N)_{κ+1}`. In (3.6), (3.8) and (3.10) the parts in the channel of the identity are, up to powers
of the differences, the functions of `η` above, for `λ₁ = N`, `λ₂ = N/(κ+N)` and `λ₃ = -N/(κ+N+1)`. For fields of one
kind Gaiotto and Zeng, arXiv:2603.08783, derive the differential equation of the hypergeometric function from
`H_x G = H_{x'} G`, see their (3.29)–(3.31).

*Proof.* The functions of `VertexAlgebraTools.DifferentialOperators.TwoPairs` are normalized solutions of
`H_x G = H_{x'} G`, and there is only one (`eq_pairCorrelator_iff`). -/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open VertexAlgebraTools Calogero FormalCalculus
open MvPowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

variable {ε : Fin 3 → R} (hε : ∑ i, ε i = 0) {ψ : R}

omit [Algebra ℚ R] in
/-- The sum and the product of the parameters, for three different directions. -/
theorem sum_prod_of_ne (ε : Fin 3 → R) {k l j : Fin 3} (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ε k + ε l + ε j = ∑ i, ε i ∧ ε k * ε l * ε j = ∏ i, ε i := by
  have hj : ∀ i, i = k ∨ i = l ∨ i = j := by decide +revert
  have hu : (Finset.univ : Finset (Fin 3)) = {k, l, j} := by ext i; simpa using hj i
  constructor
  · rw [hu, Finset.sum_insert (by simp [hkl, hjk.symm]), Finset.sum_pair hjl.symm, add_assoc]
  · rw [hu, Finset.prod_insert (by simp [hkl, hjk.symm]), Finset.prod_pair hjl.symm, mul_assoc]

omit [Algebra ℚ R] in
/-- `λⱼ = -εₖεₗψ` for three different directions. -/
theorem exponent_of_ne (ε : Fin 3 → R) (ψ : R) {k l j : Fin 3} (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    exponent ε ψ j = -(ε k * ε l * ψ) := by
  have h : (k = j + 1 ∧ l = j + 2) ∨ (k = j + 2 ∧ l = j + 1) := by decide +revert
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [exponent, rot_zero, rot_one]
  ring

omit [Algebra ℚ R] in
/-- If `λₖ` is a unit, so are `ψ` and the parameters `εₗ` with `l ≠ k`. -/
theorem isUnit_of_isUnit_exponent {k : Fin 3} (h : IsUnit (exponent ε ψ k)) :
    IsUnit ψ ∧ ∀ l, l ≠ k → IsUnit (ε l) := by
  rw [exponent, IsUnit.neg_iff, IsUnit.mul_iff, IsUnit.mul_iff] at h
  refine ⟨h.2, fun l hl => ?_⟩
  obtain rfl | rfl : l = rot k 0 ∨ l = rot k 1 := by
    revert hl
    fin_cases k <;> fin_cases l <;> simp [rot_zero, rot_one]
  · exact h.1.1
  · exact h.1.2

/-- **Two pairs of degenerate fields of the same kind.** Let `εₖ` be invertible, and let `1 + λ`, `λ = λₖ`, be different
from `0, 1, 2, …`. The correlator of `φ⁻(x₀) φ⁺(x'₀)` and `φ⁻(x₁) φ⁺(x'₁)`, each pair in the channel of the vacuum, is

`(x'₀ - x₀)^{-1-λ} (x'₁ - x₁)^{-1-λ} ₂F₁(-εₖ₊₁/εₖ, -εₖ₊₂/εₖ; -λ; η)`,
`η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`.

This is the solution of the differential equation (3.31) of Gaiotto and Zeng, arXiv:2603.08783, in the channel of the
identity, with `g(g+1) = -εₖ₊₁εₖ₊₂/εₖ²`. -/
theorem pairCorrelator_two_same {k : Fin 3} (hk : IsUnit (ε k)) (h0 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ k - m)) :
    pairCorrelator ε hε ψ (fun _ : Fin 2 => k) = crossFamily (hypergeometricSeries (-(ε (rot k 0) * Ring.inverse (ε k)))
      (-(ε (rot k 1) * Ring.inverse (ε k))) (-exponent ε ψ k)) := by
  symm
  rw [eq_pairCorrelator_iff hε (fun _ => hk) fun _ => h0]
  have hi := Ring.mul_inverse_cancel _ hk
  have hp := mul_rot ε k
  have hs : ε (rot k 0) + ε (rot k 1) + ε k = 0 := by
    have h := (Equiv.sum_comp (rot k) ε).trans hε
    rwa [Fin.sum_univ_three, rot_two] at h
  have hc : ∀ m : ℕ, IsUnit (-exponent ε ψ k + m) := fun m => by
    have h := (h0 (m + 1)).neg
    rwa [show -(1 + exponent ε ψ k - ((m + 1 : ℕ) : R)) = -exponent ε ψ k + m by push_cast; ring] at h
  refine ⟨isNormalizedPair_crossFamily (coeff_zero_hypergeometricSeries _ _ _),
    isPairSolution_series (β := -(ε (rot k 0) * Ring.inverse (ε k))) ?_ ?_ (coeff_zero_hypergeometricSeries _ _ _)
    fun m => ?_⟩
  · simpa using h0 0
  · rw [Ring.mul_inverse_rev, ← hp]
    linear_combination (2 * ε (rot k 0) * ε k * Ring.inverse (ε k) ^ 2) * hs -
      (2 * ε (rot k 0) * ε k * Ring.inverse (ε k)) * hi
  · rw [show (m : R) - exponent ε ψ k = -exponent ε ψ k + m by ring, coeff_succ_hypergeometricSeries _ _ hc]
    congr 1
    linear_combination (m - ε (rot k 0) * Ring.inverse (ε k)) * (hi - Ring.inverse (ε k) * hs)

/-- **Two pairs of degenerate fields of different kinds** `k ≠ l`. Let `j` be the third direction, and let `1 + λₖ` and
`1 + λₗ` be different from `0, 1, 2, …`. The correlator of `φ⁻(x₀) φ⁺(x'₀)`, of the kind `k`, and `φ⁻(x₁) φ⁺(x'₁)`, of
the kind `l`, each pair in the channel of the vacuum, is

`(x'₀ - x₀)^{-1-λₖ} (x'₁ - x₁)^{-1-λₗ} (1 - η/λⱼ)`,   `η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`. -/
theorem pairCorrelator_two_ne {k l j : Fin 3} (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (h0 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ k - m)) (h1 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ l - m)) :
    pairCorrelator ε hε ψ ![k, l] =
      crossFamily (1 - PowerSeries.C (Ring.inverse (exponent ε ψ j)) * PowerSeries.X) := by
  have hk := isUnit_of_isUnit_exponent (ε := ε) (ψ := ψ) (k := k) (by simpa using h0 1)
  have hl := isUnit_of_isUnit_exponent (ε := ε) (ψ := ψ) (k := l) (by simpa using h1 1)
  have ha := hl.2 k hkl
  have hb := hk.2 l hkl.symm
  symm
  rw [eq_pairCorrelator_iff hε (fun i => by fin_cases i <;> assumption) fun i => by fin_cases i <;> assumption]
  obtain ⟨h2, h3⟩ := sum_prod_of_ne ε hkl hjk hjl
  rw [hε] at h2
  -- the third exponent
  have hu := Ring.mul_inverse_cancel _ ((ha.mul hb).mul hk.1)
  have hj := exponent_of_ne ε ψ hkl hjk hjl
  have hi : Ring.inverse (exponent ε ψ j) = -Ring.inverse (ε k * ε l * ψ) :=
    left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (hj ▸ ((ha.mul hb).mul hk.1).neg)) (by rw [hj, neg_mul_neg, hu])
  rw [hi, map_neg, neg_mul, sub_neg_eq_add]
  have hv := Ring.mul_inverse_cancel _ (ha.mul hb)
  refine ⟨isNormalizedPair_crossFamily (by simp), ?_⟩
  rw [crossFamily, show (1 + PowerSeries.C (Ring.inverse (ε k * ε l * ψ)) *
    PowerSeries.X : PowerSeries R).subst (crossRatio R) =
    1 + C (Ring.inverse (ε k * ε l * ψ)) * crossRatio R from ?_]
  · refine isPairSolution_linear (μ := (∏ i, ε i) * ψ) (fun i => ?_) ?_ ?_ ?_ ?_
    · fin_cases i
      · simpa using h0 0
      · simpa using h1 0
    · have h := mul_exponent ε ψ k
      change -ε k * exponent ε ψ k = _
      linear_combination -h
    · have h := mul_exponent ε ψ l
      change -ε l * exponent ε ψ l = _
      linear_combination -h
    · change (∏ i, ε i) * Ring.inverse (ε k * ε l) + (∏ i, ε i) * Ring.inverse (ε l * ε k) = 2 * (-ε k + -ε l)
      rw [mul_comm (ε l), ← h3]
      linear_combination 2 * ε j * hv + 2 * h2
    · change Ring.inverse (ε k * ε l * ψ) * ((∏ i, ε i) * ψ) = -ε k + -ε l
      rw [← h3]
      linear_combination ε j * hu + h2
  · have hS := hasSubst_crossRatio (R := R)
    rw [PowerSeries.subst_add hS, ← PowerSeries.smul_eq_C_mul, PowerSeries.subst_smul hS, PowerSeries.subst_X hS,
      ← PowerSeries.coe_substAlgHom hS, map_one, smul_eq_C_mul]

omit [Algebra ℚ R] in
/-- The coefficients of `1 - fX`. -/
private theorem coeff_succ_linear (f : R) (m : ℕ) :
    (1 - PowerSeries.C f * PowerSeries.X : PowerSeries R).coeff (m + 1) = if m = 0 then -f else 0 := by
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  by_cases hm : m = 0
  · rw [hm, ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hm, ite_eq_right (by omega), mul_zero, neg_zero]

/-- **`W`-currents between two degenerate fields of another kind.** Let `k ≠ l`, let `j` be the third direction, and let
`1 + λₖ` and `1 + λₗ` be different from `0, 1, 2, …`. The correlator of a pair of the kind `k` and the field
`W_{q+1} = U⁽ˡ⁾_{q+1}/(λₗ(λₗ-1)⋯(λₗ-q))` at `x₁`, divided by the two-point function of the pair, is
`-λⱼ⁻¹ (x'₀ - x₀)/((x₀ - x₁)(x'₀ - x₁)^{q+1})`. Here it is a power series in the variable `x'₀ - x₀`, and the equation
is multiplied by `(x'₀ - x₁)^{q+1}`. -/
theorem pairCorrelator_current_ne {k l j : Fin 3} (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (h0 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ k - m)) (h1 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ l - m)) (q : ℕ) :
    (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X) ^ (q + 1) *
        PowerSeries.mk (fun p => pairCorrelator ε hε ψ ![k, l] ![p, q + 1]) =
      PowerSeries.C (-Ring.inverse (exponent ε ψ j) • ConfigRing.invDiff0 0 1) * PowerSeries.X := by
  rw [pairCorrelator_two_ne hε hkl hjk hjl h0 h1, crossFamily_column, Finset.sum_eq_single 0]
  · rw [coeff_succ_linear, ite_eq_left rfl, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one, pow_one]
  · intro m _ hm
    rw [coeff_succ_linear, ite_eq_right hm, mul_zero, zero_smul, map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_range.mpr q.succ_pos) h

/-- **The two-point functions of the currents of two kinds** `k ≠ l`. Let `1 + λₖ` and `1 + λₗ` be different from
`0, 1, 2, …`. With `W⁽ᵏ⁾_s = U⁽ᵏ⁾_s/(λₖ(λₖ-1)⋯(λₖ-s+1))` and the third direction `j`:
`⟨W⁽ᵏ⁾_{p+1}(x₀) W⁽ˡ⁾_{q+1}(x₁)⟩ = (-1)^{p+1} C(p+q, q) λⱼ⁻¹ (x₀ - x₁)^{-p-q-2}`. -/
theorem pairCorrelator_two_ne_succ {k l j : Fin 3} (hkl : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (h0 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ k - m)) (h1 : ∀ m : ℕ, IsUnit (1 + exponent ε ψ l - m)) (p q : ℕ) :
    pairCorrelator ε hε ψ ![k, l] ![p + 1, q + 1] =
      ((-1) ^ (p + 1) * (p + q).choose q * Ring.inverse (exponent ε ψ j)) • ConfigRing.invDiff0 0 1 ^ (p + q + 2) := by
  rw [pairCorrelator_two_ne hε hkl hjk hjl h0 h1, crossFamily_succ, Finset.sum_eq_single 0]
  · rw [coeff_succ_linear, ite_eq_left rfl, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    congr 1
    ring
  · intro m _ hm
    rw [coeff_succ_linear, ite_eq_right hm, mul_zero]
  · exact fun h => absurd (Finset.mem_range.mpr p.succ_pos) h

end W1Infinity.Calogero
