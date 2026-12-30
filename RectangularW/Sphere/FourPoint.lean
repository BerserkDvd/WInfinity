module

public import RectangularW.Sphere.PairCorrelators
public import VertexAlgebraTools.DifferentialOperators.TwoSpinPairs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two pairs of degenerate fields

The correlator of two pairs `φ⁻(x₀)φ⁺(x'₀)` and `φ⁻(x₁)φ⁺(x'₁)` of degenerate fields of `W_{1+∞}` with matrix
coefficients, each pair in the channel of the vacuum (`RectangularW.Sphere.PairCorrelators`), is the product of the
two-point functions with a matrix of functions of the cross ratio

`η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`.

There are at least two matrix indices. Let `a, c` be the indices of the fields `φ⁻` and `b, d` those of the fields `φ⁺`
of the first and of the second pair.

* `pairCorrelator_two_same`: for two pairs of the same kind with the mass `e` and the exponent `λ` it is
  `A(η) δ_ab δ_cd + B(η) δ_ad δ_cb` with `g = ε₁/e`, `A(η) = ₂F₁(g, -g; -λ; η)` and
  `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`.
* `pairCorrelator_two_ne`: for two pairs of different kinds it is `δ_ab δ_cd - η δ_ac δ_bd/(ε₃c)`.

If one pair is expanded, the coefficients are the correlators of the currents with the other pair:

* `pairCorrelator_current_same`, `pairCorrelator_current_ne`: the correlators of one pair with the fields `W_s`,
  `s ≥ 1`, of the same and of the other kind.
* `pairCorrelator_two_same_succ`, `pairCorrelator_two_ne_succ`: the two-point functions of the fields `W_s`.

Here `1 + λ` has to be different from `0, 1, 2, …` for the kinds that occur.

*Proof.* The functions of `VertexAlgebraTools.DifferentialOperators.TwoSpinPairs` are normalized solutions of
`H_x G = G H_{x'}`, and there is only one (`eq_pairCorrelator_iff`).

*Sources.* For one copy of the currents the function of two pairs of one kind is the four-point function of
V. G. Knizhnik and A. B. Zamolodchikov, Nucl. Phys. B 247 (1984) 83–103, see E. Kiritsis and V. Niarchos,
arXiv:1011.5900v3, (4.22) and (4.23). For `K = 1` both functions are in K. Papadodimas and S. Raju,
arXiv:1108.3077, (3.6), (3.8) and (3.10), and for `K = 2` the first one is in B. Estienne and B. A. Bernevig,
arXiv:1107.2534v1, (44) and (45).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools Calogero

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
variable {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) {c : R}

/-- **Two pairs of degenerate fields of the same kind.** Let `e` be the mass and `λ` the exponent of the kind, let
`g = ε₁/e`, and let `1 + λ` be different from `0, 1, 2, …`. The correlator of `φ⁻(x₀) φ⁺(x'₀)` and `φ⁻(x₁) φ⁺(x'₁)`,
each pair in the channel of the vacuum, is

`(x'₀ - x₀)^{-1-λ} (x'₁ - x₁)^{-1-λ} (₂F₁(g, -g; -λ; η) + (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η) P)`,
`η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`,

where `P` exchanges the matrix indices of the two pairs. The formula is the same for both kinds. -/
theorem pairCorrelator_two_same (k : Bool) (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) :
    pairCorrelator (I := I) ε₁ ε₂ ε₃ hε c (fun _ : Fin 2 => k) =
      crossMatrix (directSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k))
        (exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k))
          (exchangeAt (ConfigRing 2 R) 0 1) := by
  symm
  rw [eq_pairCorrelator_iff hε fun _ => h0]
  refine ⟨isNormalizedPairMatrix_crossMatrix coeff_zero_directSeries coeff_zero_exchangeSeries fun x y => ?_,
    isMatrixPairSolution_two_same ?_ h0 k⟩
  · rw [exchangeAt]
    split_ifs
    · exact ⟨1, (map_one _).symm⟩
    · exact ⟨0, (map_zero _).symm⟩
  · rw [mul_comm ε₁, Units.mul_inv_cancel_left]

/-- **Two pairs of degenerate fields of different kinds.** Let `1 + λ` be different from `0, 1, 2, …` for the exponents
`λ` of both kinds. The correlator of `φ⁻(x₀) φ⁺(x'₀)`, of one kind, and `φ⁻(x₁) φ⁺(x'₁)`, of the other kind, each pair
in the channel of the vacuum, is

`(x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} (1 - η Pᵗ/(ε₃c))`,   `η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`,

where `Pᵗ` is the partial transpose of the exchange of the matrix indices, and `ε₃c` is the level of the currents of
`𝔰𝔩(I)`. -/
theorem pairCorrelator_two_ne {kind : Fin 2 → Bool} (hk : kind 0 ≠ kind 1)
    (h0 : ∀ i (m : ℕ), IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c (kind i) - m)) :
    pairCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind =
      crossMatrix 1 (-Ring.inverse (ε₃ * c) • PowerSeries.X) (contractionAt (ConfigRing 2 R) 0 1) := by
  have hu : IsUnit ((ε₃ : R) * c) := by
    have h1 := h0 0 1
    rw [Nat.cast_one, add_sub_cancel_left, kindExponent, IsUnit.mul_iff, IsUnit.mul_iff] at h1
    exact h1.2.2
  have hμ (i : Fin 2) : ((kindMass ε₂ ε₃ (kind i) : Rˣ) : R) * kindExponent ε₁ ε₂ ε₃ c (kind i) = ε₁ * (ε₃ * c) := by
    rw [kindExponent, mul_left_comm, Units.mul_inv_cancel_left]
  symm
  rw [eq_pairCorrelator_iff hε h0]
  refine ⟨isNormalizedPairMatrix_crossMatrix PowerSeries.coeff_zero_one
    (by rw [map_smul, PowerSeries.coeff_zero_X, smul_zero]) fun x y => ?_,
    isMatrixPairSolution_two_ne (fun i => by simpa using h0 i 0) (hμ 0) (hμ 1)
      (kindMass_add ε₁ ε₂ ε₃ hε hk) ?_ hk⟩
  · rw [contractionAt]
    split_ifs
    · exact ⟨1, (map_one _).symm⟩
    · exact ⟨0, (map_zero _).symm⟩
  · linear_combination ε₁ * Ring.mul_inverse_cancel _ hu

/-! ### Currents between two degenerate fields, and two-point functions -/

omit [Algebra ℚ R] in
/-- The coefficients of `-fη`. -/
private theorem coeff_succ_neg_smul_X (f : R) (m : ℕ) :
    ((-f) • PowerSeries.X : PowerSeries R).coeff (m + 1) = if m = 0 then -f else 0 := by
  rw [map_smul, PowerSeries.coeff_X, smul_eq_mul]
  by_cases hm : m = 0
  · rw [hm, ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hm, ite_eq_right (by omega), mul_zero]

/-- **Currents between two degenerate fields of the same kind.** Let `1 + λ` be different from `0, 1, 2, …`. The
correlator of the pair `φ⁻(x₀) φ⁺(x'₀)` and the field `W_{q+1}(x₁)`, divided by the two-point function of the pair, is

`∑_{m ≤ q} C(q, m) (A_{m+1} + B_{m+1} P) (x'₀ - x₀)^{m+1}/((x₀ - x₁)^{m+1} (x'₀ - x₁)^{q+1})`,

where `Aₘ` and `Bₘ` are the coefficients of the two series in `pairCorrelator_two_same`. Here it is a power series in
the variable `x'₀ - x₀`, and the equation is multiplied by `(x'₀ - x₁)^{q+1}`. The matrix element `(x, y)` contains the
field `W_{q+1}^{x₁y₁}` and the fields `φ⁻` and `φ⁺` with the indices `x₀` and `y₀`. -/
theorem pairCorrelator_current_same (k : Bool) (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) (q : ℕ)
    (x y : Fin 2 → I) : (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X) ^ (q + 1) *
        PowerSeries.mk (fun p => pairCorrelator ε₁ ε₂ ε₃ hε c (fun _ : Fin 2 => k) ![p, q + 1] x y) =
      ∑ m ∈ Finset.range (q + 1), PowerSeries.C ((q.choose m : R) • ConfigRing.invDiff0 0 1 ^ (m + 1) *
        ((directSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) • 1 +
          (exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) •
            exchangeAt (ConfigRing 2 R) 0 1 : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) x y) *
              PowerSeries.X ^ (m + 1) := by
  rw [pairCorrelator_two_same hε k h0]
  exact crossMatrix_column _ _ _ q x y

/-- **The two-point functions of the currents of one kind.** Let `1 + λ` be different from `0, 1, 2, …`. With the
coefficients `Aₘ` and `Bₘ` of the two series in `pairCorrelator_two_same`

`⟨W_{p+1}(x₀) W_{q+1}(x₁)⟩ = (x₀ - x₁)^{-p-q-2} ∑_{m ≤ p} (-1)^{p-m} C(q, m) C(p-m+q, q) (A_{m+1} + B_{m+1} P)`. -/
theorem pairCorrelator_two_same_succ (k : Bool) (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) (p q : ℕ) :
    pairCorrelator (I := I) ε₁ ε₂ ε₃ hε c (fun _ : Fin 2 => k) ![p + 1, q + 1] =
      (ConfigRing.invDiff0 0 1 ^ (p + q + 2) : ConfigRing 2 R) • ∑ m ∈ Finset.range (p + 1),
        ((-1) ^ (p - m) * (q.choose m * (p - m + q).choose q) : R) •
          ((directSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) • 1 +
            (exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) •
              exchangeAt (ConfigRing 2 R) 0 1) := by
  rw [pairCorrelator_two_same hε k h0, crossMatrix_succ]

variable {kind : Fin 2 → Bool} (hk : kind 0 ≠ kind 1)
  (h0 : ∀ i (m : ℕ), IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c (kind i) - m))
include hk h0

/-- **Currents between two degenerate fields of the other kind.** Let `1 + λ` be different from `0, 1, 2, …` for both
kinds. The correlator of the pair `φ⁻(x₀) φ⁺(x'₀)` of one kind and the field `W_{q+1}(x₁)` of the other kind, divided by
the two-point function of the pair, is `-(ε₃c)⁻¹ (x'₀ - x₀)/((x₀ - x₁)(x'₀ - x₁)^{q+1}) Pᵗ`. Here it is a power series
in the variable `x'₀ - x₀`, and the equation is multiplied by `(x'₀ - x₁)^{q+1}`. -/
theorem pairCorrelator_current_ne (q : ℕ) (x y : Fin 2 → I) :
    (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X) ^ (q + 1) *
        PowerSeries.mk (fun p => pairCorrelator ε₁ ε₂ ε₃ hε c kind ![p, q + 1] x y) =
      PowerSeries.C (-Ring.inverse (ε₃ * c) • ConfigRing.invDiff0 0 1 * contractionAt (ConfigRing 2 R) 0 1 x y) *
        PowerSeries.X := by
  rw [pairCorrelator_two_ne hε hk h0, crossMatrix_column, Finset.sum_eq_single 0]
  · rw [coeff_succ_neg_smul_X, ite_eq_left rfl, zero_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_smul,
      zero_add, Matrix.smul_apply, Nat.choose_zero_right, Nat.cast_one, one_smul, pow_one, pow_one, mul_smul_comm,
      smul_mul_assoc]
  · intro m _ hm
    rw [coeff_succ_neg_smul_X, ite_eq_right hm, zero_smul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      zero_smul, add_zero, Matrix.zero_apply, mul_zero, map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_range.mpr q.succ_pos) h

/-- **The two-point functions of the currents of two kinds.** Let `1 + λ` be different from `0, 1, 2, …` for both kinds.
For fields `W` and `W̃` of different kinds
`⟨W_{p+1}(x₀) W̃_{q+1}(x₁)⟩ = (-1)^{p+1} C(p+q, q) (ε₃c)⁻¹ (x₀ - x₁)^{-p-q-2} Pᵗ`. -/
theorem pairCorrelator_two_ne_succ (p q : ℕ) :
    pairCorrelator (I := I) ε₁ ε₂ ε₃ hε c kind ![p + 1, q + 1] =
      (ConfigRing.invDiff0 0 1 ^ (p + q + 2) : ConfigRing 2 R) •
        ((-1) ^ (p + 1) * (p + q).choose q * Ring.inverse (ε₃ * c)) • contractionAt (ConfigRing 2 R) 0 1 := by
  rw [pairCorrelator_two_ne hε hk h0, crossMatrix_succ, Finset.sum_eq_single 0]
  · rw [coeff_succ_neg_smul_X, ite_eq_left rfl, zero_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_smul,
      zero_add, smul_smul, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    refine congrArg _ (congrArg (· • _) ?_)
    ring
  · intro m _ hm
    rw [coeff_succ_neg_smul_X, ite_eq_right hm, zero_smul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      zero_smul, add_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_range.mpr p.succ_pos) h

end MatW1Inf

end RectangularW
