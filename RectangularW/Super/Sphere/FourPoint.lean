module

public import RectangularW.Super.Sphere.PairCorrelators
public import VertexAlgebraTools.DifferentialOperators.TwoSpinPairs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two pairs of degenerate fields, for even and odd indices

This is the version of `RectangularW.Sphere.FourPoint` for matrices whose indices can be even or odd. The correlator of
two pairs `φ⁻(x₀)φ⁺(x'₀)` and `φ⁻(x₁)φ⁺(x'₁)` of degenerate fields of `W_{1+∞}` with matrix coefficients, each pair in
the channel of the vacuum (`RectangularW.Super.Sphere.PairCorrelators`), is the product of the two-point functions with
a matrix of functions of the cross ratio `η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`. There are at least two
matrix indices, with the parities `p`. Let `a, a'` be the indices of the fields `φ⁻` and `b, b'` those of the fields
`φ⁺` of the first and of the second pair.

* `pairCorrelator_two_same`: for two pairs of the same kind with the mass `e` and the exponent `λ` it is
  `A(η) δ_{ab} δ_{a'b'} + (-1)^{|a||a'|} B(η) δ_{ab'} δ_{a'b}` with `g = ε₁/e`, `A(η) = ₂F₁(g, -g; -λ; η)` and
  `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`.
* `pairCorrelator_two_ne`: for two pairs of different kinds it is `δ_{ab} δ_{a'b'} - σ η δ_{aa'} δ_{bb'}/(ε₃c)`. The
  sign `σ` is `(-1)^{|a|}` if the first pair is of the first kind, and `(-1)^{|b|}` otherwise.

The matrix elements contain the sign for the order of the points (`famCor`). The numbers of the even and odd indices do
not occur in these formulas. If one pair is expanded, the coefficients are the correlators of the currents with the
other pair:

* `pairCorrelator_current_same`, `pairCorrelator_current_ne`: the correlators of one pair with the fields `W_s`,
  `s ≥ 1`, of the same and of the other kind.
* `pairCorrelator_two_same_succ`, `pairCorrelator_two_ne_succ`: the two-point functions of the fields `W_s`.

Here `1 + λ` has to be different from `0, 1, 2, …` for the kinds that occur. (Over a general base ring this means that
all `1 + λ - m`, `m = 0, 1, 2, …`, are units.)

*Proof.* As for even indices: the functions of `VertexAlgebraTools.DifferentialOperators.TwoSpinPairs` are normalized
solutions of `H_x G = G H_{x'}`, and there is only one (`eq_pairCorrelator_iff`). For different kinds the constant
matrix `Pᵗ` has the square `(K₁ - K₂)Pᵗ`, where `K₁` is the number of the even and `K₂` the number of the odd indices.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools Calogero
open RectangularW.MatW1Inf (kindMass kindMass_add kindExponent kindMass_mul_kindExponent isUnit_level)

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]
variable {p : I → Parity} {ε₁ : R} {ε₂ ε₃ : Rˣ} (hε : sdim R p * ε₁ + ε₂ + ε₃ = 0) {c : R}

/-- **Two pairs of degenerate fields of the same kind**, for all parities of the matrix indices. Let `e` be the mass and
`λ` the exponent of the kind, let `g = ε₁/e`, and let `1 + λ` be different from `0, 1, 2, …`. The correlator of
`φ⁻(x₀) φ⁺(x'₀)` and `φ⁻(x₁) φ⁺(x'₁)`, each pair in the channel of the vacuum, is

`(x'₀ - x₀)^{-1-λ} (x'₁ - x₁)^{-1-λ} (₂F₁(g, -g; -λ; η) + (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η) P)`,
`η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`,

where `P` is the graded exchange of the matrix indices of the two pairs. The formula is the same for both kinds. -/
theorem pairCorrelator_two_same (k : Bool) (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) :
    pairCorrelator p ε₁ ε₂ ε₃ hε c (fun _ : Fin 2 => k) =
      crossMatrix (directSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k))
        (exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k))
          (superExchangeAt (ConfigRing 2 R) p 0 1) := by
  symm
  rw [eq_pairCorrelator_iff hε fun _ => h0]
  refine ⟨isNormalizedPairMatrix_crossMatrix coeff_zero_directSeries coeff_zero_exchangeSeries fun x y => ?_,
    isMatrixPairSolution_superTwo_same p ?_ h0 k⟩
  · exact ⟨superExchangeAt R p 0 1 x y, by rw [← superExchangeAt_map p (algebraMap R _), Matrix.map_apply]⟩
  · rw [mul_comm ε₁, Units.mul_inv_cancel_left]

/-- **Two pairs of degenerate fields of different kinds.** Let `1 + λ` be different from `0, 1, 2, …` for the exponents
`λ` of both kinds. The correlator of `φ⁻(x₀) φ⁺(x'₀)`, of one kind, and `φ⁻(x₁) φ⁺(x'₁)`, of the other kind, each pair
in the channel of the vacuum, is

`(x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} (1 - η Pᵗ/(ε₃c))`,   `η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`,

where `Pᵗ` is the contraction of the matrix indices with signs, and `ε₃c` is the level of the currents of `𝔰𝔩(K₁|K₂)`.
-/
theorem pairCorrelator_two_ne {kind : Fin 2 → Bool} (hk : kind 0 ≠ kind 1)
    (h0 : ∀ i (m : ℕ), IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c (kind i) - m)) :
    pairCorrelator p ε₁ ε₂ ε₃ hε c kind =
      crossMatrix 1 (-Ring.inverse (ε₃ * c) • PowerSeries.X) (superContractionAt (ConfigRing 2 R) p (kind 0) 0 1) := by
  symm
  rw [eq_pairCorrelator_iff hε h0]
  refine ⟨isNormalizedPairMatrix_crossMatrix PowerSeries.coeff_zero_one
    (by rw [map_smul, PowerSeries.coeff_zero_X, smul_zero]) fun x y => ?_,
    isMatrixPairSolution_superTwo_ne p (fun i => by simpa using h0 i 0) (kindMass_mul_kindExponent ε₁ ε₂ ε₃ c _)
      (kindMass_mul_kindExponent ε₁ ε₂ ε₃ c _)
      (kindMass_add ε₁ ε₂ ε₃ hε hk) ?_ hk⟩
  · exact ⟨superContractionAt R p (kind 0) 0 1 x y, by
      rw [← superContractionAt_map p (algebraMap R _), Matrix.map_apply]⟩
  · linear_combination ε₁ * Ring.mul_inverse_cancel _ (isUnit_level (h0 0))

/-! ### Currents between two degenerate fields, and two-point functions -/

/-- **Currents between two degenerate fields of the same kind.** Let `1 + λ` be different from `0, 1, 2, …`. The
correlator of the pair `φ⁻(x₀) φ⁺(x'₀)` and the field `W_{q+1}(x₁)`, divided by the two-point function of the pair, is

`∑_{m ≤ q} C(q, m) (A_{m+1} + B_{m+1} P) (x'₀ - x₀)^{m+1}/((x₀ - x₁)^{m+1} (x'₀ - x₁)^{q+1})`,

where `Aₘ` and `Bₘ` are the coefficients of the two series in `pairCorrelator_two_same`. Here it is a power series in
the variable `x'₀ - x₀`, and the equation is multiplied by `(x'₀ - x₁)^{q+1}`. The matrix element with the rows
`(a, a')` and the columns `(b, b')` contains the field `W_{q+1}^{a'b'}` and the fields `φ⁻_a` and `φ^{+b}`, with the
sign for the order of the points. -/
theorem pairCorrelator_current_same (k : Bool) (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) (q : ℕ)
    (x y : Fin 2 → I) : (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X) ^ (q + 1) *
        PowerSeries.mk (fun r => pairCorrelator p ε₁ ε₂ ε₃ hε c (fun _ : Fin 2 => k) ![r, q + 1] x y) =
      ∑ m ∈ Finset.range (q + 1), PowerSeries.C ((q.choose m : R) • ConfigRing.invDiff0 0 1 ^ (m + 1) *
        ((directSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) • 1 +
          (exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) •
            superExchangeAt (ConfigRing 2 R) p 0 1 : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) x y) *
              PowerSeries.X ^ (m + 1) := by
  rw [pairCorrelator_two_same hε k h0]
  exact crossMatrix_column _ _ _ q x y

/-- **The two-point functions of the currents of one kind.** Let `1 + λ` be different from `0, 1, 2, …`, and let `Aₘ`
and `Bₘ` be the coefficients of the two series in `pairCorrelator_two_same`. The matrix with the elements
`(-1)^{(|a|+|b|)|b'|} ⟨W_{q+1}^{a'b'}(x₁) W_{r+1}^{ab}(x₀)⟩`, with the rows `(a, a')` and the columns `(b, b')`, is

`(x₀ - x₁)^{-r-q-2} ∑_{m ≤ r} (-1)^{r-m} C(q, m) C(r-m+q, q) (A_{m+1} + B_{m+1} P)`. -/
theorem pairCorrelator_two_same_succ (k : Bool) (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) (r q : ℕ) :
    pairCorrelator p ε₁ ε₂ ε₃ hε c (fun _ : Fin 2 => k) ![r + 1, q + 1] =
      (ConfigRing.invDiff0 0 1 ^ (r + q + 2) : ConfigRing 2 R) • ∑ m ∈ Finset.range (r + 1),
        ((-1) ^ (r - m) * (q.choose m * (r - m + q).choose q) : R) •
          ((directSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) • 1 +
            (exchangeSeries (ε₁ * ((kindMass ε₂ ε₃ k)⁻¹ : Rˣ)) (kindExponent ε₁ ε₂ ε₃ c k)).coeff (m + 1) •
              superExchangeAt (ConfigRing 2 R) p 0 1) := by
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
        PowerSeries.mk (fun r => pairCorrelator p ε₁ ε₂ ε₃ hε c kind ![r, q + 1] x y) =
      PowerSeries.C (-Ring.inverse (ε₃ * c) • ConfigRing.invDiff0 0 1 *
        superContractionAt (ConfigRing 2 R) p (kind 0) 0 1 x y) * PowerSeries.X := by
  rw [pairCorrelator_two_ne hε hk h0]
  exact crossMatrix_linear_column _ _ q x y

/-- **The two-point functions of the currents of two kinds.** Let `1 + λ` be different from `0, 1, 2, …` for both kinds.
For fields `W` and `W̃` of different kinds the matrix with the elements
`(-1)^{(|a|+|b|)|b'|} ⟨W̃_{q+1}^{a'b'}(x₁) W_{r+1}^{ab}(x₀)⟩`, with the rows `(a, a')` and the columns `(b, b')`, is
`(-1)^{r+1} C(r+q, q) (ε₃c)⁻¹ (x₀ - x₁)^{-r-q-2} Pᵗ`. -/
theorem pairCorrelator_two_ne_succ (r q : ℕ) :
    pairCorrelator p ε₁ ε₂ ε₃ hε c kind ![r + 1, q + 1] =
      (ConfigRing.invDiff0 0 1 ^ (r + q + 2) : ConfigRing 2 R) •
        ((-1) ^ (r + 1) * (r + q).choose q * Ring.inverse (ε₃ * c)) •
          superContractionAt (ConfigRing 2 R) p (kind 0) 0 1 := by
  rw [pairCorrelator_two_ne hε hk h0, crossMatrix_linear_succ]
  refine congrArg _ (congrArg (· • _) ?_)
  ring

end MatW1Inf

end RectangularW.Super
