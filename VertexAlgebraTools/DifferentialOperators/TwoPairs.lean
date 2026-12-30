module

public import VertexAlgebraTools.Series.CrossRatio
public import VertexAlgebraTools.DifferentialOperators.CalogeroKernels
public import VertexAlgebraTools.DifferentialOperators.TaylorExpansion

import VertexAlgebraTools.DifferentialOperators.PairDerivatives
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two pairs of points and the cross ratio

Let `(x₀, x'₀)` and `(x₁, x'₁)` be two pairs of points, and let

`η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`.

This file solves the equation `H_x G = H_{x'} G` for `G = (x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} h(η)`, where `H` is
the Calogero Hamiltonian of two particles, `H = e₀∂₀² + e₁∂₁² - (c₀₁ + c₁₀)(x₀ - x₁)⁻²`. The numbers `1 + λ₀` and
`1 + λ₁` have to be invertible.

* `isPairSolution_linear`: the function `h = 1 + fη` is a solution if `e₀λ₀ = e₁λ₁ = μ`, `c₀₁ + c₁₀ = 2(e₀ + e₁)` and
  `fμ = e₀ + e₁`.
* `isPairSolution_series`: for equal particles, `e₀ = e₁ = e`, `λ₀ = λ₁ = λ` and `c₀₁ + c₁₀ = 2eβ(β-1)`, the series
  `h = ∑ₘ hₘ ηᵐ` with `h₀ = 1` and `(m+1)(m-λ) hₘ₊₁ = (m+β)(m+1-β) hₘ` is a solution. This is the hypergeometric
  function `₂F₁(β, 1-β; -λ; η)`.

The coefficients in the expansion in `x'₀ - x₀` and `x'₁ - x₁` are given for every series `h` (`crossFamily`):

* `crossFamily_succ`: both differences are expanded, in closed form.
* `crossFamily_column`: the expansion in `x'₁ - x₁` alone. Every coefficient is a rational function of the three points
  `x₀, x'₀, x₁`.

*Proof.* With `x = x₀ - x₁`, `tᵢ = (x'ᵢ - xᵢ)/x` and `W = (1 + t₀ - t₁)⁻¹` one has `η = t₀t₁W`, and the potential at
the points `x'` is `(W/x)²`. For the term `ηᵐ` and equal particles the two sides of the equation differ by a multiple
of `(1 - W²)((m(m+1) - β(β-1)) ηᵐ + m(1+λ-m) ηᵐ⁻¹)`, and the recursion says that the terms cancel in pairs
(`residual_truncSeries`). 

*Sources.* For equal particles the equation with the two Hamiltonians, and the hypergeometric differential equation that
follows from it, are in D. Gaiotto and K. Zeng, arXiv:2603.08783v2, (3.29)–(3.31). The functions of both theorems occur
in the four-point functions (3.6), (3.8) and (3.10) of K. Papadodimas and S. Raju, arXiv:1108.3077v1.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Calogero

open FormalCalculus
open MvPowerSeries

variable {R : Type*} [CommRing R]

/-! ### Functions of two pairs of points -/

section Functions

variable [Algebra ℚ R]

/-- The function `1/(x₀ - x₁)`. -/
local notation "v" => ConfigRing.invDiff0 (𝕜 := R) (0 : Fin 2) 1

/-- The coefficients of `κ(u₀/x, u₁/x)`, `x = x₀ - x₁`, `uᵢ = x'ᵢ - xᵢ`, for a power series `κ` in two variables. -/
def twoPairFamily (κ : MvPowerSeries (Fin 2) R) (s : Fin 2 → ℕ) : ConfigRing 2 R :=
  coeff (Finsupp.equivFunOnFinite.symm s) κ • v ^ (s 0 + s 1)

omit [Algebra ℚ R] in
/-- The powers of `1/x` have the derivatives `∂₀ x⁻ᵐ = -m x⁻ᵐ⁻¹` and `∂₁ x⁻ᵐ = m x⁻ᵐ⁻¹`. -/
theorem pderiv_invDiff_pow (m : ℕ) : ConfigRing.pderiv 0 (v ^ m) = -(m : R) • v ^ (m + 1) ∧
    ConfigRing.pderiv 1 (v ^ m) = (m : R) • v ^ (m + 1) := by
  have h := iterMulti_invDiff_pow (R := R) (Fin.zero_ne_one : (0 : Fin 2) ≠ 1) m
  constructor
  · simpa [Algebra.smul_def, CommDerivFamily.configRing, Nat.ascFactorial_succ] using h 1 0
  · simpa [Algebra.smul_def, CommDerivFamily.configRing, Nat.ascFactorial_succ] using h 0 1

/-- The homomorphism `κ(u₀, u₁) ↦ κ(u₀/x, u₁/x)`. -/
def scaleHom : MvPowerSeries (Fin 2) R →+* MvPowerSeries (Fin 2) (ConfigRing 2 R) :=
  (rescale fun _ => v).comp (MvPowerSeries.map (algebraMap R (ConfigRing 2 R)))

omit [Algebra ℚ R] in
/-- The coefficients of `κ(u₀/x, u₁/x)`. -/
theorem coeff_scaleHom (κ : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    coeff d (scaleHom κ) = twoPairFamily κ d := by
  rw [scaleHom, RingHom.comp_apply, coeff_rescale, coeff_map, twoPairFamily,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Fin.prod_univ_two, ← pow_add, Algebra.smul_def, mul_comm,
    show Finsupp.equivFunOnFinite.symm (d : Fin 2 → ℕ) = d from Finsupp.equivFunOnFinite.symm_apply_apply d]

/-- The Taylor expansion of `1/(x₀ - x₁)`: `1/(x + u₀ - u₁) = x⁻¹ (1 + (u₀ - u₁)/x)⁻¹`. -/
theorem taylor_invDiff : taylor (CommDerivFamily.configRing 2 R) v = C v * scaleHom (invShift R) := by
  have hx : (ConfigRing.z (𝕜 := R) (0 : Fin 2) - ConfigRing.z 1) * v = 1 := by
    rw [ConfigRing.z_sub_z_mul_invDiff0, ite_eq_right (by decide)]
  have h1 : taylor (CommDerivFamily.configRing 2 R) (ConfigRing.z 0 - ConfigRing.z 1) *
      taylor (CommDerivFamily.configRing 2 R) v = 1 := by rw [← taylor_mul, hx, taylor_one]
  rw [map_sub, taylor_z, taylor_z] at h1
  have h2 := congrArg scaleHom (mul_invShift (R := R))
  have hX : ∀ i : Fin 2, scaleHom (X i : MvPowerSeries (Fin 2) R) = C v * X i := fun i => by
    classical
    refine MvPowerSeries.ext fun d => ?_
    rw [scaleHom, RingHom.comp_apply, coeff_rescale, map_X, coeff_C_mul, coeff_X]
    split_ifs with hd
    · rw [hd, Finsupp.prod_single_index (h := fun _ m => v ^ m) (pow_zero _), pow_one]
    · rw [mul_zero, mul_zero]
  rw [map_mul, map_sub, map_add, map_one, hX, hX] at h2
  have h3 : C (ConfigRing.z (𝕜 := R) (0 : Fin 2) - ConfigRing.z 1) * C v =
    (1 : MvPowerSeries (Fin 2) (ConfigRing 2 R)) := by
    rw [← map_mul, hx, map_one]
  rw [map_sub] at h3
  linear_combination (C v * scaleHom (invShift R)) * h1 - taylor (CommDerivFamily.configRing 2 R) v * h2 -
    (taylor (CommDerivFamily.configRing 2 R) v * scaleHom (invShift R)) * h3

/-- **The Calogero equation for a function of the cross ratio.** Let `1 + λ₀` and `1 + λ₁` be invertible, and let `κ` be
a power series in two variables without terms `u₀ᵖ` and `u₁ᵖ`, `p > 0`. The function
`(x'₀-x₀)^{-1-λ₀} (x'₁-x₁)^{-1-λ₁} κ(u₀/x, u₁/x)`, with `x = x₀ - x₁` and `uᵢ = x'ᵢ - xᵢ`, solves the equation
`H_x G = H_{x'} G` if the coefficients of `κ` satisfy the equations below. -/
theorem isPairSolution_twoPairFamily {e lam : Fin 2 → R} {c : Fin 2 → Fin 2 → R} (hl : ∀ i, IsUnit (1 + lam i))
    {κ : MvPowerSeries (Fin 2) R} (h0 : ∀ d : Fin 2 →₀ ℕ, d 0 = 0 ∨ d 1 = 0 → d ≠ 0 → coeff d κ = 0)
    (h : ∀ d : Fin 2 →₀ ℕ, ((d 0 : R) + d 1 + 1) * ((e 0 + e 1) * (d 0 + d 1) * coeff d κ +
        2 * e 0 * (d 0 - lam 0) * coeff (d + Finsupp.single 0 1) κ -
          2 * e 1 * (d 1 - lam 1) * coeff (d + Finsupp.single 1 1) κ) +
      (c 0 1 + c 1 0) * coeff d ((invShift R ^ 2 - 1) * κ) = 0) : IsPairSolution e c lam (twoPairFamily κ) := by
  have hD : ∀ (i : Fin 2) (a : R) (f : ConfigRing 2 R), ConfigRing.pderiv i (a • f) = a • ConfigRing.pderiv i f :=
    fun i a f => map_smul _ _ _
  have hpot : potential c = (c 0 1 + c 1 0) • v ^ 2 := by
    rw [potential, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ConfigRing.invDiff0_self,
      ConfigRing.invDiff0_self, ConfigRing.invDiff0_swap 0 1, neg_sq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_zero, zero_add, add_zero, add_smul]
  rw [isPairSolution_iff hl]
  refine ⟨fun s => ?_, fun s i hs => ?_⟩
  · obtain ⟨d, rfl⟩ : ∃ d : Fin 2 →₀ ℕ, s = d := ⟨Finsupp.equivFunOnFinite.symm s, rfl⟩
    have hF : ∀ (κ : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ), twoPairFamily κ d = coeff d κ • v ^ (d 0 + d 1) :=
        fun κ d => by
      rw [twoPairFamily, show Finsupp.equivFunOnFinite.symm (d : Fin 2 → ℕ) = d from
        Finsupp.equivFunOnFinite.symm_apply_apply d]
    -- the potential
    have h1 : ∑ r ∈ (multiIdxLeCoord d).erase 0, (∏ i, invFact R (r i)) •
        ((CommDerivFamily.configRing 2 R).iterMulti r (potential c) * twoPairFamily κ (d - r)) =
          ((c 0 1 + c 1 0) * coeff d ((invShift R ^ 2 - 1) * κ)) • v ^ (d 0 + d 1 + 2) := by
      have h2 : ∑ r ∈ multiIdxLeCoord d, (∏ i, invFact R (r i)) •
          ((CommDerivFamily.configRing 2 R).iterMulti r (potential c) * twoPairFamily κ (d - r)) =
            coeff d (taylor (CommDerivFamily.configRing 2 R) (potential c) * scaleHom κ) := by
        rw [coeff_taylor_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [coeff_scaleHom]
        rfl
      have h3 : taylor (CommDerivFamily.configRing 2 R) (potential c) * scaleHom κ =
          (c 0 1 + c 1 0) • (C (v ^ 2) * scaleHom (invShift R ^ 2 * κ)) := by
        rw [hpot, map_smul, pow_two, taylor_mul, taylor_invDiff, smul_mul_assoc, map_mul, map_mul, map_pow]
        congr 1
        ring
      have h4 : (0 : Fin 2 → ℕ) ∈ multiIdxLeCoord d := mem_multiIdxLeCoord.mpr fun i => Nat.zero_le _
      have h5 := Finset.add_sum_erase _ (fun r => (∏ i, invFact R (r i)) •
        ((CommDerivFamily.configRing 2 R).iterMulti r (potential c) * twoPairFamily κ (d - r))) h4
      have hs : ∀ (r : R) (f : MvPowerSeries (Fin 2) (ConfigRing 2 R)), coeff d (r • f) = r • coeff d f :=
        fun _ _ => rfl
      rw [h2, h3, hs, coeff_C_mul, coeff_scaleHom, CommDerivFamily.iterMulti_zero,
        show (d : Fin 2 → ℕ) - 0 = d from rfl,
        show ∏ i : Fin 2, invFact R ((0 : Fin 2 → ℕ) i) = 1 from Finset.prod_eq_one fun i _ => by simp [invFact],
        one_smul, hF, hF] at h5
      rw [eq_sub_of_add_eq' h5, hpot, sub_mul, one_mul, map_sub]
      simp only [Algebra.smul_def, map_mul, map_sub, map_add]
      ring
    have h6 : ∀ i : Fin 2, ⇑d + Pi.single i 1 = ⇑(d + Finsupp.single i 1 : Fin 2 →₀ ℕ) := fun i => by
      rw [Finsupp.coe_add, Finsupp.single_eq_pi_single]
    rw [h1, Fin.sum_univ_two, h6, h6, hF, hF, hF]
    simp only [hD, (pderiv_invDiff_pow _).1, (pderiv_invDiff_pow _).2]
    have a00 : (d + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 = d 0 + 1 := by simp
    have a01 : (d + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 = d 1 := by simp
    have a10 : (d + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = d 0 := by simp
    have a11 : (d + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = d 1 + 1 := by simp
    rw [a00, a01, a10, a11, show d 0 + 1 + d 1 + 1 = d 0 + d 1 + 2 by ring,
      show d 0 + (d 1 + 1) + 1 = d 0 + d 1 + 2 by ring,
      show d 0 + d 1 + 1 + 1 = d 0 + d 1 + 2 by ring]
    refine Eq.trans ?_ ((congrArg (· • v ^ (d 0 + d 1 + 2)) (h d)).trans (zero_smul _ _))
    push_cast
    module
  · obtain ⟨d, rfl⟩ : ∃ d : Fin 2 →₀ ℕ, s = d := ⟨Finsupp.equivFunOnFinite.symm s, rfl⟩
    rw [twoPairFamily, show Finsupp.equivFunOnFinite.symm (d : Fin 2 → ℕ) = d from
      Finsupp.equivFunOnFinite.symm_apply_apply d]
    by_cases hd : d = 0
    · subst hd
      rw [hD, show ((0 : Fin 2 →₀ ℕ) 0 + (0 : Fin 2 →₀ ℕ) 1) = 0 from rfl, pow_zero, AlgDeriv.map_one, smul_zero,
        smul_zero]
    · rw [h0 d (by fin_cases i <;> simp_all) hd, zero_smul, map_zero, smul_zero]

omit [Algebra ℚ R] in
/-- The equations of `isPairSolution_twoPairFamily` for a power series `κ = 1 + u₀u₁F`, as one equation between power
series. -/
theorem residual_eq (e lam : Fin 2 → R) (c : R) {κ F : MvPowerSeries (Fin 2) R} (hκ : κ = 1 + X 0 * X 1 * F)
    {Φ : MvPowerSeries (Fin 2) R} (hΦ : Φ = C (e 0 + e 1) * euler R κ +
      C (2 * e 0) * (pderiv 0 κ - C (1 + lam 0) * (X 1 * F)) - C (2 * e 1) * (pderiv 1 κ - C (1 + lam 1) * (X 0 * F)))
    (d : Fin 2 →₀ ℕ) :
    ((d 0 : R) + d 1 + 1) * ((e 0 + e 1) * (d 0 + d 1) * coeff d κ +
        2 * e 0 * (d 0 - lam 0) * coeff (d + Finsupp.single 0 1) κ -
          2 * e 1 * (d 1 - lam 1) * coeff (d + Finsupp.single 1 1) κ) + c * coeff d ((invShift R ^ 2 - 1) * κ) =
      coeff d (euler R Φ + Φ + C c * ((invShift R ^ 2 - 1) * κ)) := by
  classical
  have h0 : coeff (d + Finsupp.single 0 1) κ = coeff d (X 1 * F) := by
    rw [hκ, map_add, coeff_one, ite_eq_right (fun h => by simpa using congrArg (· 0) h), zero_add, mul_assoc, X_def 0,
      add_comm d, coeff_add_monomial_mul, one_mul]
  have h1 : coeff (d + Finsupp.single 1 1) κ = coeff d (X 0 * F) := by
    rw [hκ, map_add, coeff_one, ite_eq_right (fun h => by simpa using congrArg (· 1) h), zero_add,
      show X 0 * X 1 * F = X 1 * (X 0 * F) by ring, X_def 1, add_comm d, coeff_add_monomial_mul, one_mul]
  have h2 : ∀ i : Fin 2, coeff d (pderiv i κ) = coeff (d + Finsupp.single i 1) κ * (d i + 1) :=
    fun i => coeff_pderiv _ _
  have h3 : coeff d Φ = (e 0 + e 1) * ((d 0 + d 1) * coeff d κ) +
      2 * e 0 * (coeff d (X 1 * F) * (d 0 + 1) - (1 + lam 0) * coeff d (X 1 * F)) -
        2 * e 1 * (coeff d (X 0 * F) * (d 1 + 1) - (1 + lam 1) * coeff d (X 0 * F)) := by
    rw [hΦ, map_sub, map_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_euler, map_sub, map_sub, coeff_C_mul,
      coeff_C_mul, h2, h2, h0, h1]
  rw [map_add, map_add, coeff_C_mul, coeff_euler, h3, h0, h1]
  ring

/-- **Two pairs of different kinds.** Let `e₀λ₀ = e₁λ₁ = μ`, let `c₀₁ + c₁₀ = 2(e₀ + e₁)` and `fμ = e₀ + e₁`, and let
`1 + λ₀` and `1 + λ₁` be invertible. Then `1 + fη` solves the equation, where `η` is the cross ratio. -/
theorem isPairSolution_linear {e lam : Fin 2 → R} {c : Fin 2 → Fin 2 → R} (hl : ∀ i, IsUnit (1 + lam i)) {f μ : R}
    (h0 : e 0 * lam 0 = μ) (h1 : e 1 * lam 1 = μ) (hc : c 0 1 + c 1 0 = 2 * (e 0 + e 1)) (hf : f * μ = e 0 + e 1) :
    IsPairSolution e c lam (twoPairFamily (1 + C f * crossRatio R)) := by
  classical
  have hκ : (1 + C f * crossRatio R : MvPowerSeries (Fin 2) R) = 1 + X 0 * X 1 * (C f * invShift R) := by
    rw [crossRatio]; ring
  refine isPairSolution_twoPairFamily hl (fun d hd hd0 => ?_) fun d => ?_
  · rw [hκ, map_add, coeff_one, ite_eq_right hd0, zero_add, coeff_X_mul_X_mul _ hd]
  · have H0 : (C (e 0) * C (lam 0) : MvPowerSeries (Fin 2) R) = C μ := by rw [← map_mul, h0]
    have H1 : (C (e 1) * C (lam 1) : MvPowerSeries (Fin 2) R) = C μ := by rw [← map_mul, h1]
    have Hf : (C f * C μ : MvPowerSeries (Fin 2) R) = C (e 0) + C (e 1) := by rw [← map_mul, hf, map_add]
    have hd : ∀ i : Fin 2, pderiv i (1 + C f * crossRatio R) = C f * pderiv i (crossRatio R) := fun i => by
      rw [map_add, pderiv_one, zero_add, ← smul_eq_C_mul, ← smul_eq_C_mul, Derivation.map_smul]
    have hE : euler R (1 + C f * crossRatio R) = C f * (crossRatio R * (1 + invShift R)) := by
      rw [map_add, Derivation.map_one_eq_zero, zero_add, euler_C_mul, euler_crossRatio]
    have hΦ : C (e 0 + e 1) * ((1 - invShift R) * (C f * crossRatio R + 2)) =
        C (e 0 + e 1) * euler R (1 + C f * crossRatio R) +
          C (2 * e 0) * (pderiv 0 (1 + C f * crossRatio R) - C (1 + lam 0) * (X 1 * (C f * invShift R))) -
            C (2 * e 1) * (pderiv 1 (1 + C f * crossRatio R) - C (1 + lam 1) * (X 0 * (C f * invShift R))) := by
      rw [hE, hd, hd, pderiv_crossRatio.1, pderiv_crossRatio.2]
      simp only [map_add, map_mul, map_one, map_ofNat]
      linear_combination (2 * C f * invShift R * X 1) * H0 - (2 * C f * invShift R * X 0) * H1 -
        (2 * invShift R * (X 0 - X 1)) * Hf - 2 * (C (e 0) + C (e 1)) * sub_mul_invShift (R := R)
    have h2 : euler R (C f * crossRatio R + 2) = C f * (crossRatio R * (1 + invShift R)) := by
      rw [map_add, show euler R (2 : MvPowerSeries (Fin 2) R) = 0 from Derivation.map_algebraMap (euler R) (2 : R),
        add_zero, euler_C_mul, euler_crossRatio]
    rw [residual_eq e lam (c 0 1 + c 1 0) hκ hΦ d, euler_C_mul, Derivation.leibniz, euler_one_sub, h2, hc, map_mul C 2,
      map_ofNat, smul_eq_mul, smul_eq_mul]
    refine Eq.trans (congrArg _ ?_) (map_zero (coeff d))
    ring

omit [Algebra ℚ R] in
/-- **The equation for a truncated series.** Let `hₘ₊₁ (m + 1)(m - λ) = hₘ (m + β)(m + 1 - β)` and `h₀ = 1`. The left
side of the equation of two pairs of the same kind for `κ = ∑_{m ≤ M} hₘ ηᵐ` is a multiple of `η^M`. -/
theorem residual_truncSeries {e lam β : R} {h : ℕ → R} (h0 : h 0 = 1)
    (hrec : ∀ m : ℕ, h (m + 1) * ((m + 1) * (m - lam)) = h m * ((m + β) * (m + 1 - β))) (M : ℕ) :
    ∃ G : MvPowerSeries (Fin 2) R, ∀ d : Fin 2 →₀ ℕ,
      ((d 0 : R) + d 1 + 1) * ((e + e) * (d 0 + d 1) * coeff d (truncSeries h M) +
        2 * e * (d 0 - lam) * coeff (d + Finsupp.single 0 1) (truncSeries h M) -
          2 * e * (d 1 - lam) * coeff (d + Finsupp.single 1 1) (truncSeries h M)) +
      2 * (e * (β * (β - 1))) * coeff d ((invShift R ^ 2 - 1) * truncSeries h M) = coeff d (G * crossRatio R ^ M) := by
  let W := invShift R
  let η := crossRatio R
  let F : ℕ → MvPowerSeries (Fin 2) R := fun M => ∑ m ∈ Finset.range M, C (h (m + 1)) * (W * η ^ m)
  let T : ℕ → MvPowerSeries (Fin 2) R := fun M =>
    ∑ m ∈ Finset.range M, C (h (m + 1)) * (C ((m : R) + 1) * η ^ (m + 1) + C (lam - m) * η ^ m)
  have hκ : truncSeries h M = 1 + X 0 * X 1 * F M := truncSeries_eq h0 M
  have hκs : ∀ M, truncSeries h (M + 1) = truncSeries h M + C (h (M + 1)) * η ^ (M + 1) := fun M => by
    rw [truncSeries, Finset.sum_range_succ]; rfl
  have hκ0 : truncSeries h 0 = 1 := by rw [truncSeries, Finset.sum_range_one, h0, map_one, pow_zero, one_mul]
  have hD : ∀ (D : Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R)) (M : ℕ),
      D (truncSeries h (M + 1)) = D (truncSeries h M) + C (h (M + 1)) * (C ((M : R) + 1) * (η ^ M * D η)) := by
    intro D M
    rw [hκs, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, Derivation.map_smul, derivation_crossRatio_pow]
  have hW : (X 0 - X 1) * W = 1 - W := sub_mul_invShift
  have e0 : euler R η = η * (1 + W) := euler_crossRatio
  have e1 : pderiv 0 η = X 1 * W - η * W := pderiv_crossRatio.1
  have e2 : pderiv 1 η = X 0 * W + η * W := pderiv_crossRatio.2
  -- the first operator
  have hΦ : ∀ M, C (2 * e) * ((1 - W) * T M) = C (e + e) * euler R (truncSeries h M) +
      C (2 * e) * (pderiv 0 (truncSeries h M) - C (1 + lam) * (X 1 * F M)) -
        C (2 * e) * (pderiv 1 (truncSeries h M) - C (1 + lam) * (X 0 * F M)) := fun M => by
    induction M with
    | zero =>
      simp only [T, F, Finset.range_zero, Finset.sum_empty, hκ0, Derivation.map_one_eq_zero, mul_zero, sub_zero,
        add_zero]
    | succ M ih =>
      have hT : T (M + 1) = T M + C (h (M + 1)) * (C ((M : R) + 1) * η ^ (M + 1) + C (lam - M) * η ^ M) :=
        Finset.sum_range_succ _ _
      have hF : F (M + 1) = F M + C (h (M + 1)) * (W * η ^ M) := Finset.sum_range_succ _ _
      rw [hT, hF, hD, hD, hD, e0, e1, e2, mul_add, mul_add, ih]
      simp only [map_add, map_sub, map_mul, map_one, map_natCast, map_ofNat]
      linear_combination (-(2 * C e * C (h (M + 1)) * η ^ M * (C lam - M))) * hW
  -- the second operator
  have hE : ∀ M, euler R (C (2 * e) * ((1 - W) * T M)) + C (2 * e) * ((1 - W) * T M) +
      C (2 * (e * (β * (β - 1)))) * ((W ^ 2 - 1) * truncSeries h M) =
        C (2 * e * (M * (M + 1) - β * (β - 1)) * h M) * (1 - W ^ 2) * η ^ M := fun M => by
    have hEt : ∀ m : ℕ, euler R ((1 - W) * η ^ m) + (1 - W) * η ^ m =
        ((m : MvPowerSeries (Fin 2) R) + 1) * (1 - W ^ 2) * η ^ m := by
      intro m
      have hs : euler R (1 - W) = W * (1 - W) := euler_one_sub
      rw [Derivation.leibniz, hs, smul_eq_mul, smul_eq_mul]
      rcases m with _ | m
      · rw [pow_zero, Derivation.map_one_eq_zero, Nat.cast_zero]
        ring
      · have hm : euler R (η ^ (m + 1)) = C ((m : R) + 1) * (η ^ m * euler R η) := derivation_crossRatio_pow _ m
        rw [hm, e0, map_add, map_one, map_natCast, Nat.cast_succ]
        ring
    induction M with
    | zero =>
      simp only [T, Finset.range_zero, Finset.sum_empty, hκ0, h0, mul_zero, map_zero, zero_add, Nat.cast_zero,
        zero_sub, mul_one,
        mul_neg, map_neg, map_mul, pow_zero, map_ofNat]
      ring
    | succ M ih =>
      have hT : C (2 * e) * ((1 - W) * T (M + 1)) = C (2 * e) * ((1 - W) * T M) +
          C (2 * e * h (M + 1) * (M + 1)) * ((1 - W) * η ^ (M + 1)) +
            C (2 * e * h (M + 1) * (lam - M)) * ((1 - W) * η ^ M) := by
        simp only [T]
        rw [Finset.sum_range_succ]
        simp only [map_mul]
        ring
      have hr := congrArg (C : R →+* MvPowerSeries (Fin 2) R) (hrec M)
      have h1 := hEt (M + 1)
      rw [hT, hκs, map_add, map_add, euler_C_mul (2 * e * h (M + 1) * (M + 1)),
        euler_C_mul (2 * e * h (M + 1) * (lam - M))]
      simp only [map_add, map_sub, map_mul, map_one, map_natCast, map_ofNat, Nat.cast_succ] at h1 hr ih ⊢
      linear_combination ih + 2 * C e * C (h (M + 1)) * (M + 1) * h1 + 2 * C e * C (h (M + 1)) * (C lam - M) * hEt M -
        2 * C e * (1 - W ^ 2) * η ^ M * hr
  refine ⟨C (2 * e * (M * (M + 1) - β * (β - 1)) * h M) * (1 - W ^ 2), fun d => ?_⟩
  rw [← hE M]
  exact residual_eq (fun _ => e) (fun _ => lam) (2 * (e * (β * (β - 1)))) hκ (hΦ M) d

/-- **Two pairs of the same kind.** Let `h = ∑ₘ hₘ Xᵐ` with `h₀ = 1` and
`hₘ₊₁ (m + 1)(m - λ) = hₘ (m + β)(m + 1 - β)`, let `c₀₁ + c₁₀ = 2eβ(β - 1)`, and let `1 + λ` be invertible. Then `h(η)`
solves the equation, where `η` is the cross ratio. -/
theorem isPairSolution_series {e lam β : R} {c : Fin 2 → Fin 2 → R} (hl : IsUnit (1 + lam))
    (hc : c 0 1 + c 1 0 = 2 * (e * (β * (β - 1)))) {h : PowerSeries R} (h0 : h.coeff 0 = 1)
    (hrec : ∀ m : ℕ, h.coeff (m + 1) * ((m + 1) * (m - lam)) = h.coeff m * ((m + β) * (m + 1 - β))) :
    IsPairSolution (fun _ => e) c (fun _ => lam) (twoPairFamily (h.subst (crossRatio R))) := by
  classical
  refine isPairSolution_twoPairFamily (fun _ => hl) (fun d hd hd0 => ?_) fun d => ?_
  · rw [coeff_subst_crossRatio h (.inl le_rfl), truncSeries_eq h0, map_add, coeff_one, ite_eq_right hd0, zero_add,
      coeff_X_mul_X_mul _ hd]
  · obtain ⟨G, hG⟩ := residual_truncSeries (e := e) (h := fun m => h.coeff m) h0 hrec (d 0 + 1)
    have h1 : (d + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 = d 0 + 1 := by simp
    have h2 : (d + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = d 0 := by simp
    rw [coeff_subst_crossRatio h (.inl (Nat.le_succ (d 0))), coeff_subst_crossRatio h (.inl h1.le),
      coeff_subst_crossRatio h (.inl (h2.le.trans (Nat.le_succ _))), hc,
      coeff_mul_congr _ fun d' hd' => coeff_subst_crossRatio h (.inl ((hd' 0).trans (Nat.le_succ _))), hG d,
      coeff_mul_crossRatio_pow _ (.inl (Nat.lt_succ_self _))]

omit [Algebra ℚ R] in
/-- The function of a series `κ = 1 + ⋯` is normalized. -/
theorem isNormalizedPair_twoPairFamily {κ : MvPowerSeries (Fin 2) R} (h : constantCoeff κ = 1) :
    IsNormalizedPair (twoPairFamily κ) where
  leading := by
    rw [twoPairFamily, show Finsupp.equivFunOnFinite.symm (0 : Fin 2 → ℕ) = 0 from
      Finsupp.equivFunOnFinite.symm_apply_apply 0, coeff_zero_eq_constantCoeff_apply, h, one_smul]
    exact pow_zero _
  mem s := by
    rw [natWeight, Fin.sum_univ_two]
    exact Submodule.smul_mem _ _ (Submodule.pow_mem_pow _ (invDiff_mem_invSpan 0 1) _)

/-! ### Functions of the cross ratio -/

/-- **Functions of the cross ratio** `η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`. The coefficients of `h(η)` in
the expansion in `x'₀ - x₀` and `x'₁ - x₁`, for a power series `h`. -/
def crossFamily (h : PowerSeries R) : (Fin 2 → ℕ) → ConfigRing 2 R := twoPairFamily (h.subst (crossRatio R))

omit [Algebra ℚ R] in
/-- The function `h(η)` is normalized if `h` begins with one. -/
theorem isNormalizedPair_crossFamily {h : PowerSeries R} (h0 : h.coeff 0 = 1) : IsNormalizedPair (crossFamily h) := by
  refine isNormalizedPair_twoPairFamily ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_crossRatio _ (M := 0) (.inl le_rfl), truncSeries,
    Finset.sum_range_one, h0, map_one, pow_zero, one_mul, coeff_zero_one]

omit [Algebra ℚ R] in
/-- **The coefficients of a function of the cross ratio** in closed form. -/
theorem crossFamily_succ (h : PowerSeries R) (p q : ℕ) : crossFamily h ![p + 1, q + 1] =
    (∑ m ∈ Finset.range (p + 1), (-1) ^ (p - m) * (q.choose m * (p - m + q).choose q) * h.coeff (m + 1)) •
      v ^ (p + q + 2) := by
  have h1 : Finsupp.equivFunOnFinite.symm ![p + 1, q + 1] = Finsupp.single 0 (p + 1) + Finsupp.single 1 (q + 1) := by
    refine Finsupp.ext fun i => ?_
    fin_cases i <;> simp
  rw [crossFamily, twoPairFamily, h1, coeff_subst_crossRatio_succ]
  congr 2
  change p + 1 + (q + 1) = _
  ring

omit [Algebra ℚ R] in
/-- **One pair and one field.** The coefficient of `(x'₁ - x₁)^{q+1}` in `h(η)` is the function `(x'₀ - x₁)^{-q-1}
∑_{m ≤ q} C(q, m) hₘ₊₁ ((x'₀ - x₀)/(x₀ - x₁))^{m+1}` of the three points `x₀, x'₀, x₁`. Here it is a power series in
the variable `x'₀ - x₀`. -/
theorem crossFamily_column (h : PowerSeries R) (q : ℕ) :
    (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X) ^ (q + 1) *
        PowerSeries.mk (fun p => crossFamily h ![p, q + 1]) =
      ∑ m ∈ Finset.range (q + 1),
        PowerSeries.C ((q.choose m * h.coeff (m + 1)) • v ^ (m + 1)) * PowerSeries.X ^ (m + 1) := by
  let σ : PowerSeries R →+* PowerSeries (ConfigRing 2 R) :=
    (PowerSeries.rescale v).comp (PowerSeries.map (algebraMap R (ConfigRing 2 R)))
  have hx : (ConfigRing.z (𝕜 := R) (0 : Fin 2) - ConfigRing.z 1) * v = 1 := by
    rw [ConfigRing.z_sub_z_mul_invDiff0, ite_eq_right (by decide)]
  have hX : σ PowerSeries.X = PowerSeries.C v * PowerSeries.X := by
    change PowerSeries.rescale v (PowerSeries.map (algebraMap R (ConfigRing 2 R)) PowerSeries.X) = _
    rw [PowerSeries.map_X, PowerSeries.rescale_X]
  have hC : ∀ a : R, σ (PowerSeries.C a) = PowerSeries.C (algebraMap R (ConfigRing 2 R) a) := fun a => by
    refine PowerSeries.ext fun p => ?_
    change PowerSeries.coeff p
      (PowerSeries.rescale v (PowerSeries.map (algebraMap R (ConfigRing 2 R)) (PowerSeries.C a))) = _
    rw [PowerSeries.coeff_rescale, PowerSeries.map_C, PowerSeries.coeff_C]
    split_ifs with hp
    · rw [hp, pow_zero, one_mul]
    · rw [mul_zero]
  have h1 : PowerSeries.mk (fun p => crossFamily h ![p, q + 1]) =
      PowerSeries.C (v ^ (q + 1)) * σ (column (q + 1) (h.subst (crossRatio R))) := by
    refine PowerSeries.ext fun p => ?_
    have h2 : Finsupp.equivFunOnFinite.symm ![p, q + 1] = Finsupp.single 0 p + Finsupp.single 1 (q + 1) := by
      refine Finsupp.ext fun i => ?_
      fin_cases i <;> simp
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, crossFamily, twoPairFamily, h2]
    change _ = _ * PowerSeries.coeff p (PowerSeries.rescale v (PowerSeries.map (algebraMap R (ConfigRing 2 R)) _))
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, column, PowerSeries.coeff_mk, Algebra.smul_def]
    change _ * v ^ (p + (q + 1)) = _
    ring
  have h3 : (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X : PowerSeries (ConfigRing 2 R)) =
      PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) * σ (1 + PowerSeries.X) := by
    rw [map_add, map_one, hX, mul_add, mul_one, ← mul_assoc, ← map_mul, hx, map_one, one_mul]
  have h4 := congrArg σ (column_subst_crossRatio h q)
  rw [map_mul, map_pow, map_sum] at h4
  rw [h1, h3, mul_pow, mul_mul_mul_comm, h4, ← map_pow, ← map_mul, ← mul_pow, hx, one_pow, map_one, one_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_pow, hX, hC, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, Algebra.smul_def]

end Functions

end VertexAlgebraTools.Calogero
