module

public import W1Infinity.Uniqueness

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conformal classification of the commutant in OPE coordinates

We compare members of the family `WInf ε₁ ε₂ ψ` by isomorphisms preserving the conformal vector.
The commutant has central charge `centralCharge ε₁ ε₂ ψ - 1`. Its second coordinate `normalizedMu`
is `μ/ρ`, defined even at `μ = 0`. The two coordinates and the square class of the unit `ψ` classify
the family over a commutative ℚ-algebra.

Over an algebraically closed field of characteristic zero the square class disappears. Every pair of
coordinates occurs at any prescribed nonzero level. For the separate recognition theorem, starting
from a vertex algebra with primary and basis data, see `wInfty_uniqueness`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools

section Ring

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ε₁' ε₂' : R} {ψ ψ' : Rˣ}

/-- The ratio `μ/ρ` written using the inverse `2ψ` of `ρ`. No division by `μ` is needed. -/
def normalizedMu (ε₁ ε₂ : R) (ψ : Rˣ) : R := 2 * (ψ : R) * muOf ε₁ ε₂ ψ

/-- Recover the spin-three coefficient `μ` from the normalized coordinate and `ρ`. -/
theorem rhoOf_mul_normalizedMu (ε₁ ε₂ : R) (ψ : Rˣ) :
    rhoOf ψ * normalizedMu ε₁ ε₂ ψ = muOf ε₁ ε₂ ψ := by
  rw [normalizedMu, ← mul_assoc, mul_comm (rhoOf ψ), two_mul_rhoOf, one_mul]

/-- The normalized coordinate is affine linear in `σ₂ψ` and `σ₃²ψ³`. -/
theorem normalizedMu_eq (ε₁ ε₂ : R) (ψ : Rˣ) :
    normalizedMu ε₁ ε₂ ψ = -(8 + 4 * (sigma₂ ε₁ ε₂ * ψ) + sigma₃ ε₁ ε₂ ^ 2 * (ψ : R) ^ 3) := by
  rw [normalizedMu, muOf_eq_rhoOf, mul_neg, ← mul_assoc, two_mul_rhoOf, one_mul, mul_assoc 4]

/-- The central charge and `μ/ρ` determine the symmetric parameters and conversely.
The linear part of this change of coordinates has determinant `-3`, a unit over any ℚ-algebra. -/
theorem opeCoordinates_eq_iff :
    (centralCharge ε₁ ε₂ (ψ : R) - 1 = centralCharge ε₁' ε₂' (ψ' : R) - 1 ∧
      normalizedMu ε₁ ε₂ ψ = normalizedMu ε₁' ε₂' ψ') ↔
    (sigma₂ ε₁ ε₂ * ψ = sigma₂ ε₁' ε₂' * ψ' ∧
      sigma₃ ε₁ ε₂ ^ 2 * (ψ : R) ^ 3 = sigma₃ ε₁' ε₂' ^ 2 * (ψ' : R) ^ 3) := by
  rw [normalizedMu_eq, normalizedMu_eq]
  unfold centralCharge
  constructor
  · rintro ⟨hc, hr⟩
    have h3 : IsUnit (3 : R) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (3 : ℚ) ≠ 0)).map (algebraMap ℚ R)
    constructor
    · apply h3.mul_right_cancel
      linear_combination hc - hr
    · apply h3.mul_right_cancel
      linear_combination hr - 4 * hc
  · rintro ⟨hx, hy⟩
    rw [hx, hy]
    exact ⟨rfl, rfl⟩

/-- The conformal isomorphism criterion over a commutative ℚ-algebra. In addition to the two
OPE coordinates, the ratio of the levels must be a square in the group of units. -/
theorem wInfty_equiv_iff_ope :
    (∃ e : VertexAlgEquiv R (WInf ε₁ ε₂ ψ) (WInf ε₁' ε₂' ψ'), e (wT ε₁ ε₂ ψ) = wT ε₁' ε₂' ψ') ↔
    (∃ s : Rˣ, (ψ' : R) = (s : R) ^ 2 * ψ) ∧
      centralCharge ε₁ ε₂ (ψ : R) - 1 = centralCharge ε₁' ε₂' (ψ' : R) - 1 ∧
      normalizedMu ε₁ ε₂ ψ = normalizedMu ε₁' ε₂' ψ' := by
  rw [wInfty_equiv_iff, opeCoordinates_eq_iff]

/-- At `ε₁ = ε₂ = 0`, all unit levels give the same OPE coordinates, but the square class
still distinguishes their conformal isomorphism types. -/
theorem wInfty_zero_equiv_iff :
    (∃ e : VertexAlgEquiv R (WInf 0 0 ψ) (WInf 0 0 ψ'), e (wT 0 0 ψ) = wT 0 0 ψ') ↔
    ∃ s : Rˣ, (ψ' : R) = (s : R) ^ 2 * ψ := by
  simp [wInfty_equiv_iff, sigma₂, sigma₃, eps₃]

end Ring

/-- Over an ordered field the levels `ψ` and `-ψ` give a concrete obstruction to classification
by the two OPE coordinates alone. At zero deformation parameters the conformal algebras differ. -/
theorem wInfty_zero_not_equiv_neg {K : Type*} [Field K] [Algebra ℚ K] [LinearOrder K]
    [IsStrictOrderedRing K] (ψ : Kˣ) :
    ¬ ∃ e : VertexAlgEquiv K (WInf 0 0 ψ) (WInf 0 0 (-ψ)), e (wT 0 0 ψ) = wT 0 0 (-ψ) := by
  rw [wInfty_zero_equiv_iff]
  rintro ⟨s, hs⟩
  have he : (s : K) ^ 2 = -1 := by
    apply mul_right_cancel₀ ψ.ne_zero
    rw [← hs, neg_one_mul]
    rfl
  exact (not_lt_of_ge (sq_nonneg (s : K))) (he.symm ▸ neg_one_lt_zero)

section Field

variable {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K]

/-- Over an algebraically closed field of characteristic zero, conformal isomorphism in
the family is equivalent to equality of the commutant central charge and `μ/ρ`. -/
theorem wInfty_equiv_iff_of_isAlgClosed {ε₁ ε₂ ε₁' ε₂' : K} {ψ ψ' : Kˣ} :
    (∃ e : VertexAlgEquiv K (WInf ε₁ ε₂ ψ) (WInf ε₁' ε₂' ψ'), e (wT ε₁ ε₂ ψ) = wT ε₁' ε₂' ψ') ↔
    centralCharge ε₁ ε₂ (ψ : K) - 1 = centralCharge ε₁' ε₂' (ψ' : K) - 1 ∧
      normalizedMu ε₁ ε₂ ψ = normalizedMu ε₁' ε₂' ψ' := by
  rw [wInfty_equiv_iff_ope]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((ψ' : K) / ψ) (n := 2) (by norm_num)
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hs
    exact div_ne_zero ψ'.ne_zero ψ.ne_zero hs.symm
  exact and_iff_right ⟨Units.mk0 s hs0, ((eq_div_iff ψ.ne_zero).mp hs).symm⟩

/-- Over an algebraically closed field every pair of OPE coordinates occurs at any prescribed unit level,
including when the normalized coordinate is zero. -/
theorem exists_opeCoordinates (ψ : Kˣ) (c r : K) :
    ∃ ε₁ ε₂ : K, centralCharge ε₁ ε₂ (ψ : K) - 1 = c ∧ normalizedMu ε₁ ε₂ ψ = r := by
  have hρ : rhoOf ψ ≠ 0 := fun h => by
    have h1 := two_mul_rhoOf ψ
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  obtain ⟨a, b, t, hc, hm, ht⟩ := exists_parameters c (rhoOf ψ * r) (rhoOf ψ) hρ
  have he : t = ψ := by
    apply Units.ext
    have h1 := two_mul_rhoOf t
    rw [ht] at h1
    linear_combination (ψ : K) * h1 - (t : K) * two_mul_rhoOf ψ
  subst t
  refine ⟨a, b, hc, ?_⟩
  rw [normalizedMu, hm, ← mul_assoc, two_mul_rhoOf, one_mul]

end Field

/-!
### Comparison with Linshaw's parameters

In A. Linshaw, arXiv:1710.02275v5, (5.4) and (5.7), the spin-three field has `μ = 1` and `ρ = λ`.
Rescaling both coefficients by the same square gives `linshaw_rescale`. Conversely, `exists_linshaw_ope`
uses `exists_parameters` with `(μ, ρ) = (1, λ)` for any nonzero `λ` over an algebraically closed field.

Substituting `n = -ε₁ε₂ψ` into the formulas for the commutant charge and `normalizedMu` gives
`linshaw_principal_curve`. Multiplication by the inverse coordinate gives the polynomial in (7.7)
at integer rank (`linshaw_polynomial`).
-/

/-- For a fixed commutant, choose a scale `s` with `s²μ = 1`.
The rescaled spin-three field has normalized OPEs, and the resulting
Linshaw parameter is the inverse of the coordinate `r = μ/ρ`. -/
theorem linshaw_rescale {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b : R) (ψ : Rˣ) (s : R) (hs : s ^ 2 * muOf a b ψ = 1) :
    let lam := s ^ 2 * rhoOf ψ
    WInfinityOPE R (centralCharge a b (ψ : R) - 1) 1 lam (wT a b ψ) (s • wW a b ψ) ∧
      lam * normalizedMu a b ψ = 1 := by
  constructor
  · have hop := (wInftyOPE a b ψ).rescale s
    rwa [hs] at hop
  · rw [mul_assoc, rhoOf_mul_normalizedMu, hs]

/-- Every nonzero Linshaw parameter can be realized with the normalized
spin-three operator products over an algebraically closed field of
characteristic zero. This is an existence statement for individual parameters. -/
theorem exists_linshaw_ope {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (c lam : K) (h : lam ≠ 0) :
    ∃ (a b : K) (ψ : Kˣ), WInfinityOPE K c 1 lam (wT a b ψ) (wW a b ψ) := by
  obtain ⟨a, b, ψ, hc, hm, hr⟩ := exists_parameters c 1 lam h
  refine ⟨a, b, ψ, ?_⟩
  have hop := wInftyOPE a b ψ
  rwa [hc, hm, hr] at hop

/-- In the rank coordinate n = -a b ψ, the commutant charge c and
r = μ/ρ satisfy the denominator-free form of the principal truncation
curve. This identity remains valid at r = 0. -/
theorem linshaw_principal_curve {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b : R) (ψ : Rˣ) :
    let n := -a * b * (ψ : R)
    let c := centralCharge a b (ψ : R) - 1
    (n - 2) * (3 * n ^ 2 - n - 2 + c * (n + 2)) =
      (n - 1) * (n + 1) * normalizedMu a b ψ := by
  dsimp only
  rw [normalizedMu_eq]
  unfold centralCharge sigma₂ sigma₃ eps₃
  ring

/-- At integer rank N, the coordinate λ satisfying λr = 1 obeys a
polynomial identity. For N ≥ 3 this is exactly p_N = 0 in Linshaw, arXiv:1710.02275v5, Theorem 7.4.
The identity alone does not identify the ideal of the simple quotient. -/
theorem linshaw_polynomial {R : Type*} [CommRing R] [Algebra ℚ R]
    (a b : R) (ψ : Rˣ) (N : ℕ) (lam : R)
    (hN : -a * b * (ψ : R) = (N : R)) (hlam : lam * normalizedMu a b ψ = 1) :
    let n := (N : R)
    let c := centralCharge a b (ψ : R) - 1
    lam * (n - 2) * (3 * n ^ 2 - n - 2 + c * (n + 2)) - (n - 1) * (n + 1) = 0 := by
  have h := linshaw_principal_curve a b ψ
  dsimp only at h ⊢
  rw [hN] at h
  rw [mul_assoc, h, mul_left_comm lam, hlam, mul_one, sub_self]

end W1Infinity.W1Inf
