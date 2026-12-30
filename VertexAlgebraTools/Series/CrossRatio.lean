module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Power series in the cross ratio

This file contains the formal calculus for functions of the cross ratio of four points. In the variables `u₀, u₁` the
cross ratio is `η = u₀u₁/(1 + u₀ - u₁)`. For two pairs of points `(x₀, x'₀)`, `(x₁, x'₁)` and
`uᵢ = (x'ᵢ - xᵢ)/(x₀ - x₁)` this is `(x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`.

* `pderiv_crossRatio`, `euler_crossRatio`: the derivatives, and the Euler operator `u₀∂₀ + u₁∂₁`.
* `column_subst_crossRatio`: for a power series `h` the coefficient of `u₁^{q+1}` in `h(η)` is the rational function
  `∑_{m ≤ q} C(q, m) hₘ₊₁ u₀^{m+1}/(1 + u₀)^{q+1}`.
* `coeff_subst_crossRatio_succ`: the coefficients of `u₀^{p+1} u₁^{q+1}` in closed form.

*Proof.* The identity `(1 + u₀ - u₁) η^{m+1} = u₀u₁ηᵐ` gives a recursion for the coefficients of the powers of `η`,
which becomes Pascal's rule (`column_crossRatio_pow`). -/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.FormalCalculus

open MvPowerSeries

variable {R : Type*} [CommRing R]

/-! ### The cross ratio -/

/-- The power series `(1 + u₀ - u₁)⁻¹`. -/
def invShift (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R := invOfUnit (1 + X 0 - X 1) 1

/-- `(1 + u₀ - u₁) (1 + u₀ - u₁)⁻¹ = 1`. -/
theorem mul_invShift : (1 + X 0 - X 1) * invShift R = 1 := mul_invOfUnit _ _ (by simp)

/-- The cross ratio `η = u₀u₁/(1 + u₀ - u₁)`. -/
def crossRatio (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R := X 0 * X 1 * invShift R

/-- The derivatives of `(1 + u₀ - u₁)⁻¹`. -/
theorem pderiv_invShift : pderiv 0 (invShift R) = -invShift R ^ 2 ∧ pderiv 1 (invShift R) = invShift R ^ 2 := by
  have h (i : Fin 2) : pderiv i ((1 + X 0 - X 1) * invShift R) = 0 := by rw [mul_invShift, pderiv_one]
  have h0 := h 0
  have h1 := h 1
  have m := mul_invShift (R := R)
  rw [Derivation.leibniz, map_sub, map_add, pderiv_one, pderiv_X_self, pderiv_X_of_ne (by decide)] at h0
  rw [Derivation.leibniz, map_sub, map_add, pderiv_one, pderiv_X_self, pderiv_X_of_ne (by decide)] at h1
  simp only [smul_eq_mul] at h0 h1
  constructor
  · linear_combination invShift R * h0 - pderiv 0 (invShift R) * m
  · linear_combination invShift R * h1 - pderiv 1 (invShift R) * m

/-- The Euler operator `u₀∂₀ + u₁∂₁`. -/
def euler (R : Type*) [CommRing R] : Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R) :=
  (X 0 : MvPowerSeries (Fin 2) R) • pderiv 0 + (X 1 : MvPowerSeries (Fin 2) R) • pderiv 1

/-- The coefficients of `uᵢ∂ᵢf`. -/
theorem coeff_X_mul_pderiv {σ : Type*} (f : MvPowerSeries σ R) (i : σ) (d : σ →₀ ℕ) :
    coeff d (X i * pderiv i f) = d i * coeff d f := by
  classical
  rw [X_def, coeff_monomial_mul]
  split_ifs with h
  · have h1 : 1 ≤ d i := by simpa using h i
    rw [one_mul, coeff_pderiv, tsub_add_cancel_of_le h, Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub h1]
    ring
  · have h1 : d i = 0 := by
      by_contra hd
      exact h (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd))
    rw [h1, Nat.cast_zero, zero_mul]

/-- The Euler operator multiplies the coefficients by the degree. -/
theorem coeff_euler (f : MvPowerSeries (Fin 2) R) (d : Fin 2 →₀ ℕ) :
    coeff d (euler R f) = ((d 0 : R) + d 1) * coeff d f := by
  change coeff d (X 0 * pderiv 0 f + X 1 * pderiv 1 f) = _
  rw [map_add, coeff_X_mul_pderiv, coeff_X_mul_pderiv]
  ring

/-- `(u₀ - u₁) W = 1 - W` for `W = (1 + u₀ - u₁)⁻¹`. -/
theorem sub_mul_invShift : (X 0 - X 1) * invShift R = 1 - invShift R := by
  linear_combination mul_invShift (R := R)

/-- The Euler operator on `W = (1 + u₀ - u₁)⁻¹`. -/
theorem euler_invShift : euler R (invShift R) = invShift R ^ 2 - invShift R := by
  change X 0 * pderiv 0 (invShift R) + X 1 * pderiv 1 (invShift R) = _
  rw [pderiv_invShift.1, pderiv_invShift.2]
  linear_combination (-invShift R) * sub_mul_invShift (R := R)

/-- The derivatives of the cross ratio. -/
theorem pderiv_crossRatio : pderiv 0 (crossRatio R) = X 1 * invShift R - crossRatio R * invShift R ∧
    pderiv 1 (crossRatio R) = X 0 * invShift R + crossRatio R * invShift R := by
  have h0 : pderiv 0 (X 0 * X 1 : MvPowerSeries (Fin 2) R) = X 1 := by
    rw [Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide), smul_zero, zero_add, smul_eq_mul, mul_one]
  have h1 : pderiv 1 (X 0 * X 1 : MvPowerSeries (Fin 2) R) = X 0 := by
    rw [Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide), smul_zero, add_zero, smul_eq_mul, mul_one]
  constructor
  · rw [crossRatio, Derivation.leibniz (pderiv 0) (X 0 * X 1), h0, pderiv_invShift.1, smul_eq_mul, smul_eq_mul]
    ring
  · rw [crossRatio, Derivation.leibniz (pderiv 1) (X 0 * X 1), h1, pderiv_invShift.2, smul_eq_mul, smul_eq_mul]
    ring

/-- The Euler operator on the cross ratio. -/
theorem euler_crossRatio : euler R (crossRatio R) = crossRatio R * (1 + invShift R) := by
  change X 0 * pderiv 0 (crossRatio R) + X 1 * pderiv 1 (crossRatio R) = _
  rw [pderiv_crossRatio.1, pderiv_crossRatio.2]
  have h : X 0 * X 1 * invShift R = crossRatio R := rfl
  linear_combination 2 * h - crossRatio R * sub_mul_invShift (R := R)

/-- The Euler operator is linear. -/
theorem euler_C_mul (a : R) (f : MvPowerSeries (Fin 2) R) : euler R (C a * f) = C a * euler R f := by
  rw [← smul_eq_C_mul, ← smul_eq_C_mul, Derivation.map_smul]

/-- The Euler operator on `1 - W` for `W = (1 + u₀ - u₁)⁻¹`. -/
theorem euler_one_sub : euler R (1 - invShift R) = invShift R * (1 - invShift R) := by
  rw [map_sub, Derivation.map_one_eq_zero, euler_invShift]
  ring

/-- The coefficients of `u₀u₁f` at `u₀ᵖ` and `u₁ᵖ` vanish. -/
theorem coeff_X_mul_X_mul (f : MvPowerSeries (Fin 2) R) {d : Fin 2 →₀ ℕ} (hd : d 0 = 0 ∨ d 1 = 0) :
    coeff d (X 0 * X 1 * f) = 0 := by
  classical
  rcases hd with h | h
  · rw [mul_assoc, X_def 0, coeff_monomial_mul, ite_eq_right]
    exact fun hle => by simpa [h] using hle 0
  · rw [show X 0 * X 1 * f = X 1 * (X 0 * f) by ring, X_def 1, coeff_monomial_mul, ite_eq_right]
    exact fun hle => by simpa [h] using hle 1

/-! ### Functions of the cross ratio -/

/-- The coefficients of `G ηᵐ` with fewer than `m` powers of `u₀` or of `u₁` vanish. -/
theorem coeff_mul_crossRatio_pow (G : MvPowerSeries (Fin 2) R) {m : ℕ} {d : Fin 2 →₀ ℕ} (hd : d 0 < m ∨ d 1 < m) :
    coeff d (G * crossRatio R ^ m) = 0 := by
  classical
  rcases hd with hd | hd
  · rw [show G * crossRatio R ^ m = X 0 ^ m * (G * (X 1 * invShift R) ^ m) by rw [crossRatio]; ring, X_pow_eq,
      coeff_monomial_mul, ite_eq_right]
    exact fun hle => absurd (hle 0) (by simpa using hd)
  · rw [show G * crossRatio R ^ m = X 1 ^ m * (G * (X 0 * invShift R) ^ m) by rw [crossRatio]; ring, X_pow_eq,
      coeff_monomial_mul, ite_eq_right]
    exact fun hle => absurd (hle 1) (by simpa using hd)

/-- The part of `h(η)` of degree at most `M` in `η`. -/
def truncSeries (h : ℕ → R) (M : ℕ) : MvPowerSeries (Fin 2) R := ∑ m ∈ Finset.range (M + 1), C (h m) * crossRatio R ^ m

/-- The truncated series is one plus a multiple of `u₀u₁`. -/
theorem truncSeries_eq {h : ℕ → R} (h0 : h 0 = 1) (M : ℕ) : truncSeries h M =
    1 + X 0 * X 1 * ∑ m ∈ Finset.range M, C (h (m + 1)) * (invShift R * crossRatio R ^ m) := by
  rw [truncSeries, Finset.sum_range_succ', h0, map_one, pow_zero, one_mul, add_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  rw [pow_succ, show crossRatio R ^ m * crossRatio R = crossRatio R ^ m * (X 0 * X 1 * invShift R) from rfl]
  ring

/-- The derivatives of the powers of the cross ratio. -/
theorem derivation_crossRatio_pow (D : Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R)) (m : ℕ) :
    D (crossRatio R ^ (m + 1)) = C ((m : R) + 1) * (crossRatio R ^ m * D (crossRatio R)) := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_add, map_one, map_natCast,
    Nat.cast_succ]

/-- A power series without constant term can be substituted for the variable of a power series. -/
theorem hasSubst_crossRatio : PowerSeries.HasSubst (crossRatio R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by rw [crossRatio, map_mul, map_mul, constantCoeff_X, zero_mul, zero_mul])

/-- The coefficients of `h(η)` are those of the truncated series. -/
theorem coeff_subst_crossRatio (h : PowerSeries R) {M : ℕ} {d : Fin 2 →₀ ℕ} (hd : d 0 ≤ M ∨ d 1 ≤ M) :
    coeff d (h.subst (crossRatio R)) = coeff d (truncSeries (fun m => h.coeff m) M) := by
  rw [PowerSeries.coeff_subst hasSubst_crossRatio, truncSeries, map_sum]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (M + 1))]
  · exact Finset.sum_congr rfl fun m _ => by rw [coeff_C_mul, smul_eq_mul]
  · intro m hm
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hM
    refine hm ?_
    have h1 := coeff_mul_crossRatio_pow (R := R) 1 (show d 0 < m ∨ d 1 < m by omega)
    rw [one_mul] at h1
    simp only [h1, smul_zero]

/-- The coefficients of a product depend only on the coefficients of the factors of smaller degree. -/
theorem coeff_mul_congr {σ : Type*} (G : MvPowerSeries σ R) {f g : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (h : ∀ d' ≤ d, coeff d' f = coeff d' g) : coeff d (G * f) = coeff d (G * g) := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [h p.2 (le_of_le_of_eq le_add_self (Finset.HasAntidiagonal.mem_antidiagonal.mp hp))]

/-! ### The expansion in one of the two variables -/

/-- The coefficient of `u₁^q` in a power series in `u₀, u₁`, as a power series in `u₀`. -/
def column (q : ℕ) (f : MvPowerSeries (Fin 2) R) : PowerSeries R :=
  PowerSeries.mk fun p => coeff (Finsupp.single 0 p + Finsupp.single 1 q) f

/-- Multiplication by `u₀`. -/
theorem column_X_zero_mul (q : ℕ) (f : MvPowerSeries (Fin 2) R) : column q (X 0 * f) = PowerSeries.X * column q f := by
  classical
  refine PowerSeries.ext fun p => ?_
  rw [column, PowerSeries.coeff_mk, X_def, coeff_monomial_mul, one_mul]
  rcases p with _ | p
  · rw [PowerSeries.coeff_zero_X_mul, ite_eq_right]
    exact fun h => by simpa using h 0
  · rw [PowerSeries.coeff_succ_X_mul, column, PowerSeries.coeff_mk, ite_eq_left]
    · congr 2
      rw [Finsupp.single_add, add_right_comm, add_tsub_cancel_right]
    · refine le_add_right ?_
      rw [Finsupp.single_add]
      exact le_add_self

/-- Multiplication by `u₁`. -/
theorem column_X_one_mul (q : ℕ) (f : MvPowerSeries (Fin 2) R) :
    column 0 (X 1 * f) = 0 ∧ column (q + 1) (X 1 * f) = column q f := by
  classical
  constructor <;> refine PowerSeries.ext fun p => ?_
  · rw [column, PowerSeries.coeff_mk, X_def, coeff_monomial_mul, one_mul, map_zero, ite_eq_right]
    exact fun h => by simpa using h 1
  · rw [column, PowerSeries.coeff_mk, X_def, coeff_monomial_mul, one_mul, column, PowerSeries.coeff_mk, ite_eq_left]
    · congr 2
      rw [Finsupp.single_add, ← add_assoc, add_tsub_cancel_right]
    · rw [Finsupp.single_add, ← add_assoc]
      exact le_add_self

/-- The coefficients depend linearly on the series. -/
theorem column_add (q : ℕ) (f g : MvPowerSeries (Fin 2) R) : column q (f + g) = column q f + column q g :=
  PowerSeries.ext fun p => by simp only [column, PowerSeries.coeff_mk, map_add]

/-- The coefficients depend linearly on the series. -/
theorem column_C_mul (q : ℕ) (a : R) (f : MvPowerSeries (Fin 2) R) :
    column q (C a * f) = PowerSeries.C a * column q f :=
  PowerSeries.ext fun p => by simp only [column, PowerSeries.coeff_mk, coeff_C_mul, PowerSeries.coeff_C_mul]

/-- The coefficients of the constant series. -/
theorem column_one (q : ℕ) : column q (1 : MvPowerSeries (Fin 2) R) = if q = 0 then 1 else 0 := by
  classical
  refine PowerSeries.ext fun p => ?_
  have h : (Finsupp.single 0 p + Finsupp.single 1 q : Fin 2 →₀ ℕ) = 0 ↔ p = 0 ∧ q = 0 := by
    rw [add_eq_zero, Finsupp.single_eq_zero, Finsupp.single_eq_zero]
  rw [column, PowerSeries.coeff_mk, coeff_one]
  by_cases hq : q = 0
  · rw [ite_eq_left hq, PowerSeries.coeff_one]
    exact if_congr (h.trans (and_iff_left hq)) rfl rfl
  · rw [ite_eq_right hq, map_zero, ite_eq_right fun h' => hq (h.mp h').2]

/-- **The coefficient of `u₁^{q+1}` in `η^{m+1}`** is `C(q, m) u₀^{m+1}/(1 + u₀)^{q+1}`. -/
theorem column_crossRatio_pow (q m : ℕ) : (1 + PowerSeries.X) ^ (q + 1) * column (q + 1) (crossRatio R ^ (m + 1)) =
    (q.choose m : PowerSeries R) * PowerSeries.X ^ (m + 1) := by
  have h0 : ∀ m : ℕ, crossRatio R ^ (m + 1) + X 0 * crossRatio R ^ (m + 1) =
      X 1 * crossRatio R ^ (m + 1) + X 0 * (X 1 * crossRatio R ^ m) := fun m => by
    have h : X 0 * X 1 * invShift R = crossRatio R := rfl
    linear_combination (X 0 * X 1 * crossRatio R ^ m) * mul_invShift (R := R) - (1 + X 0 - X 1) * crossRatio R ^ m * h
  have h1 : ∀ q m : ℕ, (1 + PowerSeries.X) * column (q + 1) (crossRatio R ^ (m + 1)) =
      column q (crossRatio R ^ (m + 1)) + PowerSeries.X * column q (crossRatio R ^ m) := fun q m => by
    have h := congrArg (column (q + 1)) (h0 m)
    rwa [column_add, column_add, column_X_zero_mul, column_X_zero_mul, (column_X_one_mul q _).2,
      (column_X_one_mul q _).2,
      ← one_add_mul] at h
  have h2 : ∀ m : ℕ, column 0 (crossRatio R ^ (m + 1)) = 0 := fun m => by
    have h : crossRatio R ^ (m + 1) = X 1 * (X 0 * invShift R * crossRatio R ^ m) := by
      rw [pow_succ]; nth_rw 2 [crossRatio]; ring
    rw [h]
    exact (column_X_one_mul 0 _).1
  induction q generalizing m with
  | zero =>
    rw [zero_add, pow_one, h1, h2, zero_add]
    rcases m with _ | m
    · rw [pow_zero, column_one, ite_eq_left rfl, Nat.choose_self, Nat.cast_one, zero_add, pow_one, mul_one, one_mul]
    · rw [h2, mul_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
  | succ q ih =>
    rw [pow_succ, mul_assoc, h1, mul_add, ih, mul_left_comm]
    rcases m with _ | m
    · rw [pow_zero, column_one, ite_eq_right (Nat.succ_ne_zero q), mul_zero, mul_zero, add_zero, Nat.choose_zero_right,
        Nat.choose_zero_right]
    · rw [ih, Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- **The coefficient of `u₁^{q+1}` in `h(η)`**, `h = h₀ + h₁X + h₂X² + ⋯`, is the rational function
`∑_{m ≤ q} C(q, m) hₘ₊₁ u₀^{m+1}/(1 + u₀)^{q+1}`. -/
theorem column_subst_crossRatio (h : PowerSeries R) (q : ℕ) :
    (1 + PowerSeries.X) ^ (q + 1) * column (q + 1) (h.subst (crossRatio R)) =
      ∑ m ∈ Finset.range (q + 1), PowerSeries.C (q.choose m * h.coeff (m + 1)) * PowerSeries.X ^ (m + 1) := by
  have h1 : column (q + 1) (h.subst (crossRatio R)) = column (q + 1) (truncSeries (fun m => h.coeff m) (q + 1)) :=
    PowerSeries.ext fun p => by
      rw [column, column, PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_subst_crossRatio h (.inr ?_)]
      simp
  have hs : ∀ (s : Finset ℕ) (f : ℕ → MvPowerSeries (Fin 2) R),
      column (q + 1) (∑ m ∈ s, f m) = ∑ m ∈ s, column (q + 1) (f m) :=
    fun s f => PowerSeries.ext fun p => by simp only [column, PowerSeries.coeff_mk, map_sum]
  rw [h1, truncSeries, Finset.sum_range_succ', column_add, hs, pow_zero, column_C_mul, column_one,
    ite_eq_right (Nat.succ_ne_zero q), mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [column_C_mul, mul_left_comm, column_crossRatio_pow, map_mul, map_natCast]
  ring

/-- `(1 + X)^{-q-1} = ∑ₙ (-1)ⁿ C(n + q, q) Xⁿ`. -/
theorem one_add_X_pow_mul (q : ℕ) : (1 + PowerSeries.X) ^ (q + 1) *
    PowerSeries.mk (fun n => (-1 : R) ^ n * ((n + q).choose q : R)) = 1 := by
  have h := congrArg (PowerSeries.rescale (-1 : R)) (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one R q)
  have h1 : PowerSeries.rescale (-1 : R) PowerSeries.X = -PowerSeries.X := by
    rw [PowerSeries.rescale_X, map_neg, map_one, neg_one_mul]
  rw [map_mul, map_pow, map_sub, map_one, h1, sub_neg_eq_add, mul_comm] at h
  refine Eq.trans (congrArg ((1 + PowerSeries.X : PowerSeries R) ^ (q + 1) * ·) (PowerSeries.ext fun n => ?_)) h
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk, add_comm]

/-- **The coefficients of `h(η)`**: the coefficient of `u₀^{p+1} u₁^{q+1}` is
`∑_{m ≤ p} (-1)^{p-m} C(q, m) C(p + q - m, q) hₘ₊₁`. -/
theorem coeff_subst_crossRatio_succ (h : PowerSeries R) (p q : ℕ) :
    coeff (Finsupp.single 0 (p + 1) + Finsupp.single 1 (q + 1)) (h.subst (crossRatio R)) =
      ∑ m ∈ Finset.range (p + 1), (-1) ^ (p - m) * (q.choose m * (p - m + q).choose q) * h.coeff (m + 1) := by
  have h1 : column (q + 1) (h.subst (crossRatio R)) = PowerSeries.mk (fun n => (-1 : R) ^ n * ((n + q).choose q : R)) *
      ∑ m ∈ Finset.range (q + 1), PowerSeries.C (q.choose m * h.coeff (m + 1)) * PowerSeries.X ^ (m + 1) := by
    rw [← column_subst_crossRatio, ← mul_assoc, mul_comm _ ((1 + PowerSeries.X) ^ (q + 1)), one_add_X_pow_mul, one_mul]
  have h2 := congrArg (PowerSeries.coeff (p + 1)) h1
  rw [column, PowerSeries.coeff_mk] at h2
  rw [h2, Finset.mul_sum, map_sum]
  have h3 : ∀ m, PowerSeries.coeff (p + 1) (PowerSeries.mk (fun n => (-1 : R) ^ n * ((n + q).choose q : R)) *
      (PowerSeries.C (q.choose m * h.coeff (m + 1)) * PowerSeries.X ^ (m + 1))) =
        if m ≤ p then (-1) ^ (p - m) * (q.choose m * (p - m + q).choose q) * h.coeff (m + 1) else 0 := fun m => by
    rw [mul_left_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
    by_cases hm : m ≤ p
    · rw [ite_eq_left (Nat.succ_le_succ hm), ite_eq_left hm, PowerSeries.coeff_mk, Nat.succ_sub_succ]
      ring
    · rw [ite_eq_right (fun h => hm (Nat.le_of_succ_le_succ h)), ite_eq_right hm, mul_zero]
  simp only [h3]
  rw [← Finset.sum_filter]
  refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
  · have h := (Finset.mem_filter.mp hm).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le h)
  · have hq : q < m := by
      by_contra hq
      exact hm' (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩)
    rw [Nat.choose_eq_zero_of_lt hq, Nat.cast_zero, zero_mul, mul_zero, zero_mul]

end VertexAlgebraTools.FormalCalculus
