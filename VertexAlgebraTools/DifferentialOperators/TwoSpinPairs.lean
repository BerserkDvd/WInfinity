module

public import VertexAlgebraTools.DifferentialOperators.TwoPairs
public import VertexAlgebraTools.Series.Hypergeometric
public import VertexAlgebraTools.DifferentialOperators.MatrixPairs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Two pairs of particles with spin

Let `(x₀, x'₀)` and `(x₁, x'₁)` be two pairs of points, and let `η = (x'₀ - x₀)(x'₁ - x₁)/((x₀ - x₁)(x'₀ - x'₁))`. This
file solves the equation `H_x G = G H_{x'}` for matrices of functions of the form

`G = (x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} (A(η) + B(η) P)`   (`crossMatrix`)

with a constant matrix `P` and an operator `H = e₀∂₀² + e₁∂₁² - (x₀ - x₁)⁻²(a + bP)`. There are two cases.

* `isMatrixPairSolution_involution`: **`P² = 1`**, with `e₀ = e₁ = e` and `λ₀ = λ₁ = λ`. For `a = 2ε²/e`, `b = 2ε` and
  `g = ε/e`

  `A(η) = ₂F₁(g, -g; -λ; η)`,   `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`,

  if all numbers `1 + λ - k`, `k = 0, 1, 2, …`, are units.
* `isMatrixPairSolution_linear`: **`P² = κP`** for any number `κ`, zero included, with `e₀λ₀ = e₁λ₁ = μ`. For `a = 0`
  and `b = 2tμ` the solution is `1 + tηP`, if `2t(e₀ + e₁) = tκb` and if `1 + λ₀` and `1 + λ₁` are units.

In the spin Calogero Hamiltonian of `VertexAlgebraTools.DifferentialOperators.TwoKinds` the matrix `P` is

* the exchange of the matrix indices of two particles of the same kind, with `P² = 1` (`isMatrixPairSolution_two_same`),
  also the graded exchange of even and odd indices (`isMatrixPairSolution_superTwo_same`),
* the partial transpose of the exchange for two particles of different kinds, with `P² = KP`, where `K` is the number of
  the matrix indices (`isMatrixPairSolution_two_ne`). For `K₁` even and `K₂` odd indices it is a contraction with signs,
  and `P² = (K₁ - K₂)P` (`isMatrixPairSolution_superTwo_ne`).

Further statements: `descPoch_mul_coeff_directSeries`, `descPoch_mul_coeff_exchangeSeries` contain the coefficients of
the two hypergeometric series in closed form, and `crossMatrix_succ`, `crossMatrix_column` the expansions of `G` in the
differences `x'ᵢ - xᵢ` (for `1 + tηP` also `crossMatrix_linear_succ`, `crossMatrix_linear_column`).

*Proof.* Let `P² = 1`. On the images of the projections `(1 ± P)/2` the Hamiltonian is the scalar one with the coupling
constant `e(g² ± g)`, and `A ± B` is the hypergeometric solution of `isPairSolution_series`: the series satisfy
`ηA' = gB` and `η(1-η)B' = (1+λ)B - gηA`, and this gives the recursion for the coefficients of `A ± B`.

Let `P² = κP`. Write `D` for the difference of the kinetic terms in the variables `x` and `x'`, and `N` for the
difference of the multiplications by `(x₀ - x₁)⁻²` and `(x'₀ - x'₁)⁻²`. If `e₀λ₀ = e₁λ₁ = μ`, then `D1 = 0` and
`Dη = 2μ N1 + 2(e₀ + e₁) Nη`. The equation for `1 + tηP` follows. Both sides of the second formula are linear in `e₀`,
`e₁` and `μ`, so it is enough to prove it for three triples of numbers, where it is the scalar equation
`isPairSolution_linear`.

*Sources.* For equal particles and `λ = -1 - Kg` the functions `A` and `B` are, up to a common factor, those in the
four-point function of V. G. Knizhnik and A. B. Zamolodchikov, Nucl. Phys. B 247 (1984), 83–103, see E. Kiritsis and
V. Niarchos, arXiv:1011.5900v3, (4.22) and (4.23). The Knizhnik–Zamolodchikov equation with an arbitrary number in place
of the rank, so that `λ` and `g` are independent, is solved in P. Etingof, I. Motorin, A. Varchenko and I. Zhu,
arXiv:2504.02266v3, Appendix A. For `K = 2` see also B. Estienne and B. A. Bernevig, arXiv:1107.2534v1, (44) and (45).
For different kinds and `K = 1` the linear function occurs in K. Papadodimas and S. Raju, arXiv:1108.3077v1, (3.10).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The two hypergeometric series -/

/-- The series `A(η) = ₂F₁(g, -g; -λ; η)`. -/
def directSeries (g lam : R) : PowerSeries R := hypergeometricSeries g (-g) (-lam)

/-- The series `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`. It is zero if `λ` is not a unit. -/
def exchangeSeries (g lam : R) : PowerSeries R :=
  PowerSeries.C (g * Ring.inverse lam) * (PowerSeries.X * hypergeometricSeries (1 + g) (1 - g) (1 - lam))

section Series

variable {g lam : R}

/-- `A(0) = 1`. -/
theorem coeff_zero_directSeries : (directSeries g lam).coeff 0 = 1 := coeff_zero_hypergeometricSeries _ _ _

omit [Algebra ℚ R] in
/-- The coefficients of `C a · X · h`. -/
private theorem coeff_C_mul_X_mul (a : R) (h : PowerSeries R) : (PowerSeries.C a * (PowerSeries.X * h)).coeff 0 = 0 ∧
    ∀ m, (PowerSeries.C a * (PowerSeries.X * h)).coeff (m + 1) = a * h.coeff m := by
  refine ⟨by rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero], fun m => ?_⟩
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

/-- `B(0) = 0`. -/
theorem coeff_zero_exchangeSeries : (exchangeSeries g lam).coeff 0 = 0 := (coeff_C_mul_X_mul _ _).1

variable (h0 : ∀ m : ℕ, IsUnit (1 + lam - m))
include h0

omit [Algebra ℚ R] in
private theorem isUnit_neg_add (m : ℕ) : IsUnit (-lam + m) := by
  have h := (h0 (m + 1)).neg
  rwa [show -(1 + lam - ((m + 1 : ℕ) : R)) = -lam + m by push_cast; ring] at h

omit [Algebra ℚ R] in
private theorem isUnit_one_sub_add (m : ℕ) : IsUnit (1 - lam + m) := by
  have h := isUnit_neg_add h0 (m + 1)
  rwa [show -lam + ((m + 1 : ℕ) : R) = 1 - lam + m by push_cast; ring] at h

/-- `η A' = g B`, in coefficients. -/
theorem coeff_directSeries (m : ℕ) :
    (m : R) * (directSeries g lam).coeff m = g * (exchangeSeries g lam).coeff m := by
  cases m with
  | zero => rw [coeff_zero_exchangeSeries, Nat.cast_zero, zero_mul, mul_zero]
  | succ m =>
    have hl : IsUnit lam := by simpa using (isUnit_neg_add h0 0).neg
    have h1 := mul_coeff_succ_hypergeometricSeries g (-g) (isUnit_neg_add h0) m
    rw [add_comm g 1, show -g + 1 = 1 - g by ring, show -lam + 1 = 1 - lam by ring] at h1
    have h2 := Ring.mul_inverse_cancel _ hl
    refine hl.mul_left_cancel ?_
    rw [exchangeSeries, (coeff_C_mul_X_mul _ _).2, directSeries]
    push_cast
    linear_combination -h1 - g ^ 2 * (hypergeometricSeries (1 + g) (1 - g) (1 - lam)).coeff m * h2

/-- `η (1-η) B' = (1+λ) B - g η A`, in coefficients. -/
theorem coeff_succ_exchangeSeries (m : ℕ) : ((m : R) - lam) * (exchangeSeries g lam).coeff (m + 1) =
    m * (exchangeSeries g lam).coeff m - g * (directSeries g lam).coeff m := by
  have hl : IsUnit lam := by simpa using (isUnit_neg_add h0 0).neg
  have h2 := Ring.mul_inverse_cancel _ hl
  cases m with
  | zero =>
    rw [exchangeSeries, (coeff_C_mul_X_mul _ _).2, coeff_zero_hypergeometricSeries, coeff_zero_directSeries]
    push_cast
    linear_combination -g * h2
  | succ m =>
    have h1 := coeff_directSeries (g := g) h0 (m + 1)
    have h3 := coeff_succ_hypergeometricSeries (1 + g) (1 - g) (isUnit_one_sub_add h0) m
    refine (isUnit_natCast_of_pos (R := R) m.succ_pos).mul_left_cancel ?_
    rw [exchangeSeries, (coeff_C_mul_X_mul _ _).2] at h1 ⊢
    rw [(coeff_C_mul_X_mul _ _).2]
    push_cast at h1 ⊢
    linear_combination g * Ring.inverse lam * h3 + g * h1

/-- **The coefficients of `B(η)`**: `[λ]_{m+1} m! B_{m+1} = (-1)ᵐ g (1² - g²)(2² - g²) ⋯ (m² - g²)`. -/
theorem descPoch_mul_coeff_exchangeSeries (m : ℕ) :
    descPoch lam (m + 1) * (m.factorial * (exchangeSeries g lam).coeff (m + 1)) =
      (-1) ^ m * (g * ∏ j ∈ Finset.range m, (((j : R) + 1) ^ 2 - g ^ 2)) := by
  induction m with
  | zero =>
    have h := coeff_succ_exchangeSeries (g := g) h0 0
    rw [coeff_zero_exchangeSeries, coeff_zero_directSeries] at h
    rw [zero_add, descPoch_one, Nat.factorial_zero, Finset.prod_range_zero]
    push_cast at h ⊢
    linear_combination -h
  | succ m ih =>
    have h1 := coeff_succ_exchangeSeries (g := g) h0 (m + 1)
    have h2 := coeff_directSeries (g := g) h0 (m + 1)
    rw [descPoch_succ, Nat.factorial_succ, Finset.prod_range_succ, pow_succ]
    push_cast at h1 h2 ⊢
    linear_combination -(descPoch lam (m + 1) * (m + 1) * m.factorial) * h1 +
      descPoch lam (m + 1) * m.factorial * g * h2 - ((m + 1) ^ 2 - g ^ 2) * ih

/-- **The coefficients of `A(η)`**: `[λ]_{m+1} (m+1)! A_{m+1} = (-1)ᵐ g² (1² - g²)(2² - g²) ⋯ (m² - g²)`. -/
theorem descPoch_mul_coeff_directSeries (m : ℕ) :
    descPoch lam (m + 1) * ((m + 1).factorial * (directSeries g lam).coeff (m + 1)) =
      (-1) ^ m * (g ^ 2 * ∏ j ∈ Finset.range m, (((j : R) + 1) ^ 2 - g ^ 2)) := by
  have h1 := coeff_directSeries (g := g) h0 (m + 1)
  have h2 := descPoch_mul_coeff_exchangeSeries (g := g) h0 m
  rw [Nat.factorial_succ]
  push_cast at h1 ⊢
  linear_combination descPoch lam (m + 1) * m.factorial * h1 + g * h2

/-- The recursion for the coefficients of `A + σB`, `σ² = 1`. -/
theorem coeff_succ_add_smul {σ : R} (hσ : σ * σ = 1) (m : ℕ) :
    (directSeries g lam + σ • exchangeSeries g lam).coeff (m + 1) * ((m + 1) * (m - lam)) =
      (directSeries g lam + σ • exchangeSeries g lam).coeff m * ((m - g * σ) * (m + 1 + g * σ)) := by
  have h1 := coeff_directSeries (g := g) h0 (m + 1)
  have h2 := coeff_directSeries (g := g) h0 m
  have h3 := coeff_succ_exchangeSeries (g := g) h0 m
  simp only [map_add, map_smul, smul_eq_mul]
  push_cast at h1
  linear_combination (m - lam) * h1 + (g + σ * (m + 1)) * h3 - (m + 1 + σ * g) * h2 +
    (g ^ 2 * (directSeries g lam).coeff m + g * (exchangeSeries g lam).coeff m +
      g ^ 2 * σ * (exchangeSeries g lam).coeff m) * hσ

end Series

/-! ### Matrices of functions of the cross ratio -/

section Matrices

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Matrices of functions of the cross ratio.** For two power series `A`, `B` and a matrix `P` these are the
coefficients `Kₛ` of the matrix `A(η) + B(η) P`, as a function of the two pairs of points. -/
def crossMatrix (A B : PowerSeries R) (P : Matrix m m (ConfigRing 2 R)) (s : Fin 2 → ℕ) : Matrix m m (ConfigRing 2 R) :=
  crossFamily A s • 1 + crossFamily B s • P

omit [Algebra ℚ R] in
/-- `crossFamily` is additive. -/
private theorem crossFamily_add_smul (h h' : PowerSeries R) (σ : R) :
    crossFamily (h + σ • h') = crossFamily h + σ • crossFamily h' := funext fun s => by
  have hS := FormalCalculus.hasSubst_crossRatio (R := R)
  rw [Pi.add_apply, Pi.smul_apply, crossFamily, crossFamily, crossFamily, PowerSeries.subst_add hS,
    PowerSeries.subst_smul hS]
  simp only [twoPairFamily, map_add, map_smul, add_smul, smul_eq_mul, mul_smul]

omit [Algebra ℚ R] [Fintype m] in
/-- The matrix `A(η) + B(η) P` is normalized if `A(0) = 1` and `B(0) = 0`, for a constant matrix `P`. -/
theorem isNormalizedPairMatrix_crossMatrix {A B : PowerSeries R} (hA : A.coeff 0 = 1) (hB : B.coeff 0 = 0)
    {P : Matrix m m (ConfigRing 2 R)} (hP : ∀ x y, ∃ r : R, P x y = algebraMap R _ r) :
    IsNormalizedPairMatrix (crossMatrix A B P) := by
  have h1 := isNormalizedPair_crossFamily hA
  have h2 : IsNormalizedPair (crossFamily (1 + (1 : R) • B)) := isNormalizedPair_crossFamily (by
    rw [map_add, map_smul, hB, smul_zero, add_zero, PowerSeries.coeff_zero_one])
  have h3 : IsNormalizedPair (crossFamily (1 : PowerSeries R)) :=
    isNormalizedPair_crossFamily PowerSeries.coeff_zero_one
  have h4 (s : Fin 2 → ℕ) : crossFamily B s = crossFamily (1 + (1 : R) • B) s - crossFamily 1 s := by
    rw [crossFamily_add_smul, Pi.add_apply, Pi.smul_apply, one_smul, add_sub_cancel_left]
  refine ⟨?_, fun s x y => ?_⟩
  · rw [crossMatrix, h1.leading, h4, h2.leading, h3.leading, sub_self, one_smul, zero_smul, add_zero]
  · obtain ⟨r, hr⟩ := hP x y
    rw [crossMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hr, smul_eq_mul, smul_eq_mul,
      mul_comm (crossFamily B s), ← Algebra.smul_def, Matrix.one_apply]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · split_ifs
      · rw [mul_one]; exact h1.mem s
      · rw [mul_zero]; exact zero_mem _
    · rw [h4]; exact sub_mem (h2.mem s) (h3.mem s)

omit [Algebra ℚ R] [Fintype m] in
/-- **The coefficients of the matrix `A(η) + B(η) P`** in the expansion in both differences `x'ᵢ - xᵢ`. -/
theorem crossMatrix_succ (A B : PowerSeries R) (P : Matrix m m (ConfigRing 2 R)) (p q : ℕ) :
    crossMatrix A B P ![p + 1, q + 1] = (ConfigRing.invDiff0 0 1 ^ (p + q + 2) : ConfigRing 2 R) •
      ∑ k ∈ Finset.range (p + 1), ((-1) ^ (p - k) * (q.choose k * (p - k + q).choose q) : R) •
        (A.coeff (k + 1) • 1 + B.coeff (k + 1) • P) := by
  rw [crossMatrix, crossFamily_succ, crossFamily_succ]
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, smul_assoc]
  rw [smul_comm (_ : ConfigRing 2 R) (_ : R), smul_comm (_ : ConfigRing 2 R) (_ : R)]

omit [Algebra ℚ R] [Fintype m] in
/-- **The expansion of the matrix `A(η) + B(η) P` in the difference `x'₁ - x₁`** of the second pair. The matrix elements
of the coefficients of `(x'₁ - x₁)^{q+1}` are rational functions of `x₀, x'₀, x₁`. Here they are power series in the
variable `x'₀ - x₀`, and the equation is multiplied by `(x'₀ - x₁)^{q+1}`. -/
theorem crossMatrix_column (A B : PowerSeries R) (P : Matrix m m (ConfigRing 2 R)) (q : ℕ)
    (x y : m) : (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X) ^ (q + 1) *
        PowerSeries.mk (fun p => crossMatrix A B P ![p, q + 1] x y) =
      ∑ k ∈ Finset.range (q + 1), PowerSeries.C ((q.choose k : R) • ConfigRing.invDiff0 0 1 ^ (k + 1) *
        (A.coeff (k + 1) • 1 + B.coeff (k + 1) • P : Matrix m m (ConfigRing 2 R)) x y) *
          PowerSeries.X ^ (k + 1) := by
  let d : ConfigRing 2 R := (1 : Matrix m m (ConfigRing 2 R)) x y
  have h (s : Fin 2 → ℕ) : crossMatrix A B P s x y = d * crossFamily A s + P x y * crossFamily B s := by
    rw [crossMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm d,
      mul_comm (P x y)]
  have h1 : PowerSeries.mk (fun p => crossMatrix A B P ![p, q + 1] x y) =
      PowerSeries.C d * PowerSeries.mk (fun p => crossFamily A ![p, q + 1]) +
        PowerSeries.C (P x y) * PowerSeries.mk (fun p => crossFamily B ![p, q + 1]) := PowerSeries.ext fun p => by
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, h]
  rw [h1, mul_add, mul_left_comm, mul_left_comm _ (PowerSeries.C (P x y)), crossFamily_column, crossFamily_column,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add]
  refine congrArg (fun f => PowerSeries.C f * _) ?_
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  change _ = _ * (A.coeff (k + 1) • d + _)
  simp only [Algebra.smul_def, map_mul]
  ring

omit [Algebra ℚ R] in
/-- The coefficients of `tη`. -/
private theorem coeff_succ_smul_X (t : R) (k : ℕ) :
    (t • PowerSeries.X : PowerSeries R).coeff (k + 1) = if k = 0 then t else 0 := by
  rw [map_smul, PowerSeries.coeff_X, smul_eq_mul]
  by_cases hk : k = 0
  · rw [hk, ite_eq_left rfl, ite_eq_left rfl, mul_one]
  · rw [ite_eq_right hk, ite_eq_right (by omega), mul_zero]

omit [Algebra ℚ R] [Fintype m] in
/-- **The coefficients of the matrix `1 + tηP`** in the expansion in both differences `x'ᵢ - xᵢ`. -/
theorem crossMatrix_linear_succ (t : R) (P : Matrix m m (ConfigRing 2 R)) (p q : ℕ) :
    crossMatrix 1 (t • PowerSeries.X) P ![p + 1, q + 1] = (ConfigRing.invDiff0 0 1 ^ (p + q + 2) : ConfigRing 2 R) •
      ((-1) ^ p * (p + q).choose q * t) • P := by
  rw [crossMatrix_succ, Finset.sum_eq_single 0]
  · rw [coeff_succ_smul_X, ite_eq_left rfl, zero_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_smul,
      zero_add, smul_smul, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  · intro k _ hk
    rw [coeff_succ_smul_X, ite_eq_right hk, zero_smul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k),
      zero_smul, add_zero, smul_zero]
  · exact fun h => absurd (Finset.mem_range.mpr p.succ_pos) h

omit [Algebra ℚ R] [Fintype m] in
/-- **The expansion of the matrix `1 + tηP` in the difference `x'₁ - x₁`** of the second pair, as in
`crossMatrix_column`. -/
theorem crossMatrix_linear_column (t : R) (P : Matrix m m (ConfigRing 2 R)) (q : ℕ) (x y : m) :
    (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X) ^ (q + 1) *
        PowerSeries.mk (fun p => crossMatrix 1 (t • PowerSeries.X) P ![p, q + 1] x y) =
      PowerSeries.C (t • ConfigRing.invDiff0 0 1 * P x y) * PowerSeries.X := by
  rw [crossMatrix_column, Finset.sum_eq_single 0]
  · rw [coeff_succ_smul_X, ite_eq_left rfl, zero_add, PowerSeries.coeff_one, ite_eq_right one_ne_zero, zero_smul,
      zero_add, Matrix.smul_apply, Nat.choose_zero_right, Nat.cast_one, one_smul, pow_one, pow_one, mul_smul_comm,
      smul_mul_assoc]
  · intro k _ hk
    rw [coeff_succ_smul_X, ite_eq_right hk, zero_smul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k),
      zero_smul, add_zero, Matrix.zero_apply, mul_zero, map_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_range.mpr q.succ_pos) h

/-! ### Constant matrices with the square one -/

omit [Algebra ℚ R] in
/-- For two particles the potential with equal coupling constants has two equal terms. -/
private theorem potential_const (a : R) : potential (fun _ _ : Fin 2 => a) = (2 * a) • ConfigRing.invDiff0 0 1 ^ 2 := by
  simp only [potential, Fin.sum_univ_two, ConfigRing.invDiff0_self, ConfigRing.invDiff0_swap 0 1, neg_sq,
    zero_pow two_ne_zero, smul_zero, zero_add, add_zero, two_mul, add_smul]

section Involution

variable {P : Matrix m m R} (hP : P * P = 1)

/-- The projections `(1 ± P)/2`. -/
private def signProjection (P : Matrix m m R) (b : Bool) : Matrix m m R :=
  ratHalf R • (1 + (if b then (1 : R) else -1) • P)

include hP in
private theorem signProjection_mul (a b : Bool) : signProjection P a * signProjection P b =
    if a = b then signProjection P a else 0 := by
  have h2 : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  have key (σ τ : R) : ratHalf R • (1 + σ • P) * ratHalf R • (1 + τ • P) =
      (ratHalf R * ratHalf R) • ((1 + σ * τ) • 1 + (σ + τ) • P) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, hP, Matrix.one_mul, Matrix.mul_one]
    module
  unfold signProjection
  rw [key]
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.true_eq_false]
  · linear_combination (norm := module) (ratHalf R * h2) • (1 - P)
  · module
  · module
  · linear_combination (norm := module) (ratHalf R * h2) • (1 + P)

omit [Fintype m] in
/-- A combination of the two projections in terms of the identity matrix and `P`. -/
private theorem sum_signProjection (P : Matrix m m R) (A B : ConfigRing 2 R) (x y : m) :
    ∑ b, signProjection P b x y • (A + (if b then (1 : R) else -1) • B) =
      (A • 1 + B • P.map (algebraMap R _) : Matrix m m (ConfigRing 2 R)) x y := by
  have h2 : algebraMap R (ConfigRing 2 R) 2 * algebraMap R (ConfigRing 2 R) (ratHalf R) = 1 := by
    rw [← map_mul, two_mul_ratHalf, map_one]
  rw [map_ofNat] at h2
  have h3 (b : Bool) : signProjection P b x y =
      ratHalf R * ((if x = y then 1 else 0) + (if b then (1 : R) else -1) * P x y) := by
    rw [signProjection, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]; rfl
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply]
  simp only [h3, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Algebra.smul_def, map_mul, map_add, map_neg,
    map_one, apply_ite (algebraMap R (ConfigRing 2 R)), map_zero]
  linear_combination ((if x = y then (1 : ConfigRing 2 R) else 0) * A + algebraMap R _ (P x y) * B) * h2

include hP in
/-- **Two pairs of points and a constant matrix `P` with `P² = 1`.** Let both particles have the mass `e` and the
exponent `λ`, let `g = ε/e`, let all numbers `1 + λ - k`, `k = 0, 1, 2, …`, be units, and let
`W = 2(x₀ - x₁)⁻²(ε²/e + εP)`. With the cross ratio `η` the matrix of functions
`G = (x'₀ - x₀)^{-1-λ} (x'₁ - x₁)^{-1-λ} (A(η) + B(η) P)` satisfies `H_x G = G H_{x'}` for `H = e∂₀² + e∂₁² - W`. Here
`A(η) = ₂F₁(g, -g; -λ; η)` and `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`. -/
theorem isMatrixPairSolution_involution {e : Rˣ} {ε g lam : R} (hg : (e : R) * g = ε)
    (h0 : ∀ k : ℕ, IsUnit (1 + lam - k)) : IsMatrixPairSolution (fun _ : Fin 2 => (e : R))
      ((ConfigRing.invDiff0 (0 : Fin 2) 1 ^ 2 : ConfigRing 2 R) •
        ((2 * ((e⁻¹ : Rˣ) * ε ^ 2)) • 1 + (2 * ε) • P.map (algebraMap R (ConfigRing 2 R)))) (fun _ => lam)
      (crossMatrix (directSeries g lam) (exchangeSeries g lam) (P.map (algebraMap R (ConfigRing 2 R)))) := by
  let σ (b : Bool) : R := if b then 1 else -1
  have hσ (b : Bool) : σ b * σ b = 1 := by cases b <;> simp [σ]
  have hk (b : Bool) : IsPairSolution (fun _ : Fin 2 => (e : R)) (fun _ _ => (e⁻¹ : Rˣ) * ε ^ 2 + σ b * ε)
      (fun _ => lam) (crossFamily (directSeries g lam + σ b • exchangeSeries g lam)) := by
    refine isPairSolution_series (β := -(g * σ b)) (by simpa using h0 0) ?_ ?_ fun k => ?_
    · have h1 : ((e⁻¹ : Rˣ) : R) * e = 1 := Units.inv_mul e
      rw [← hg]
      linear_combination (2 * e * g ^ 2) * h1 - 2 * e * g ^ 2 * hσ b
    · rw [map_add, map_smul, coeff_zero_directSeries, coeff_zero_exchangeSeries, smul_zero, add_zero]
    · rw [coeff_succ_add_smul h0 (hσ b)]; ring
  have h := isMatrixPairSolution_of_projections hk (signProjection_mul hP)
  have hK : (fun (s : Fin 2 → ℕ) x y => ∑ b, signProjection P b x y •
      crossFamily (directSeries g lam + σ b • exchangeSeries g lam) s) =
        crossMatrix (directSeries g lam) (exchangeSeries g lam) (P.map (algebraMap R _)) :=
    funext fun s => Matrix.ext fun x y => by
      simp only [crossFamily_add_smul]
      exact sum_signProjection P _ _ x y
  let v : ConfigRing 2 R := ConfigRing.invDiff0 0 1 ^ 2
  let W : Matrix m m (ConfigRing 2 R) :=
    v • ((2 * ((e⁻¹ : Rˣ) * ε ^ 2)) • 1 + (2 * ε) • P.map (algebraMap R (ConfigRing 2 R)))
  have hW : (fun x y => ∑ b, signProjection P b x y •
      potential fun _ _ : Fin 2 => ((e⁻¹ : Rˣ) : R) * ε ^ 2 + σ b * ε) = W := by
    have h1 (b : Bool) : potential (fun _ _ : Fin 2 => ((e⁻¹ : Rˣ) : R) * ε ^ 2 + σ b * ε) =
        (2 * ((e⁻¹ : Rˣ) * ε ^ 2)) • v + σ b • (2 * ε) • v := by rw [potential_const]; module
    have h2 : W = ((2 * ((e⁻¹ : Rˣ) * ε ^ 2)) • v) • 1 + ((2 * ε) • v) • P.map (algebraMap R (ConfigRing 2 R)) := by
      rw [smul_assoc, smul_assoc, ← smul_comm v, ← smul_comm v, ← smul_add]
    refine Matrix.ext fun x y => ?_
    simp only [h1]
    exact (sum_signProjection P _ _ x y).trans (congrArg (fun M : Matrix m m (ConfigRing 2 R) => M x y) h2).symm
  rw [hK, hW] at h
  exact h

end Involution

/-! ### Constant matrices with `P² = κP` -/

omit [Algebra ℚ R] in
/-- The functions `pairFunction K` are linear in `K`. -/
private theorem pairFunction_add_smul {n : ℕ} (K K' : (Fin n → ℕ) → ConfigRing n R) (r r' : R) :
    pairFunction (r • K + r' • K') = r • pairFunction K + r' • pairFunction K' := funext fun s => by
  simp only [pairFunction, Pi.add_apply, Pi.smul_apply]
  split_ifs
  · rfl
  · rw [smul_zero, smul_zero, add_zero]

section Free

variable (R) in
/-- The function `1`, as a function of two pairs of points. -/
private def one₂ : PairFunction 2 R := pairFunction (crossFamily (1 : PowerSeries R))

variable (R) in
/-- The cross ratio, as a function of two pairs of points. -/
private def eta₂ : PairFunction 2 R := pairFunction (crossFamily (PowerSeries.X : PowerSeries R))

/-- The difference of the multiplications by `(x₀ - x₁)⁻²` and by `(x'₀ - x'₁)⁻²`. -/
private def potDiff (G : PairFunction 2 R) : PairFunction 2 R :=
  mulUnprimed (ConfigRing.invDiff0 0 1 ^ 2) G - mulPrimed (ConfigRing.invDiff0 0 1 ^ 2) G

/-- The difference of the kinetic terms in the variables `x` and `x'`. -/
private def kinDiff (e lam : Fin 2 → R) (G : PairFunction 2 R) : PairFunction 2 R :=
  ∑ i, e i • (derivUnprimed lam i ^ 2) G - ∑ i, e i • (derivPrimed lam i ^ 2) G

private theorem mulPrimed_smul (a : R) (f : ConfigRing 2 R) (G : PairFunction 2 R) :
    mulPrimed (a • f) G = a • mulPrimed f G := funext fun s => by
  simp only [mulPrimed, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, map_smul, Finset.smul_sum, smul_mul_assoc]
  exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _

omit [Algebra ℚ R] in
private theorem mulUnprimed_smul (a : R) (f : ConfigRing 2 R) (G : PairFunction 2 R) :
    mulUnprimed (a • f) G = a • mulUnprimed f G := funext fun s => smul_mul_assoc a f (G s)

/-- The equation for scalar functions in terms of the two differences. -/
private theorem isPairSolution_iff_diff {e lam : Fin 2 → R} {a : R} {K : (Fin 2 → ℕ) → ConfigRing 2 R} :
    IsPairSolution e (fun _ _ => a) lam K ↔ kinDiff e lam (pairFunction K) = (2 * a) • potDiff (pairFunction K) := by
  unfold IsPairSolution kinDiff potDiff hamiltonianUnprimed hamiltonianPrimed
  rw [potential_const]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, mulPrimed_smul, mulUnprimed_smul, smul_sub]
  constructor <;> intro h
  · linear_combination (norm := module) h
  · linear_combination (norm := module) h

omit [Algebra ℚ R] in
private theorem kinDiff_add_smul (e lam : Fin 2 → R) (G G' : PairFunction 2 R) (r r' : R) :
    kinDiff e lam (r • G + r' • G') = r • kinDiff e lam G + r' • kinDiff e lam G' := by
  simp only [kinDiff, map_add, map_smul, Fin.sum_univ_two]
  module

private theorem potDiff_add_smul (G G' : PairFunction 2 R) (r r' : R) :
    potDiff (r • G + r' • G') = r • potDiff G + r' • potDiff G' := by
  simp only [potDiff, map_add, map_smul]
  module

/-- The kinetic terms are linear in the masses and in the products `eᵢλᵢ = μ`. -/
private theorem kinDiff_apply {e lam : Fin 2 → R} {μ : R} (h0 : e 0 * lam 0 = μ) (h1 : e 1 * lam 1 = μ)
    (G : PairFunction 2 R) (s : Fin 2 → ℤ) : kinDiff e lam G s =
      e 0 • (ConfigRing.pderiv 0 (ConfigRing.pderiv 0 (G s)) -
        (2 * (s 0 : R)) • ConfigRing.pderiv 0 (G (s + Pi.single 0 1))) +
      e 1 • (ConfigRing.pderiv 1 (ConfigRing.pderiv 1 (G s)) -
        (2 * (s 1 : R)) • ConfigRing.pderiv 1 (G (s + Pi.single 1 1))) +
      μ • (2 : R) • (ConfigRing.pderiv 0 (G (s + Pi.single 0 1)) + ConfigRing.pderiv 1 (G (s + Pi.single 1 1))) := by
  have h := hamiltonianUnprimed_sub_apply e (fun _ _ => 0) lam G s
  have h2 : potential (fun _ _ : Fin 2 => (0 : R)) = 0 := by rw [potential_const, mul_zero, zero_smul]
  have h3 : mulPrimed (0 : ConfigRing 2 R) G = 0 := by
    have h4 := mulPrimed_smul (0 : R) (0 : ConfigRing 2 R) G
    rwa [zero_smul, zero_smul] at h4
  rw [h2, h3, zero_mul, sub_zero, Pi.zero_apply, add_zero, Fin.sum_univ_two] at h
  have h5 : hamiltonianUnprimed e (fun _ _ => 0) lam G s - hamiltonianPrimed e (fun _ _ => 0) lam G s =
      kinDiff e lam G s := by
    have h6 : mulUnprimed (0 : ConfigRing 2 R) G = 0 := funext fun s => zero_mul _
    unfold hamiltonianUnprimed hamiltonianPrimed kinDiff
    rw [h2]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, h3, h6, sub_zero]
    rfl
  rw [← h5, h]
  linear_combination (norm := module) (2 : R) • h0 • ConfigRing.pderiv 0 (G (s + Pi.single 0 1)) +
    (2 : R) • h1 • ConfigRing.pderiv 1 (G (s + Pi.single 1 1))

omit [Algebra ℚ R] in
/-- The linear function `1 + fη` of the cross ratio. -/
private theorem crossFamily_linear (f : R) : crossFamily (1 + f • PowerSeries.X : PowerSeries R) =
    twoPairFamily (1 + MvPowerSeries.C f * FormalCalculus.crossRatio R) := by
  have hS := FormalCalculus.hasSubst_crossRatio (R := R)
  rw [crossFamily, PowerSeries.subst_add hS, PowerSeries.subst_smul hS, PowerSeries.subst_X hS,
    ← PowerSeries.coe_substAlgHom hS, map_one, MvPowerSeries.smul_eq_C_mul]

/-- Without interaction the function `1` is a solution. -/
private theorem kinDiff_one {e lam : Fin 2 → R} (hl : ∀ i, IsUnit (1 + lam i)) : kinDiff e lam (one₂ R) = 0 := by
  classical
  suffices h : IsPairSolution e (fun _ _ => 0) lam (crossFamily 1) from
    (isPairSolution_iff_diff.mp h).trans (by rw [mul_zero, zero_smul])
  have h := crossFamily_linear (0 : R)
  rw [zero_smul, add_zero, map_zero, zero_mul, add_zero] at h
  rw [h]
  refine isPairSolution_twoPairFamily hl (fun d _ hd => by rw [MvPowerSeries.coeff_one, ite_eq_right hd]) fun d => ?_
  have h1 (i : Fin 2) : MvPowerSeries.coeff (d + Finsupp.single i 1) (1 : MvPowerSeries (Fin 2) R) = 0 := by
    rw [MvPowerSeries.coeff_one, ite_eq_right fun h => ?_]
    have h2 := DFunLike.congr_fun h i
    simp at h2
  rw [h1, h1, add_zero, zero_mul, add_zero, mul_zero, mul_zero, sub_zero, add_zero, MvPowerSeries.coeff_one]
  split_ifs with hd
  · subst hd; simp
  · simp

/-- The equation for the cross ratio, if `(e₀ + e₁)/μ` is a unit. -/
private theorem kinDiff_eta_of_isUnit {e lam : Fin 2 → R} {f μ : R} (hl : ∀ i, IsUnit (1 + lam i))
    (h0 : e 0 * lam 0 = μ) (h1 : e 1 * lam 1 = μ) (hf : f * μ = e 0 + e 1) (hu : IsUnit f) :
    kinDiff e lam (eta₂ R) = (2 * μ) • potDiff (one₂ R) + (2 * (e 0 + e 1)) • potDiff (eta₂ R) := by
  have h := isPairSolution_linear (c := fun _ _ => e 0 + e 1) hl h0 h1 (two_mul _).symm hf
  rw [← crossFamily_linear, ← one_smul R (1 : PowerSeries R)] at h
  have h2 : pairFunction (crossFamily ((1 : R) • (1 : PowerSeries R) + f • PowerSeries.X)) =
      (1 : R) • one₂ R + f • eta₂ R := by
    rw [one_smul, crossFamily_add_smul]
    have h3 := pairFunction_add_smul (crossFamily (1 : PowerSeries R)) (crossFamily PowerSeries.X) 1 f
    rwa [one_smul] at h3
  rw [isPairSolution_iff_diff, h2, kinDiff_add_smul, kinDiff_one hl, potDiff_add_smul] at h
  refine hu.smul_left_cancel.mp ?_
  linear_combination (norm := module) h - (2 : R) • hf • potDiff (one₂ R)

/-- **The equation for the cross ratio `η`.** Let `e₀λ₀ = e₁λ₁ = μ`. The kinetic terms map `η` to the function
`2μ + 2(e₀ + e₁)η`, multiplied by the difference of `(x₀ - x₁)⁻²` and `(x'₀ - x'₁)⁻²`. -/
private theorem kinDiff_eta {e lam : Fin 2 → R} {μ : R} (h0 : e 0 * lam 0 = μ) (h1 : e 1 * lam 1 = μ) :
    kinDiff e lam (eta₂ R) = (2 * μ) • potDiff (one₂ R) + (2 * (e 0 + e 1)) • potDiff (eta₂ R) := by
  have hn (n : ℕ) (hn : 0 < n) : IsUnit (n : R) := isUnit_natCast_of_pos hn
  have hh : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  have hu2 : IsUnit (2 : R) := by exact_mod_cast hn 2 two_pos
  have hu3 : IsUnit (3 : R) := by exact_mod_cast hn 3 three_pos
  -- both sides are linear in `e₀`, `e₁`, `μ`, so three cases are enough
  have c1 := kinDiff_eta_of_isUnit (R := R) (e := ![1, 1]) (lam := ![1, 1]) (μ := 1) (f := 2)
    (fun i => by fin_cases i <;> simpa [one_add_one_eq_two] using hu2) (one_mul _) (one_mul _)
    (by simp [one_add_one_eq_two]) hu2
  have c2 := kinDiff_eta_of_isUnit (R := R) (e := ![1, 1]) (lam := ![2, 2]) (μ := 2) (f := 1)
    (fun i => by fin_cases i <;> simpa [show (1 : R) + 2 = 3 by norm_num] using hu3) (one_mul _) (one_mul _)
    (by simp [one_add_one_eq_two]) isUnit_one
  have c3 := kinDiff_eta_of_isUnit (R := R) (e := ![1, 2]) (lam := ![2, 1]) (μ := 2) (f := 3 * ratHalf R)
    (fun i => by fin_cases i <;> simp [show (1 : R) + 2 = 3 by norm_num, one_add_one_eq_two, hu2, hu3])
    (one_mul _) (mul_one _) (by simp; linear_combination 3 * hh) (hu3.mul (.of_mul_eq_one _ ((mul_comm _ _).trans hh)))
  funext s
  replace c1 := congrFun c1 s
  replace c2 := congrFun c2 s
  replace c3 := congrFun c3 s
  rw [kinDiff_apply (μ := 1) (one_mul _) (one_mul _)] at c1
  rw [kinDiff_apply (μ := 2) (one_mul _) (one_mul _)] at c2
  rw [kinDiff_apply (μ := 2) (one_mul _) (mul_one _)] at c3
  rw [kinDiff_apply h0 h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply] at c1 c2 c3 ⊢
  linear_combination (norm := module) (2 * e 0 - μ) • c1 + (μ - e 1) • c2 + (e 1 - e 0) • c3

end Free

omit [Algebra ℚ R] [Fintype m] in
/-- Multiples of a series. -/
private theorem crossFamily_smul (h : PowerSeries R) (σ : R) : crossFamily (σ • h) = σ • crossFamily h :=
  funext fun s => by
    rw [Pi.smul_apply, crossFamily, crossFamily, PowerSeries.subst_smul (FormalCalculus.hasSubst_crossRatio (R := R))]
    simp only [twoPairFamily, map_smul, smul_eq_mul, mul_smul]

section Sums

variable {M : Type*} [AddCommGroup M] [Module R M] {P : Matrix m m R} {κ : R} (hP : P * P = κ • P) (a t : R) (u v : M)
  (x y : m)
include hP

omit [Algebra ℚ R] in
/-- The product of `aP` and `u + tPv`. -/
private theorem sum_smul_left : ∑ z, (a * P x z) • ((1 : Matrix m m R) z y • u + (t * P z y) • v) =
    (a * P x y) • u + (a * t * κ * P x y) • v := by
  have h : ∑ z, P x z * P z y = κ * P x y := congrFun (congrFun hP x) y
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine congrArg (fun r : R => (a * P x y) • u + r • v) ?_
  rw [mul_assoc, ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

omit [Algebra ℚ R] in
/-- The product of `u + tPv` and `aP`. -/
private theorem sum_smul_right : ∑ z, (a * P z y) • ((1 : Matrix m m R) x z • u + (t * P x z) • v) =
    (a * P x y) • u + (a * t * κ * P x y) • v := by
  have h : ∑ z, P x z * P z y = κ * P x y := congrFun (congrFun hP x) y
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine congrArg (fun r : R => (a * P x y) • u + r • v) ?_
  rw [mul_assoc, ← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

end Sums

/-- **Two pairs of points and a constant matrix `P` with `P² = κP`**, for any number `κ`, also zero. Let
`e₀λ₀ = e₁λ₁ = μ`, let `1 + λ₀` and `1 + λ₁` be units, and let `W = a (x₀ - x₁)⁻² P` with `a = 2tμ` and
`2t(e₀ + e₁) = tκa`. With the cross ratio `η` the matrix of functions
`G = (x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} (1 + tηP)` satisfies `H_x G = G H_{x'}` for `H = e₀∂₀² + e₁∂₁² - W`. -/
theorem isMatrixPairSolution_linear {P : Matrix m m R} {κ : R} (hP : P * P = κ • P) {e lam : Fin 2 → R}
    {a t μ : R} (hl : ∀ i, IsUnit (1 + lam i)) (h0 : e 0 * lam 0 = μ) (h1 : e 1 * lam 1 = μ) (ha : 2 * (t * μ) = a)
    (hκ : 2 * (t * (e 0 + e 1)) = t * (κ * a)) :
    IsMatrixPairSolution e
      ((ConfigRing.invDiff0 (0 : Fin 2) 1 ^ 2 : ConfigRing 2 R) • a • P.map (algebraMap R (ConfigRing 2 R))) lam
      (crossMatrix 1 (t • PowerSeries.X) (P.map (algebraMap R _))) := by
  -- the matrix elements of the solution and of the potential
  have hG (x y : m) : pairFunction (fun s => crossMatrix 1 (t • PowerSeries.X) (P.map (algebraMap R _)) s x y) =
      (1 : Matrix m m R) x y • one₂ R + (t * P x y) • eta₂ R := by
    rw [one₂, eta₂, ← pairFunction_add_smul]
    refine congrArg pairFunction (funext fun s => ?_)
    rw [crossMatrix, crossFamily_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_comm _ (algebraMap R _ _), ← Algebra.smul_def, smul_smul, mul_comm (P x y), Matrix.one_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_smul, one_smul, zero_smul]
  have hW (x y : m) : ((ConfigRing.invDiff0 (0 : Fin 2) 1 ^ 2 : ConfigRing 2 R) •
      a • P.map (algebraMap R (ConfigRing 2 R))) x y = (a * P x y) • ConfigRing.invDiff0 (0 : Fin 2) 1 ^ 2 := by
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_smul_comm, mul_comm,
      ← Algebra.smul_def, smul_smul]
  refine funext fun x => funext fun y => ?_
  let G (x y : m) : PairFunction 2 R := (1 : Matrix m m R) x y • one₂ R + (t * P x y) • eta₂ R
  -- the potential, in both kinds of variables
  let U := mulUnprimed (R := R) (ConfigRing.invDiff0 (0 : Fin 2) 1 ^ 2)
  let U' := mulPrimed (R := R) (ConfigRing.invDiff0 (0 : Fin 2) 1 ^ 2)
  have h2 : ∑ z, (a * P x z) • U (G z y) = (a * P x y) • U (one₂ R) + (a * t * κ * P x y) • U (eta₂ R) :=
    (Finset.sum_congr rfl fun z _ => by rw [map_add, map_smul, map_smul]).trans (sum_smul_left hP a t _ _ x y)
  have h3 : ∑ z, (a * P z y) • U' (G x z) = (a * P x y) • U' (one₂ R) + (a * t * κ * P x y) • U' (eta₂ R) :=
    (Finset.sum_congr rfl fun z _ => by rw [map_add, map_smul, map_smul]).trans (sum_smul_right hP a t _ _ x y)
  -- the kinetic terms
  have h4 := kinDiff_add_smul e lam (one₂ R) (eta₂ R) ((1 : Matrix m m R) x y) (t * P x y)
  rw [kinDiff_one hl, kinDiff_eta h0 h1] at h4
  simp only [secondOrderLeft, secondOrderRight, hG, hW, mulUnprimed_smul, mulPrimed_smul]
  refine (congrArg (_ - ·) h2).trans (Eq.trans ?_ (congrArg (_ - ·) h3).symm)
  change _ - _ = _ • 0 + _ • (_ • (U _ - U' _) + _ • (U _ - U' _)) at h4
  linear_combination (norm := module) h4 + P x y • ha • (U (one₂ R) - U' (one₂ R)) +
    P x y • hκ • (U (eta₂ R) - U' (eta₂ R))

/-! ### Particles with spin -/

section Spins

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Algebra ℚ R] [Fintype m] [DecidableEq m] in
/-- For two particles a sum over the pairs has two terms. -/
private theorem sum_invDiff_sq_smul (M : Fin 2 → Fin 2 → Matrix m m (ConfigRing 2 R)) :
    ∑ i, ∑ j, (ConfigRing.invDiff0 i j ^ 2 : ConfigRing 2 R) • M i j =
      (ConfigRing.invDiff0 0 1 ^ 2 : ConfigRing 2 R) • (M 0 1 + M 1 0) := by
  simp only [Fin.sum_univ_two, ConfigRing.invDiff0_self, ConfigRing.invDiff0_swap 0 1, neg_sq, zero_pow two_ne_zero,
    zero_smul, zero_add, add_zero, smul_add]

/-- **Two pairs of the same kind, for even and odd matrix indices** with the parities `p`. Let both particles have the
mass `e` and the exponent `λ`, let `g = ε/e`, and let all numbers `1 + λ - k`, `k = 0, 1, 2, …`, be units. With the
cross ratio `η` the matrix of functions `G = (x'₀ - x₀)^{-1-λ} (x'₁ - x₁)^{-1-λ} (A(η) + B(η) P)`, where `P` is the
graded exchange of the two indices, satisfies `H_x G = G H_{x'}` for the spin Calogero Hamiltonian. Here
`A(η) = ₂F₁(g, -g; -λ; η)` and `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`. -/
theorem isMatrixPairSolution_superTwo_same (p : I → Parity) {e : Rˣ} {ε g lam : R} (hg : (e : R) * g = ε)
    (h0 : ∀ k : ℕ, IsUnit (1 + lam - k)) (k : Bool) : IsMatrixPairSolution (fun _ : Fin 2 => (e : R))
      (superTwoKindPotential p ε (kindCoupling (fun _ => e) ε fun _ => k) fun _ => k) (fun _ => lam)
        (crossMatrix (directSeries g lam) (exchangeSeries g lam) (superExchangeAt (ConfigRing 2 R) p 0 1)) := by
  have h := isMatrixPairSolution_involution (superExchangeAt_mul_self (E := R) p (show (0 : Fin 2) ≠ 1 by decide)) hg h0
  rw [superExchangeAt_map] at h
  rw [superTwoKindPotential_kindCoupling, sum_invDiff_sq_smul]
  simp only [ite_true, superExchangeAt_swap (E := ConfigRing 2 R) p (1 : Fin 2) 0]
  convert h using 2
  module

/-- **Two pairs of different kinds, for even and odd matrix indices.** Let `K₁` be the number of the even indices and
`K₂` the number of the odd ones. Let the particles have the masses `e₀, e₁` with `e₀ + e₁ + (K₁ - K₂)ε = 0` and
exponents `λ₀, λ₁` with `e₀λ₀ = e₁λ₁ = μ`, such that `1 + λ₀` and `1 + λ₁` are units, and let `fμ = ε`. With the cross
ratio `η` the matrix of functions `G = (x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} (1 - f η Pᵗ)`, where `Pᵗ` is the
contraction of the two indices with signs, satisfies `H_x G = G H_{x'}` for the spin Calogero Hamiltonian. This holds
also for `K₁ = K₂`, where `Pᵗ` is nilpotent. -/
theorem isMatrixPairSolution_superTwo_ne (p : I → Parity) {e : Fin 2 → Rˣ} {ε μ f : R} {lam : Fin 2 → R}
    (hl : ∀ i, IsUnit (1 + lam i)) (h0 : (e 0 : R) * lam 0 = μ) (h1 : (e 1 : R) * lam 1 = μ)
    (hK : (e 0 : R) + e 1 + sdim R p * ε = 0) (hf : f * μ = ε) {s : Fin 2 → Bool} (hs : s 0 ≠ s 1) :
    IsMatrixPairSolution (fun i => (e i : R)) (superTwoKindPotential p ε (kindCoupling e ε s) s) lam
      (crossMatrix 1 (-f • PowerSeries.X) (superContractionAt (ConfigRing 2 R) p (s 0) 0 1)) := by
  have hP := superContractionAt_mul_self (E := R) p (s 0) (show (0 : Fin 2) ≠ 1 by decide)
  rw [sdim_zsmul (R := R)] at hP
  have h := isMatrixPairSolution_linear (e := fun i => (e i : R)) (a := -2 * ε) (t := -f) (μ := μ) hP hl h0 h1
    (by linear_combination -2 * hf) (by linear_combination -2 * f * hK)
  have hs' : (!s 1) = s 0 := by revert hs; cases s 0 <;> cases s 1 <;> simp
  rw [superContractionAt_map] at h
  rw [superTwoKindPotential_kindCoupling, sum_invDiff_sq_smul]
  simp only [ite_eq_right hs, ite_eq_right hs.symm,
    superContractionAt_swap (E := ConfigRing 2 R) p (s 1) (show (1 : Fin 2) ≠ 0 by decide), hs']
  convert h using 2
  module

/-- **Two pairs of the same kind.** Let both particles have the mass `e` and the exponent `λ`, let `g = ε/e`, and let
all numbers `1 + λ - k`, `k = 0, 1, 2, …`, be units. With the cross ratio `η` the matrix of functions
`G = (x'₀ - x₀)^{-1-λ} (x'₁ - x₁)^{-1-λ} (A(η) + B(η) P)`, where `P` exchanges the two indices, satisfies
`H_x G = G H_{x'}` for the spin Calogero Hamiltonian. Here `A(η) = ₂F₁(g, -g; -λ; η)` and
`B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`. -/
theorem isMatrixPairSolution_two_same {e : Rˣ} {ε g lam : R} (hg : (e : R) * g = ε) (h0 : ∀ k : ℕ, IsUnit (1 + lam - k))
    (k : Bool) : IsMatrixPairSolution (fun _ : Fin 2 => (e : R))
      (twoKindPotential (I := I) ε (kindCoupling (fun _ => e) ε fun _ => k) fun _ => k) (fun _ => lam)
        (crossMatrix (directSeries g lam) (exchangeSeries g lam) (exchangeAt (ConfigRing 2 R) 0 1)) := by
  simpa only [superTwoKindPotential_even, superExchangeAt_even] using
    isMatrixPairSolution_superTwo_same (I := I) (fun _ => .even) hg h0 k

/-- **Two pairs of different kinds.** Let the particles have the masses `e₀, e₁` with `e₀ + e₁ + Kε = 0` and exponents
`λ₀, λ₁` with `e₀λ₀ = e₁λ₁ = μ`, such that `1 + λ₀` and `1 + λ₁` are units, and let `fμ = ε`. With the cross ratio `η`
the matrix of functions `G = (x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} (1 - f η Pᵗ)`, where `Pᵗ` is the partial transpose of
the exchange, satisfies `H_x G = G H_{x'}` for the spin Calogero Hamiltonian. -/
theorem isMatrixPairSolution_two_ne {e : Fin 2 → Rˣ} {ε μ f : R} {lam : Fin 2 → R}
    (hl : ∀ i, IsUnit (1 + lam i)) (h0 : (e 0 : R) * lam 0 = μ) (h1 : (e 1 : R) * lam 1 = μ)
    (hK : (e 0 : R) + e 1 + (Fintype.card I : R) * ε = 0) (hf : f * μ = ε) {s : Fin 2 → Bool} (hs : s 0 ≠ s 1) :
    IsMatrixPairSolution (fun i => (e i : R)) (twoKindPotential (I := I) ε (kindCoupling e ε s) s) lam
      (crossMatrix 1 (-f • PowerSeries.X) (contractionAt (ConfigRing 2 R) 0 1)) := by
  simpa only [superTwoKindPotential_even, superContractionAt_even] using
    isMatrixPairSolution_superTwo_ne (I := I) (fun _ => .even) hl h0 h1 (by simpa [sdim, sgn_even] using hK) hf hs

end Spins

end Matrices

end VertexAlgebraTools
