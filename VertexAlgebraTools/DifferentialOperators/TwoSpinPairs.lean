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
file solves the equation `H_x G = G H_{x'}` for matrices of the form

`G = (x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} (A(η) + B(η) P)`   (`crossMatrix`),

where `H` is the spin Calogero Hamiltonian of `VertexAlgebraTools.DifferentialOperators.TwoKinds` for two particles and
`P` is a constant matrix that acts on the matrix indices of the two pairs. Let `K` be the number of matrix indices, `ε`
the parameter in `H`, and let all numbers `1 + λᵢ - m`, `m = 0, 1, 2, …`, be units.

* `isMatrixPairSolution_two_same`: for two particles of the same kind with the mass `e` and the exponent `λ` the matrix
  `P` is the exchange of the two indices, and with `g = ε/e`

  `A(η) = ₂F₁(g, -g; -λ; η)`,   `B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`.

* `isMatrixPairSolution_two_ne`: for two particles of different kinds with the masses `e₀`, `e₁`, where
  `e₀ + e₁ + Kε = 0`, and exponents with `e₀λ₀ = e₁λ₁ = μ`, the solution is `1 - (ε/μ) η Pᵗ`, where `Pᵗ` is the partial
  transpose of the exchange.
* `descPoch_mul_coeff_directSeries`, `descPoch_mul_coeff_exchangeSeries`: the coefficients of `A` and `B` in closed
  form.
* `crossMatrix_succ`, `crossMatrix_column`: the expansions in the differences `x'ᵢ - xᵢ`.

*Proof.* The exchange `P` satisfies `P² = 1`. On the images of the projections `(1 ± P)/2` the Hamiltonian is the scalar
one with the coupling constant `e(g² ± g)`, and `A ± B` is the hypergeometric solution of `isPairSolution_series`: the
series satisfy `ηA' = gB` and `η(1-η)B' = (1+λ)B - gηA`, and this gives the recursion for the coefficients of `A ± B`.
For different kinds `(Pᵗ)² = KPᵗ`, and on the image of the projection `Pᵗ/K` the solution is the linear function of
`isPairSolution_linear`. On the kernel there is no interaction.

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

/-! ### Two pairs of the same kind -/

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Matrices of functions of the cross ratio.** For two power series `A`, `B` and a matrix `P` with rows and columns
in `I²` these are the coefficients `Kₛ` of the matrix `A(η) + B(η) P`, as a function of the two pairs of points. -/
def crossMatrix (A B : PowerSeries R) (P : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) (s : Fin 2 → ℕ) :
    Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R) := crossFamily A s • 1 + crossFamily B s • P

/-- The projections `(1 ± P)/2` on the symmetric and the antisymmetric tensors. -/
private def exchangeProjection (R : Type*) [CommRing R] [Algebra ℚ R] (I : Type*) [Fintype I] [DecidableEq I] (b : Bool)
    :
    Matrix (Fin 2 → I) (Fin 2 → I) R := ratHalf R • (1 + (if b then (1 : R) else -1) • exchangeAt R 0 1)

private theorem exchangeProjection_mul (a b : Bool) : exchangeProjection R I a * exchangeProjection R I b =
    if a = b then exchangeProjection R I a else 0 := by
  have h := exchangeAt_mul_self (E := R) (I := I) (0 : Fin 2) 1
  have h2 : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  have key (σ τ : R) : (ratHalf R • (1 + σ • exchangeAt R (0 : Fin 2) 1) : Matrix (Fin 2 → I) (Fin 2 → I) R) *
      (ratHalf R • (1 + τ • exchangeAt R 0 1)) =
        (ratHalf R * ratHalf R) • ((1 + σ * τ) • 1 + (σ + τ) • exchangeAt R 0 1) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, Matrix.one_mul, Matrix.mul_one]
    module
  unfold exchangeProjection
  rw [key]
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.true_eq_false]
  · linear_combination (norm := module) (ratHalf R * h2) •
      (1 - exchangeAt R (0 : Fin 2) 1 : Matrix (Fin 2 → I) (Fin 2 → I) R)
  · module
  · module
  · linear_combination (norm := module) (ratHalf R * h2) •
      (1 + exchangeAt R (0 : Fin 2) 1 : Matrix (Fin 2 → I) (Fin 2 → I) R)

/-- A combination of the two projections in terms of the identity matrix and the exchange. -/
private theorem sum_exchangeProjection (A B : ConfigRing 2 R) (x y : Fin 2 → I) :
    ∑ b, exchangeProjection R I b x y • (A + (if b then (1 : R) else -1) • B) =
      (A • 1 + B • exchangeAt (ConfigRing 2 R) 0 1 : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) x y := by
  have h1 : (2 : R) * ratHalf R = 1 := two_mul_ratHalf
  have h2 : algebraMap R (ConfigRing 2 R) 2 * algebraMap R (ConfigRing 2 R) (ratHalf R) = 1 := by
    rw [← map_mul, h1, map_one]
  rw [map_ofNat] at h2
  have h3 (b : Bool) : exchangeProjection R I b x y = ratHalf R * ((if x = y then 1 else 0) +
      (if b then (1 : R) else -1) * if y = x ∘ Equiv.swap 0 1 then 1 else 0) := by
    rw [exchangeProjection, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]; rfl
  have h4 : (A • 1 + B • exchangeAt (ConfigRing 2 R) 0 1 : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) x y =
      A * (if x = y then 1 else 0) + B * if y = x ∘ Equiv.swap 0 1 then 1 else 0 := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply]; rfl
  rw [h4]
  simp only [h3, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Algebra.smul_def, map_mul, map_add, map_neg,
    map_one, apply_ite (algebraMap R (ConfigRing 2 R)), map_zero]
  linear_combination ((if x = y then (1 : ConfigRing 2 R) else 0) * A +
    (if y = x ∘ Equiv.swap 0 1 then (1 : ConfigRing 2 R) else 0) * B) * h2

omit [Algebra ℚ R] in
/-- `crossFamily` is additive. -/
private theorem crossFamily_add_smul (h h' : PowerSeries R) (σ : R) (s : Fin 2 → ℕ) :
    crossFamily (h + σ • h') s = crossFamily h s + σ • crossFamily h' s := by
  have hS := FormalCalculus.hasSubst_crossRatio (R := R)
  rw [crossFamily, crossFamily, crossFamily, PowerSeries.subst_add hS, PowerSeries.subst_smul hS]
  simp only [twoPairFamily, map_add, map_smul, add_smul, smul_eq_mul, mul_smul]

omit [Algebra ℚ R] [Fintype I] in
/-- The matrix `A(η) + B(η) P` is normalized if `A(0) = 1` and `B(0) = 0`, for a constant matrix `P`. -/
theorem isNormalizedPairMatrix_crossMatrix {A B : PowerSeries R} (hA : A.coeff 0 = 1) (hB : B.coeff 0 = 0)
    {P : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)} (hP : ∀ x y, ∃ r : R, P x y = algebraMap R _ r) :
    IsNormalizedPairMatrix (crossMatrix A B P) := by
  have h1 := isNormalizedPair_crossFamily hA
  have h2 : IsNormalizedPair (crossFamily (1 + (1 : R) • B)) := isNormalizedPair_crossFamily (by
    rw [map_add, map_smul, hB, smul_zero, add_zero, PowerSeries.coeff_zero_one])
  have h3 : IsNormalizedPair (crossFamily (1 : PowerSeries R)) :=
    isNormalizedPair_crossFamily PowerSeries.coeff_zero_one
  have h4 (s : Fin 2 → ℕ) : crossFamily B s = crossFamily (1 + (1 : R) • B) s - crossFamily 1 s := by
    rw [crossFamily_add_smul, one_smul, add_sub_cancel_left]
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

omit [Algebra ℚ R] [Fintype I] in
/-- **The coefficients of the matrix `A(η) + B(η) P`** in the expansion in both differences `x'ᵢ - xᵢ`. -/
theorem crossMatrix_succ (A B : PowerSeries R) (P : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) (p q : ℕ) :
    crossMatrix A B P ![p + 1, q + 1] = (ConfigRing.invDiff0 0 1 ^ (p + q + 2) : ConfigRing 2 R) •
      ∑ m ∈ Finset.range (p + 1), ((-1) ^ (p - m) * (q.choose m * (p - m + q).choose q) : R) •
        (A.coeff (m + 1) • 1 + B.coeff (m + 1) • P) := by
  rw [crossMatrix, crossFamily_succ, crossFamily_succ]
  simp only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, smul_assoc]
  rw [smul_comm (_ : ConfigRing 2 R) (_ : R), smul_comm (_ : ConfigRing 2 R) (_ : R)]

omit [Algebra ℚ R] [Fintype I] in
/-- **The expansion of the matrix `A(η) + B(η) P` in the difference `x'₁ - x₁`** of the second pair. The matrix elements
of the coefficients of `(x'₁ - x₁)^{q+1}` are rational functions of `x₀, x'₀, x₁`. Here they are power series in the
variable `x'₀ - x₀`, and the equation is multiplied by `(x'₀ - x₁)^{q+1}`. -/
theorem crossMatrix_column (A B : PowerSeries R) (P : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) (q : ℕ)
    (x y : Fin 2 → I) : (PowerSeries.C (ConfigRing.z 0 - ConfigRing.z 1) + PowerSeries.X) ^ (q + 1) *
        PowerSeries.mk (fun p => crossMatrix A B P ![p, q + 1] x y) =
      ∑ m ∈ Finset.range (q + 1), PowerSeries.C ((q.choose m : R) • ConfigRing.invDiff0 0 1 ^ (m + 1) *
        (A.coeff (m + 1) • 1 + B.coeff (m + 1) • P : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) x y) *
          PowerSeries.X ^ (m + 1) := by
  let d : ConfigRing 2 R := (1 : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) x y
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
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add]
  refine congrArg (fun f => PowerSeries.C f * _) ?_
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  change _ = _ * (A.coeff (m + 1) • d + _)
  simp only [Algebra.smul_def, map_mul]
  ring

/-- **Two pairs of the same kind.** Let both particles have the mass `e` and the exponent `λ`, let `g = ε/e`, and let
all numbers `1 + λ - m`, `m = 0, 1, 2, …`, be units. With the cross ratio `η` the matrix of functions
`G = (x'₀ - x₀)^{-1-λ} (x'₁ - x₁)^{-1-λ} (A(η) + B(η) P)`, where `P` exchanges the two indices, satisfies
`H_x G = G H_{x'}` for the spin Calogero Hamiltonian. Here `A(η) = ₂F₁(g, -g; -λ; η)` and
`B(η) = (g/λ) η ₂F₁(1+g, 1-g; 1-λ; η)`. -/
theorem isMatrixPairSolution_two_same {e : Rˣ} {ε g lam : R} (hg : (e : R) * g = ε) (h0 : ∀ m : ℕ, IsUnit (1 + lam - m))
    (k : Bool) : IsMatrixPairSolution (fun _ : Fin 2 => (e : R))
      (twoKindPotential (I := I) ε (kindCoupling (fun _ => e) ε fun _ => k) fun _ => k) (fun _ => lam)
        (crossMatrix (directSeries g lam) (exchangeSeries g lam) (exchangeAt (ConfigRing 2 R) 0 1)) := by
  let σ (b : Bool) : R := if b then 1 else -1
  have hσ (b : Bool) : σ b * σ b = 1 := by cases b <;> simp [σ]
  have hk (b : Bool) : IsPairSolution (fun _ : Fin 2 => (e : R)) (fun _ _ => (e⁻¹ : Rˣ) * ε ^ 2 + σ b * ε)
      (fun _ => lam) (crossFamily (directSeries g lam + σ b • exchangeSeries g lam)) := by
    refine isPairSolution_series (β := -(g * σ b)) (by simpa using h0 0) ?_ ?_ fun m => ?_
    · have h1 : ((e⁻¹ : Rˣ) : R) * e = 1 := Units.inv_mul e
      rw [← hg]
      linear_combination (2 * e * g ^ 2) * h1 - 2 * e * g ^ 2 * hσ b
    · rw [map_add, map_smul, coeff_zero_directSeries, coeff_zero_exchangeSeries, smul_zero, add_zero]
    · rw [coeff_succ_add_smul h0 (hσ b)]; ring
  have h := isMatrixPairSolution_of_projections hk (exchangeProjection_mul (R := R) (I := I))
  have hK : (fun (s : Fin 2 → ℕ) x y => ∑ b, exchangeProjection R I b x y •
      crossFamily (directSeries g lam + σ b • exchangeSeries g lam) s) =
        crossMatrix (directSeries g lam) (exchangeSeries g lam) (exchangeAt (ConfigRing 2 R) 0 1) :=
    funext fun s => Matrix.ext fun x y => by
      simp only [crossFamily_add_smul]
      exact sum_exchangeProjection _ _ x y
  have hW : (fun x y => ∑ b, exchangeProjection R I b x y • potential fun _ _ : Fin 2 => (e⁻¹ : Rˣ) * ε ^ 2 + σ b * ε) =
      twoKindPotential (I := I) ε (kindCoupling (fun _ => e) ε fun _ => k) fun _ => k := by
    let Q : ConfigRing 2 R := ∑ i, ∑ j, ConfigRing.invDiff0 i j ^ 2
    have h1 (b : Bool) : potential (fun _ _ : Fin 2 => ((e⁻¹ : Rˣ) : R) * ε ^ 2 + σ b * ε) =
        (((e⁻¹ : Rˣ) : R) * ε ^ 2) • Q + σ b • ε • Q := by
      simp only [potential, Q, Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
    refine Matrix.ext fun x y => ?_
    simp only [h1]
    refine (sum_exchangeProjection _ _ x y).trans (congrFun (congrFun ?_ x) y)
    rw [twoKindPotential_kindCoupling]
    simp only [ite_true, Fin.sum_univ_two, Q, ConfigRing.invDiff0_self,
      exchangeAt_swap (E := ConfigRing 2 R) (1 : Fin 2) 0, zero_pow two_ne_zero, zero_smul, smul_zero, zero_add,
        add_zero, smul_add, add_smul, smul_assoc,
      smul_comm (_ : ConfigRing 2 R) (_ : R)]
    abel
  rw [hK, hW] at h
  exact h

/-! ### Two pairs of different kinds -/

omit [Algebra ℚ R] in
/-- The linear function `1 + fη` of the cross ratio. -/
private theorem crossFamily_linear (f : R) : crossFamily (1 + f • PowerSeries.X : PowerSeries R) =
    twoPairFamily (1 + MvPowerSeries.C f * FormalCalculus.crossRatio R) := by
  have hS := FormalCalculus.hasSubst_crossRatio (R := R)
  rw [crossFamily, PowerSeries.subst_add hS, PowerSeries.subst_smul hS, PowerSeries.subst_X hS,
    ← PowerSeries.coe_substAlgHom hS, map_one, MvPowerSeries.smul_eq_C_mul]

/-- Without interaction the function `1` is a solution. -/
private theorem isPairSolution_crossFamily_one {e lam : Fin 2 → R} (hl : ∀ i, IsUnit (1 + lam i)) :
    IsPairSolution e (fun _ _ => 0) lam (crossFamily 1) := by
  classical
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

/-- The projection `Pᵗ/K` and its complement, where `K` is the number of indices. -/
private def contractionProjection (R : Type*) [CommRing R] [Algebra ℚ R] (I : Type*) [Fintype I] [DecidableEq I]
    (b : Bool) : Matrix (Fin 2 → I) (Fin 2 → I) R :=
  if b then ratInv R (Fintype.card I) • contractionAt R 0 1 else 1 - ratInv R (Fintype.card I) • contractionAt R 0 1

private theorem contractionProjection_mul [Nonempty I] (a b : Bool) :
    contractionProjection R I a * contractionProjection R I b = if a = b then contractionProjection R I a else 0 := by
  have h := contractionAt_mul_self (E := R) (I := I) (show (0 : Fin 2) ≠ 1 by decide)
  have h1 : (Fintype.card I : R) * ratInv R (Fintype.card I) = 1 := mul_ratInv R Fintype.card_pos
  let Q : Matrix (Fin 2 → I) (Fin 2 → I) R := ratInv R (Fintype.card I) • contractionAt R 0 1
  have hQ : Q * Q = Q := by
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul]
    rw [mul_comm (ratInv R _) (Fintype.card I : R), h1, mul_one]
  have hb (b : Bool) : contractionProjection R I b = if b then Q else 1 - Q := rfl
  simp only [hb]
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, Bool.true_eq_false, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hQ, sub_self, sub_zero]

/-- A combination of the two projections in terms of the identity matrix and the partial transpose of the exchange. -/
private theorem sum_contractionProjection [Nonempty I] (A B : ConfigRing 2 R) (x y : Fin 2 → I) :
    ∑ b, contractionProjection R I b x y • (A + (if b then (Fintype.card I : R) else 0) • B) =
      (A • 1 + B • contractionAt (ConfigRing 2 R) 0 1 : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) x y := by
  have h2 : (Fintype.card I : R) * ratInv R (Fintype.card I) = 1 := mul_ratInv R Fintype.card_pos
  have h4 : algebraMap R (ConfigRing 2 R) (Fintype.card I) *
      algebraMap R (ConfigRing 2 R) (ratInv R (Fintype.card I)) = 1 := by rw [← map_mul, h2, map_one]
  let q : R := contractionAt R (0 : Fin 2) 1 x y
  have h5 (b : Bool) : contractionProjection R I b x y = if b then ratInv R (Fintype.card I) * q else
      (if x = y then 1 else 0) - ratInv R (Fintype.card I) * q := by
    cases b <;> simp only [contractionProjection, Bool.false_eq_true, ite_false, ite_true, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, q]
  have h6 : contractionAt (ConfigRing 2 R) (0 : Fin 2) 1 x y = algebraMap R (ConfigRing 2 R) q := by
    simp only [q, contractionAt]
    split_ifs <;> simp
  have h7 : (A • 1 + B • contractionAt (ConfigRing 2 R) 0 1 : Matrix (Fin 2 → I) (Fin 2 → I) (ConfigRing 2 R)) x y =
      A * (if x = y then 1 else 0) + B * algebraMap R (ConfigRing 2 R) q := by
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, h6]; rfl
  rw [h7]
  simp only [h5, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Algebra.smul_def, map_mul, map_sub, map_one,
    apply_ite (algebraMap R (ConfigRing 2 R)), map_zero]
  linear_combination (algebraMap R (ConfigRing 2 R) q * B) * h4

/-- **Two pairs of different kinds.** Let the particles have the masses `e₀, e₁` with `e₀ + e₁ + Kε = 0` and exponents
`λ₀, λ₁` with `e₀λ₀ = e₁λ₁ = μ`, such that `1 + λ₀` and `1 + λ₁` are units, and let `fμ = ε`. With the cross ratio `η`
the matrix of functions `G = (x'₀ - x₀)^{-1-λ₀} (x'₁ - x₁)^{-1-λ₁} (1 - f η Pᵗ)`, where `Pᵗ` is the partial transpose of
the exchange, satisfies `H_x G = G H_{x'}` for the spin Calogero Hamiltonian. -/
theorem isMatrixPairSolution_two_ne [Nonempty I] {e : Fin 2 → Rˣ} {ε μ f : R} {lam : Fin 2 → R}
    (hl : ∀ i, IsUnit (1 + lam i)) (h0 : (e 0 : R) * lam 0 = μ) (h1 : (e 1 : R) * lam 1 = μ)
    (hK : (e 0 : R) + e 1 + (Fintype.card I : R) * ε = 0) (hf : f * μ = ε) {s : Fin 2 → Bool} (hs : s 0 ≠ s 1) :
    IsMatrixPairSolution (fun i => (e i : R)) (twoKindPotential (I := I) ε (kindCoupling e ε s) s) lam
      (crossMatrix 1 (-f • PowerSeries.X) (contractionAt (ConfigRing 2 R) 0 1)) := by
  let K : R := Fintype.card I
  have hk (b : Bool) : IsPairSolution (fun i => (e i : R)) (fun _ _ => (if b then K else 0) * -ε) lam
      (crossFamily (1 + (if b then K else 0) • (-f • PowerSeries.X))) := by
    cases b
    · simp only [Bool.false_eq_true, ite_false, zero_smul, zero_mul, add_zero]
      exact isPairSolution_crossFamily_one hl
    · simp only [ite_true, smul_smul]
      rw [crossFamily_linear]
      refine isPairSolution_linear hl h0 h1 ?_ ?_
      · linear_combination -2 * hK
      · linear_combination -K * hf - hK
  have h := isMatrixPairSolution_of_projections hk (contractionProjection_mul (R := R) (I := I))
  have hK' : (fun (r : Fin 2 → ℕ) x y => ∑ b, contractionProjection R I b x y •
      crossFamily (1 + (if b then K else 0) • (-f • PowerSeries.X)) r) =
        crossMatrix 1 (-f • PowerSeries.X) (contractionAt (ConfigRing 2 R) 0 1) :=
    funext fun r => Matrix.ext fun x y => by
      simp only [crossFamily_add_smul]
      exact sum_contractionProjection _ _ x y
  have hW : (fun x y => ∑ b, contractionProjection R I b x y •
      potential fun _ _ : Fin 2 => (if b then K else 0) * -ε) = twoKindPotential (I := I) ε (kindCoupling e ε s) s := by
    let Q : ConfigRing 2 R := ∑ i, ∑ j, ConfigRing.invDiff0 i j ^ 2
    have h2 (b : Bool) : potential (fun _ _ : Fin 2 => (if b then K else 0) * -ε) =
        0 + (if b then K else 0) • -ε • Q := by
      simp only [potential, Q, Finset.smul_sum, smul_smul, zero_add]
    refine Matrix.ext fun x y => ?_
    simp only [h2]
    refine (sum_contractionProjection _ _ x y).trans (congrFun (congrFun ?_ x) y)
    rw [twoKindPotential_kindCoupling]
    simp only [Fin.sum_univ_two, Q, ConfigRing.invDiff0_self, contractionAt_swap (E := ConfigRing 2 R) (1 : Fin 2) 0,
      ite_eq_right hs, ite_eq_right hs.symm, zero_pow two_ne_zero, zero_smul, zero_add, add_zero, smul_add, add_smul,
      smul_assoc, neg_smul, smul_neg, smul_comm (_ : ConfigRing 2 R) (_ : R)]
    rfl
  rw [hK', hW] at h
  exact h

end Matrices

end VertexAlgebraTools
