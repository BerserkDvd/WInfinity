module

public import VertexAlgebraTools.DifferentialOperators.CalogeroKernels
public import VertexAlgebraTools.DifferentialOperators.FirstOrderUniqueness

import VertexAlgebraTools.Algebra.SumsAndBinomials
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Kernels of matrices of operators

Let `A = ∑ₛ Jₛ(x) ∏ᵢ ∂ᵢ^{λᵢ-sᵢ}` be a matrix of pseudo-differential operators in `n` variables with exponents `λᵢ`. Up
to a constant its kernel is the matrix of functions of `n` pairs of points

`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}`,   `Jₛ = ∏ᵢ λᵢ(λᵢ-1)⋯(λᵢ-sᵢ+1) Kₛ`.

For matrices of size one see `VertexAlgebraTools.DifferentialOperators.CalogeroKernels`. An operator `H` in the
variables `x` acts on `G` from the left, on the rows. From the right it acts on the variables `x'` and on the columns: a
matrix of functions acts by multiplication with its value at `x'` from the right, and `∂ᵢ` acts as `-∂/∂x'ᵢ`.

**Theorem.** Let all numbers `1 + λᵢ - m`, `m = 0, 1, 2, …`, be units. Then `H A = A H` if and only if
`H_x G = G H_{x'}`, for

* `matrixCommutesWith_ofFam_iff`: the operators `H = ∑ᵢ eᵢ∂ᵢ² - W` with numbers `eᵢ` and any matrix `W` of functions,
  and
* `matrixCommutesWith_firstOrder_ofFam_iff`: the operators `H = ∑ᵢ Cᵢ∂ᵢ + V` with constant matrices `Cᵢ` and any matrix
  `V` of functions.

*Proof.* There are numbers `ρ(s)`, `s ∈ ℤⁿ`, with `ρ(s) = 1/[λ]ₛ` for `s ∈ ℕⁿ`, `[λ]ₛ = ∏ᵢ λᵢ(λᵢ-1)⋯(λᵢ-sᵢ+1)`, and
`(λᵢ - sᵢ) ρ(s + 1ᵢ) = ρ(s)` for all `s` (`exists_isKernelFactor`). The map `kernelOf` from operators to functions
multiplies the coefficient with the index `s` by `ρ(s)`. By the recursion it is compatible with the multiplication by
functions and with the composition with `∂ᵢ`, from the left and from the right (`kernelOf_ofCoeff_mul`,
`kernelOf_xi_mul`, `kernelOf_mul_tauVec`, `kernelOf_mul_xi`). So the kernel of the commutator `H A - A H` is
`H_x G - G H_{x'}`. The commutator contains no `∂ᵢ` to a power larger than `λᵢ + 1`, and the numbers `ρ(s)` with
`sᵢ ≥ -1` are units. Hence the commutator vanishes if its kernel does (`eq_zero_of_kernelOf_eq_zero`).

*Sources.* The description of pseudo-differential operators by their kernels is used in D. Gaiotto and M. Rapčák,
arXiv:2012.04118v1, Section 3.4, and in D. Gaiotto and K. Zeng, arXiv:2603.08783v2, (3.20) and (3.21). For functions
that satisfy an equation with two Hamiltonians see E. Langmann, arXiv:1003.0857v2, (5), and, for particles with spin and
a trigonometric potential, H. Awata, Y. Matsuo and T. Yamamoto, arXiv:hep-th/9512065v3, (21)–(24).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open PsiDS Calogero

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### The kernel of one operator -/

/-- **The factors of the kernels** for one variable. If all `1 + μ - m`, `m ∈ ℕ`, are units, there is a function `ρ` on
the integers with `ρ(m) = 1/(μ(μ-1)⋯(μ-m+1))` for `m ≥ 0`, `ρ(-1) = 1 + μ` and `(μ - m) ρ(m+1) = ρ(m)` for all `m`. -/
theorem exists_kernelFactor {μ : R} (h : ∀ m : ℕ, IsUnit (1 + μ - m)) : ∃ ρ : ℤ → R,
    (∀ m : ℕ, ρ m * descPoch μ m = 1) ∧ (∀ m : ℤ, (μ - m) * ρ (m + 1) = ρ m) ∧ IsUnit (ρ (-1)) := by
  have hu (m : ℕ) : IsUnit (descPoch μ m) := isUnit_descPoch h m
  let ρ (m : ℤ) : R := if 0 ≤ m then Ring.inverse (descPoch μ m.toNat) else descPoch (μ - m) (-m).toNat
  have h0 (m : ℕ) : ρ m = Ring.inverse (descPoch μ m) := by
    simp only [ρ, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  have h1 (m : ℕ) : ρ (-((m : ℤ) + 1)) = descPoch (μ + (m + 1)) (m + 1) := by
    simp only [ρ, show ¬(0 : ℤ) ≤ -((m : ℤ) + 1) by omega, ite_false, neg_neg]
    rw [show ((m : ℤ) + 1).toNat = m + 1 by omega]
    push_cast
    rw [sub_neg_eq_add]
  have h2 : ρ (-1) = 1 + μ := by
    have h3 := h1 0
    simp only [Nat.cast_zero, zero_add, descPoch_one] at h3
    rw [h3, add_comm]
  refine ⟨ρ, fun m => by rw [h0]; exact Ring.inverse_mul_cancel _ (hu m), fun m => ?_, ?_⟩
  · rcases lt_or_ge m 0 with hm | hm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k : ℤ) + 1) := ⟨(-m).toNat - 1, by omega⟩
      rw [h1, show -((k : ℤ) + 1) + 1 = -k by ring]
      cases k with
      | zero =>
        have h3 := h0 0
        rw [Nat.cast_zero, descPoch_zero, Ring.inverse_one] at h3
        rw [Nat.cast_zero, neg_zero, h3, zero_add, descPoch_one]
        push_cast
        ring
      | succ k =>
        have h3 := h1 k
        rw [← Nat.cast_succ] at h3
        rw [Nat.succ_eq_add_one] at h3
        rw [h3, descPoch_succ_left (μ + _) (k + 1)]
        push_cast
        rw [show μ + ((k : R) + 1 + 1) - 1 = μ + (k + 1) by ring]
        ring
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      have h3 : ρ ((k : ℤ) + 1) = Ring.inverse (descPoch μ (k + 1)) := by exact_mod_cast h0 (k + 1)
      have h4 := Ring.mul_inverse_cancel _ (hu (k + 1))
      have h5 := Ring.mul_inverse_cancel _ (hu k)
      rw [h3, h0]
      refine (hu k).mul_left_cancel ?_
      rw [h5, ← mul_assoc, Int.cast_natCast, ← descPoch_succ, h4]
  · rw [h2]; simpa using h 0

/-- **The factors of the kernels** for `n` variables: `ρ(s) = 1/[λ]ₛ` for `s ∈ ℕⁿ`, continued to `s ∈ ℤⁿ` by the
recursion `(λᵢ - sᵢ) ρ(s + 1ᵢ) = ρ(s)`. -/
structure IsKernelFactor (lam : Fin n → R) (ρ : (Fin n → ℤ) → R) : Prop where
  /-- The values at natural numbers. -/
  mul_multiDescPoch : ∀ s : Fin n → ℕ, ρ (fun i => (s i : ℤ)) * multiDescPoch lam s = 1
  /-- The recursion. -/
  add_single : ∀ (s : Fin n → ℤ) (i : Fin n), (lam i - s i) * ρ (s + Pi.single i 1) = ρ s
  /-- The factors with `sᵢ ≥ -1` are units. -/
  isUnit : ∀ s : Fin n → ℤ, (∀ i, -1 ≤ s i) → IsUnit (ρ s)

/-- If all numbers `1 + λᵢ - m`, `m ∈ ℕ`, are units, there are such factors. -/
theorem exists_isKernelFactor {lam : Fin n → R} (h : ∀ i (m : ℕ), IsUnit (1 + lam i - m)) :
    ∃ ρ, IsKernelFactor lam ρ := by
  choose ρ h1 h2 h3 using fun i => exists_kernelFactor (h i)
  refine ⟨fun s => ∏ i, ρ i (s i), fun s => ?_, fun s i => ?_, fun s hs => ?_⟩
  · rw [multiDescPoch, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => h1 i (s i)
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Pi.add_apply, Pi.single_eq_same, ← mul_assoc, h2, Finset.prod_congr rfl fun j hj => by
        rw [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]]
  · refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun i _ => ?_
    rcases (hs i).lt_or_eq with h4 | h4
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s i by omega)
      rw [hm]
      exact IsUnit.of_mul_eq_one _ (h1 i m)
    · rw [← h4]; exact h3 i

section Kernel

/-- **The kernel of an operator** `A = ∑ₛ Jₛ ∂^(-s)` with the exponents `λ`: the function of pairs of points with the
coefficients `ρ(s) Jₛ`, `s ∈ ℤⁿ`. -/
def kernelOf (ρ : (Fin n → ℤ) → R) : MultivarPsiDO n R →ₗ[R] PairFunction n R where
  toFun A s := ρ s • A.coeffMono (-s)
  map_add' A B := funext fun s => by rw [coeffMono_add, smul_add]; rfl
  map_smul' c A := funext fun s => by rw [Calogero.coeffMono_smul, smul_comm]; rfl

/-- The coefficients of the kernel. -/
theorem kernelOf_apply (ρ : (Fin n → ℤ) → R) (A : MultivarPsiDO n R) (s : Fin n → ℤ) :
    kernelOf ρ A s = ρ s • A.coeffMono (-s) := rfl

variable [Algebra ℚ R]

/-- The multiplication of an operator by a function from the left is the multiplication of the kernel by `f(x)`. -/
theorem kernelOf_ofCoeff_mul (ρ : (Fin n → ℤ) → R) (f : ConfigRing n R) (A : MultivarPsiDO n R) :
    kernelOf ρ (ofCoeff f * A) = mulUnprimed f (kernelOf ρ A) := funext fun s => by
  rw [kernelOf_apply, coeffMono_ofCoeff_mul]
  exact (mul_smul_comm (ρ s) f (A.coeffMono (-s))).symm

variable {lam : Fin n → R} {ρ : (Fin n → ℤ) → R} (hρ : IsKernelFactor lam ρ)
include hρ

/-- The composition with `∂ᵢ` from the left is the derivative of the kernel with respect to `xᵢ`. -/
theorem kernelOf_xi_mul (i : Fin n) (A : MultivarPsiDO n R) :
    kernelOf ρ (xi i * A) = derivUnprimed lam i (kernelOf ρ A) := funext fun s => by
  have h : (xi i * A).coeffMono (-s) = A.coeffMono (-s - Pi.single i 1) + ConfigRing.pderiv i (A.coeffMono (-s)) :=
    coeffMono_xi_mul i A (-s)
  have h1 : -(s + Pi.single i 1) = -s - Pi.single i 1 := by abel
  change ρ s • _ = ConfigRing.pderiv i (ρ s • A.coeffMono (-s)) -
    ((s i : R) - lam i) • ρ (s + Pi.single i 1) • A.coeffMono (-(s + Pi.single i 1))
  rw [h, h1, map_smul, smul_smul, show ((s i : R) - lam i) * ρ (s + Pi.single i 1) = -ρ s by
    rw [← hρ.add_single s i]; ring]
  module

/-- The composition with `∂ᵢ` from the right is minus the derivative of the kernel with respect to `x'ᵢ`. -/
theorem kernelOf_mul_xi (i : Fin n) (A : MultivarPsiDO n R) :
    kernelOf ρ (A * xi i) = -derivPrimed lam i (kernelOf ρ A) := funext fun s => by
  have h1 : -(s + Pi.single i 1) = -s - Pi.single i 1 := by abel
  change ρ s • _ = -(((s i : R) - lam i) • ρ (s + Pi.single i 1) • A.coeffMono (-(s + Pi.single i 1)))
  rw [xi, coeffMono_mul_xiPow, h1, smul_smul, show ((s i : R) - lam i) * ρ (s + Pi.single i 1) = -ρ s by
    rw [← hρ.add_single s i]; ring, neg_smul, neg_neg]

/-- The multiplication of `A ∂^λ` by a function from the right is the multiplication of the kernel by `f(x')`. -/
theorem kernelOf_mul_tauVec {A : MultivarPsiDO n R} (hA : NonPos A) (f : ConfigRing n R) :
    kernelOf ρ (A * tauVec lam (ofCoeff f)) = mulPrimed f (kernelOf ρ A) := funext fun s => by
  by_cases hs : ∀ i, 0 ≤ s i
  · obtain ⟨t, rfl⟩ : ∃ t : Fin n → ℕ, s = fun i => (t i : ℤ) :=
      ⟨fun i => (s i).toNat, funext fun i => (Int.toNat_of_nonneg (hs i)).symm⟩
    change ρ _ • coeffFam (A * tauVec lam (ofCoeff f)) t = _
    rw [coeffFam_mul_tauVec_ofCoeff hA, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : ∀ i, r i ≤ t i := mem_multiIdxLeCoord.mp hr
    have h1 : (fun i => (t i : ℤ) - r i) = fun i => ((t - r) i : ℤ) := funext fun i => by
      rw [Pi.sub_apply, Nat.cast_sub (hr' i)]
    have h2 : ρ (fun i => (t i : ℤ)) * multiGenChooseVec (fun i => lam i - t i + r i) r =
        (∏ i, invFact R (r i)) * ρ fun i => ((t - r) i : ℤ) := by
      have h3 := multiGenChooseVec_mul_multiDescPoch lam hr'
      have h4 := hρ.mul_multiDescPoch t
      have h5 := hρ.mul_multiDescPoch (t - r)
      linear_combination (ρ (fun i => (t i : ℤ)) * ρ fun i => ((t - r) i : ℤ)) * h3 -
        ρ (fun i => (t i : ℤ)) * multiGenChooseVec (fun i => lam i - t i + r i) r * h5 +
        (∏ i, invFact R (r i)) * (ρ fun i => ((t - r) i : ℤ)) * h4
    rw [h1, kernelOf_apply, smul_smul, h2, mul_smul_comm, smul_smul, mul_comm (coeffFam A (t - r))]
    rfl
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    rw [kernelOf_apply, NonPos.mul hA (NonPos.tauVec (nonPos_ofCoeff f) lam) (-s) i (by simpa using hi), smul_zero]
    refine (Finset.sum_eq_zero fun r _ => ?_).symm
    rw [kernelOf_apply, hA _ i (by simp only [Pi.neg_apply]; omega), smul_zero, mul_zero, smul_zero]

omit [Algebra ℚ R] in
/-- An operator is determined by its kernel, if it contains no `∂ᵢ` to a power larger than one. -/
theorem eq_zero_of_kernelOf_eq_zero {A : MultivarPsiDO n R} (hA : ∀ (β : Fin n → ℤ) (i : Fin n),
    1 < β i → A.coeffMono β = 0)
    (h : kernelOf ρ A = 0) : A = 0 := by
  refine ext_coeffMono fun β => ?_
  rw [coeffMono_zero]
  by_cases hβ : ∃ i, 1 < β i
  · obtain ⟨i, hi⟩ := hβ
    exact hA β i hi
  · push Not at hβ
    have h1 := congrFun h (-β)
    rw [kernelOf_apply, neg_neg] at h1
    exact (hρ.isUnit (-β) fun i => by have := hβ i; simp only [Pi.neg_apply]; omega).smul_eq_zero.mp h1

end Kernel

/-! ### Matrices -/

section Matrices

variable [Algebra ℚ R] {m : Type*} [Fintype m]

/-- The operator `H = ∑ᵢ eᵢ∂ᵢ² - W(x)` acts on the variables `x` and on the rows of a matrix `G(x, x')`: the matrix
`H_x G`. -/
def secondOrderLeft (e : Fin n → R) (W : Matrix m m (ConfigRing n R)) (lam : Fin n → R) (G : m → m → PairFunction n R)
    (x y : m) : PairFunction n R :=
  ∑ i, e i • (derivUnprimed lam i ^ 2) (G x y) - ∑ z, mulUnprimed (W x z) (G z y)

/-- The operator `H = ∑ᵢ eᵢ∂ᵢ² - W(x')` acts on the variables `x'` and on the columns of a matrix `G(x, x')` from the
right: the matrix `G H_{x'}`. -/
def secondOrderRight (e : Fin n → R) (W : Matrix m m (ConfigRing n R)) (lam : Fin n → R) (G : m → m → PairFunction n R)
    (x y : m) : PairFunction n R :=
  ∑ i, e i • (derivPrimed lam i ^ 2) (G x y) - ∑ z, mulPrimed (W z y) (G x z)

/-- **The equation `H_x G = G H_{x'}`** for the matrix of functions
`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑_{s ≥ 0} Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}` and the operator `H = ∑ᵢ eᵢ∂ᵢ² - W`. -/
def IsMatrixPairSolution (e : Fin n → R) (W : Matrix m m (ConfigRing n R)) (lam : Fin n → R)
    (K : (Fin n → ℕ) → Matrix m m (ConfigRing n R)) : Prop :=
  secondOrderLeft e W lam (fun x y => pairFunction fun s => K s x y) =
    secondOrderRight e W lam fun x y => pairFunction fun s => K s x y

variable {lam : Fin n → R} {ρ : (Fin n → ℤ) → R} (hρ : IsKernelFactor lam ρ)
include hρ

omit [Algebra ℚ R] [Fintype m] in
/-- The kernel of the operator with the coefficients `[λ]ₛ Kₛ` has the coefficients `Kₛ`. -/
theorem kernelOf_ofFam (K : (Fin n → ℕ) → ConfigRing n R) :
    kernelOf ρ (ofFam fun s => multiDescPoch lam s • K s) = pairFunction K := funext fun s => by
  by_cases hs : ∀ i, 0 ≤ s i
  · obtain ⟨t, rfl⟩ : ∃ t : Fin n → ℕ, s = fun i => (t i : ℤ) :=
      ⟨fun i => (s i).toNat, funext fun i => (Int.toNat_of_nonneg (hs i)).symm⟩
    rw [pairFunction_natCast]
    change ρ _ • coeffFam (ofFam fun s => multiDescPoch lam s • K s) t = _
    rw [coeffFam_ofFam, smul_smul, hρ.mul_multiDescPoch, one_smul]
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    rw [pairFunction_eq_zero K hi, kernelOf_apply, nonPos_ofFam _ (-s) i (by simpa using hi), smul_zero]

variable [DecidableEq m]

/-- The kernel of the commutator with `H = ∑ᵢ eᵢ∂ᵢ² - W`. -/
theorem kernelOf_commutator (e : Fin n → R) (W : Matrix m m (ConfigRing n R)) {A : Matrix m m (MultivarPsiDO n R)}
    (hA : ∀ x y, NonPos (A x y)) (x y : m) :
    kernelOf ρ ((matrixSecondOrder e W * A - A * (matrixSecondOrder e W).map (tauVec lam)) x y) =
      secondOrderLeft e W lam (fun x y => kernelOf ρ (A x y)) x y -
        secondOrderRight e W lam (fun x y => kernelOf ρ (A x y)) x y := by
  rw [matrixSecondOrder_commutator_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, pow_two, ← mul_assoc]
  simp only [mul_assoc (xi _) (xi _), map_sub, map_add, map_sum, map_smul, kernelOf_xi_mul hρ, kernelOf_mul_xi hρ,
    kernelOf_ofCoeff_mul, kernelOf_mul_tauVec hρ (hA _ _), map_neg, neg_neg]
  simp only [secondOrderLeft, secondOrderRight, pow_two, mul_apply_eq_comp]
  abel

omit hρ in
/-- The commutator contains no `∂ᵢ` to a power larger than one. -/
theorem coeffMono_commutator_eq_zero (e : Fin n → R) (W : Matrix m m (ConfigRing n R)) (lam : Fin n → R)
    {A : Matrix m m (MultivarPsiDO n R)} (hA : ∀ x y, NonPos (A x y)) (x y : m) {β : Fin n → ℤ} {i : Fin n}
    (hi : 1 < β i) :
    ((matrixSecondOrder e W * A - A * (matrixSecondOrder e W).map (tauVec lam)) x y).coeffMono β = 0 := by
  have h1 (j : Fin n) : (A x y).coeffMono (β - Pi.single j 1) = 0 := by
    refine hA x y _ i ?_
    by_cases h : i = j
    · subst h; rw [Pi.sub_apply, Pi.single_eq_same]; omega
    · rw [Pi.sub_apply, Pi.single_eq_of_ne h]; omega
  have h3 (z : m) : (ofCoeff (W x z) * A z y).coeffMono β = 0 := by
    rw [coeffMono_ofCoeff_mul, hA z y _ i (by omega), mul_zero]
  have h4 (z : m) : (A x z * tauVec lam (ofCoeff (W z y))).coeffMono β = 0 :=
    NonPos.mul (hA x z) (NonPos.tauVec (nonPos_ofCoeff _) lam) β i (by omega)
  rw [matrixSecondOrder_commutator_apply, coeffMono_add, coeffMono_sub, coeffMono_kinetic_commutator]
  simp only [coeffMono_sum, h1, hA x y β i (by omega), h3, h4, map_zero, mul_zero, add_zero, smul_zero, sub_zero,
    Finset.sum_const_zero]

omit hρ in
/-- **Kernels of matrices of operators.** Let all numbers `1 + λᵢ - m`, `m = 0, 1, 2, …`, be units. The matrix of
operators `∑ₛ [λ]ₛ Kₛ(x) ∏ᵢ ∂ᵢ^{λᵢ-sᵢ}` commutes with `H = ∑ᵢ eᵢ∂ᵢ² - W`, for numbers `eᵢ` and any matrix `W` of
functions, if and only if its kernel `G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑ₛ Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}` satisfies
`H_x G = G H_{x'}`. -/
theorem matrixCommutesWith_ofFam_iff (h0 : ∀ i (m : ℕ), IsUnit (1 + lam i - m)) {e : Fin n → R}
    {W : Matrix m m (ConfigRing n R)} {K : (Fin n → ℕ) → Matrix m m (ConfigRing n R)} :
    MatrixCommutesWith (matrixSecondOrder e W) lam (fun x y => ofFam fun s => multiDescPoch lam s • K s x y) ↔
      IsMatrixPairSolution e W lam K := by
  obtain ⟨ρ, hρ⟩ := exists_isKernelFactor h0
  let A : Matrix m m (MultivarPsiDO n R) := fun x y => ofFam fun s => multiDescPoch lam s • K s x y
  have hA (x y : m) : NonPos (A x y) := nonPos_ofFam _
  have hker (x y : m) := kernelOf_commutator hρ e W hA x y
  have hK : (fun x y => kernelOf ρ (A x y)) = fun x y => pairFunction fun s => K s x y :=
    funext fun x => funext fun y => kernelOf_ofFam hρ fun s => K s x y
  rw [hK] at hker
  change matrixSecondOrder e W * A = A * (matrixSecondOrder e W).map (tauVec lam) ↔ _
  rw [← sub_eq_zero]
  refine ⟨fun h => funext fun x => funext fun y => ?_, fun h => Matrix.ext fun x y => ?_⟩
  · have h1 := hker x y
    rw [h, Matrix.zero_apply, map_zero] at h1
    exact sub_eq_zero.mp h1.symm
  · refine eq_zero_of_kernelOf_eq_zero hρ (fun β i => coeffMono_commutator_eq_zero e W lam hA x y) ?_
    rw [hker, sub_eq_zero]
    exact congrFun (congrFun h x) y

/-! ### Operators of first order -/

/-- The operator `Q = ∑ᵢ Cᵢ∂ᵢ + V(x)` acts on the variables `x` and on the rows of a matrix `G(x, x')`: the matrix
`Q_x G`. -/
def firstOrderLeft (C : Fin n → Matrix m m R) (V : Matrix m m (ConfigRing n R)) (lam : Fin n → R)
    (G : m → m → PairFunction n R) (x y : m) : PairFunction n R :=
  ∑ i, ∑ z, C i x z • derivUnprimed lam i (G z y) + ∑ z, mulUnprimed (V x z) (G z y)

/-- The operator `Q = ∑ᵢ Cᵢ∂ᵢ + V(x')` acts on the variables `x'` and on the columns of a matrix `G(x, x')` from the
right: the matrix `G Q_{x'}`. The derivatives act from the right as `-∂/∂x'ᵢ`. -/
def firstOrderRight (C : Fin n → Matrix m m R) (V : Matrix m m (ConfigRing n R)) (lam : Fin n → R)
    (G : m → m → PairFunction n R) (x y : m) : PairFunction n R :=
  -∑ i, ∑ z, C i z y • derivPrimed lam i (G x z) + ∑ z, mulPrimed (V z y) (G x z)

/-- **The equation `Q_x G = G Q_{x'}`** for the matrix of functions
`G(x, x') = ∏ᵢ (x'ᵢ - xᵢ)^{-1-λᵢ} ∑_{s ≥ 0} Kₛ(x) ∏ᵢ (x'ᵢ - xᵢ)^{sᵢ}` and the operator `Q = ∑ᵢ Cᵢ∂ᵢ + V`. -/
def IsFirstOrderPairSolution (C : Fin n → Matrix m m R) (V : Matrix m m (ConfigRing n R)) (lam : Fin n → R)
    (K : (Fin n → ℕ) → Matrix m m (ConfigRing n R)) : Prop :=
  firstOrderLeft C V lam (fun x y => pairFunction fun s => K s x y) =
    firstOrderRight C V lam fun x y => pairFunction fun s => K s x y

omit hρ in
/-- The matrix elements of `Q A` for `Q = ∑ᵢ Cᵢ∂ᵢ + V`. -/
theorem matrixFirstOrder_mul_apply (C : Fin n → Matrix m m R) (V : Matrix m m (ConfigRing n R))
    (A : Matrix m m (MultivarPsiDO n R)) (x y : m) : (matrixFirstOrder C V * A) x y =
      (∑ i, ∑ z, C i x z • (xi i * A z y)) + ∑ z, ofCoeff (V x z) * A z y := by
  rw [matrixFirstOrder, Matrix.add_mul, Matrix.add_apply, Finset.sum_mul, Matrix.sum_apply, Matrix.mul_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_mul, Algebra.smul_def]

omit hρ in
/-- The matrix elements of `A ∂^λ Q ∂^(-λ)` for `Q = ∑ᵢ Cᵢ∂ᵢ + V`. -/
theorem mul_matrixFirstOrder_apply (C : Fin n → Matrix m m R) (V : Matrix m m (ConfigRing n R)) (lam : Fin n → R)
    (A : Matrix m m (MultivarPsiDO n R)) (x y : m) : (A * (matrixFirstOrder C V).map (tauVec lam)) x y =
      (∑ i, ∑ z, C i z y • (A x z * xi i)) + ∑ z, A x z * tauVec lam (ofCoeff (V z y)) := by
  rw [matrixFirstOrder_map, Matrix.mul_add, Matrix.add_apply, Finset.mul_sum, Matrix.sum_apply, Matrix.mul_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.map_apply, ← Algebra.smul_def, mul_smul_comm]

omit hρ in
/-- **Kernels and operators of first order.** Let all numbers `1 + λᵢ - m`, `m = 0, 1, 2, …`, be units. The matrix of
operators `∑ₛ [λ]ₛ Kₛ(x) ∏ᵢ ∂ᵢ^{λᵢ-sᵢ}` commutes with `Q = ∑ᵢ Cᵢ∂ᵢ + V`, for constant matrices `Cᵢ` and any matrix `V`
of functions, if and only if its kernel satisfies `Q_x G = G Q_{x'}`. -/
theorem matrixCommutesWith_firstOrder_ofFam_iff (h0 : ∀ i (m : ℕ), IsUnit (1 + lam i - m)) {C : Fin n → Matrix m m R}
    {V : Matrix m m (ConfigRing n R)} {K : (Fin n → ℕ) → Matrix m m (ConfigRing n R)} :
    MatrixCommutesWith (matrixFirstOrder C V) lam (fun x y => ofFam fun s => multiDescPoch lam s • K s x y) ↔
      IsFirstOrderPairSolution C V lam K := by
  obtain ⟨ρ, hρ⟩ := exists_isKernelFactor h0
  let A : Matrix m m (MultivarPsiDO n R) := fun x y => ofFam fun s => multiDescPoch lam s • K s x y
  have hA (x y : m) : NonPos (A x y) := nonPos_ofFam _
  let G (x y : m) : PairFunction n R := pairFunction fun s => K s x y
  have hK (x y : m) : kernelOf ρ (A x y) = G x y := kernelOf_ofFam hρ fun s => K s x y
  have hker (x y : m) : kernelOf ρ ((matrixFirstOrder C V * A - A * (matrixFirstOrder C V).map (tauVec lam)) x y) =
      firstOrderLeft C V lam G x y - firstOrderRight C V lam G x y := by
    rw [Matrix.sub_apply, matrixFirstOrder_mul_apply, mul_matrixFirstOrder_apply]
    simp only [map_sub, map_add, map_sum, map_smul, kernelOf_xi_mul hρ, kernelOf_mul_xi hρ, kernelOf_ofCoeff_mul,
      kernelOf_mul_tauVec hρ (hA _ _), hK, firstOrderLeft, firstOrderRight, smul_neg, Finset.sum_neg_distrib]
  change matrixFirstOrder C V * A = A * (matrixFirstOrder C V).map (tauVec lam) ↔ _
  rw [← sub_eq_zero]
  refine ⟨fun h => funext fun x => funext fun y => ?_, fun h => Matrix.ext fun x y => ?_⟩
  · have h1 := hker x y
    rw [h, Matrix.zero_apply, map_zero] at h1
    exact sub_eq_zero.mp h1.symm
  · refine eq_zero_of_kernelOf_eq_zero hρ (fun β i hi => ?_) ?_
    · have h1 (j : Fin n) (z z' : m) : (xi j * A z z').coeffMono β = 0 ∧ (A z z' * xi j).coeffMono β = 0 := by
        have h2 : 0 < (β - Pi.single j 1 : Fin n → ℤ) i := by
          by_cases h : i = j
          · subst h; rw [Pi.sub_apply, Pi.single_eq_same]; omega
          · rw [Pi.sub_apply, Pi.single_eq_of_ne h]; omega
        have h5 : (xi j * A z z').coeffMono β =
            (A z z').coeffMono (β - Pi.single j 1) + ConfigRing.pderiv j ((A z z').coeffMono β) :=
              coeffMono_xi_mul j _ β
        refine ⟨?_, (coeffMono_mul_xiPow _ β _).trans (hA z z' _ i h2)⟩
        rw [h5, hA z z' _ i h2, hA z z' _ i (by omega), map_zero, add_zero]
      have h3 (z : m) : (ofCoeff (V x z) * A z y).coeffMono β = 0 := by
        rw [coeffMono_ofCoeff_mul, hA z y _ i (by omega), mul_zero]
      have h4 (z : m) : (A x z * tauVec lam (ofCoeff (V z y))).coeffMono β = 0 :=
        NonPos.mul (hA x z) (NonPos.tauVec (nonPos_ofCoeff _) lam) β i (by omega)
      rw [Matrix.sub_apply, matrixFirstOrder_mul_apply, mul_matrixFirstOrder_apply]
      simp only [coeffMono_sub, coeffMono_add, coeffMono_sum, Calogero.coeffMono_smul, h1, h3, h4, smul_zero,
        Finset.sum_const_zero, add_zero, sub_zero]
    · rw [hker, sub_eq_zero]
      exact congrFun (congrFun h x) y

end Matrices

end VertexAlgebraTools
