module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import W1Infinity.Yangian.Raised
public import W1Infinity.Yangian.EigenvalueSeries

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The function `φ(u - h)` and the eigenvalues of `ψ(u)`

Let `φ(u) = ∏ᵢ (u + εᵢ)/(u - εᵢ)`, `i = 1, 2, 3`. The eigenvalues `χ_n` of the operators `ψ_n` of the affine Yangian of
`gl₁` on a joint eigenvector have the generating function `χ(u) = 1 + σ₃ ∑_n χ_n u^{-n-1}` (`psiSeries`). In the modules
of this directory a state is described by a configuration of boxes, and a box of weight `h` contributes the factor
`φ(u - h)` to `χ(u)`. All functions of `u` are written as power series in `y = u⁻¹`.

**Series.**

* `boxSeries ε₁ ε₂ h` is the series of `φ(u - h)`, and `vacSeq ψ` is the sequence of the function `(u + σ₃ψ)/u`.
* For a multiset `Λ` of weights, `boxPsi ε₁ ε₂ χ Λ` is the sequence of the function `χ(u) ∏_{h ∈ Λ} φ(u - h)`
  (`psiSeries_boxPsi`), if `σ₃ ≠ 0`. This is assumed in all statements about `boxPsi` in this file.
* `boxPsi_singleton`: the equation `χ'(u) = χ(u) φ(u - h)` as a recursion for `χ'`.
* `boxPsi_low`: the boxes do not change the eigenvalues of `ψ₀` and `ψ₁`, and the eigenvalue of `ψ₂ = 2L₀` grows by two
  with every box.
* `boxPsi_injective`: if `σ₃ ≠ 0` and the characteristic is zero, then the sequence `boxPsi ε₁ ε₂ χ Λ` determines `Λ`.
* `mulSeq_comm`, `mulSeq_injective`, `mulSeq_injective_left`, `shiftSeq_injective`: the product of two functions does
  not depend on their order, one factor and the product determine the other factor, and the function with the shifted
  variable `u - c` determines the function.
* `shiftSeq_boxPsi`, `mulSeq_boxPsi`, `mulSeq_vacSeq`: the shift `u ↦ u - c` and products of functions of boxes.

**Operators.** Let the field have characteristic zero, and let the operators `e_j`, `f_j`, `ψ_j` satisfy the relations
of the affine Yangian (`Relations`). For a polynomial `p` let `E(p) = ∑ⱼ pⱼ e_j` (`polyOp`).

* `Relations.psi_polyOp_E`: let `x` be a joint eigenvector of the `ψ_n` with the function `χ(u)`. If
  `E((X - h)p)x = 0`, then `ψ(u)` acts on `E(p)x` by `χ(u) φ(u - h)`.

The proofs. The numerator and the denominator of `φ(u - h)` are `D³ + σ₂y²D ± σ₃y³`, where `D = 1 - hy`. So the equation
`χ'(u) = χ(u) φ(u - h)` is a recursion that expresses `χ'_{i+3}` by `χ'_i`, `χ'_{i+1}`, `χ'_{i+2}` and the `χ_n`. The
relation `[ψ₃, e_j] = 6e_{j+1} + σ₃(ψ₀e_j + e_jψ₀)` gives `6E(Xp)x = (ψ₃ - χ₃ - 2σ₃χ₀)E(p)x`. If `E((X - h)p)x = 0`, it
follows that `E(Xᵏp)x = hᵏE(p)x` for all `k`. Then the relation of the affine Yangian between `ψ_i, …, ψ_{i+3}` and
`e_j, …, e_{j+3}`, summed over the coefficients of `p` and applied to `x`, is the same recursion for the vectors
`ψ_iE(p)x`.

Injectivity: `∏_{h ∈ Λ} φ(u - h) = ∏_{h ∈ Λ'} φ(u - h)` is an equation between two products of linear factors. In the
group ring `ℤ[K]` it says `([Λ] - [Λ']) ∑ᵢ ([-εᵢ] - [εᵢ]) = 0`, where `[Λ] = ∑_{h ∈ Λ} [h]`. The group `K` is a vector
space over `ℚ`, so `ℤ[K]` has no zero divisors. The second factor is not zero, because `ε₁` is none of the numbers
`-ε₁`, `-ε₂`, `-ε₃`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

/-! ### Products of linear factors -/

section Products

open Polynomial

variable {K : Type*} [Field K]

/-- The power series `yᴺ f(1/y)`, for a polynomial `f` of degree at most `N`. -/
def reflectSeries (N : ℕ) : K[X] →+ PowerSeries K where
  toFun f := (f.reflect N : K[X])
  map_zero' := by simp
  map_add' f g := by simp [reflect_add]

/-- `yᴺ f(1/y)` is the polynomial with the coefficients of `f` in the opposite order. -/
theorem reflectSeries_apply (N : ℕ) (f : K[X]) : reflectSeries N f = (f.reflect N : K[X]) := rfl

/-- `yᴺ f(1/y)` determines `f`. -/
theorem reflectSeries_injective (N : ℕ) : Function.Injective (reflectSeries (K := K) N) := fun f g h => by
  have h1 : f.reflect N = g.reflect N := coe_injective K h
  rw [← reflect_reflect (N := N) (p := f), h1, reflect_reflect]

/-- The map `f ↦ yᴺ f(1/y)` is linear. -/
theorem reflectSeries_C_mul (N : ℕ) (a : K) (f : K[X]) :
    reflectSeries N (C a * f) = PowerSeries.C a * reflectSeries N f := by
  simp [reflectSeries_apply, reflect_C_mul]

/-- `yᴺ ∏_{a ∈ A} (1/y - a) = ∏_{a ∈ A} (1 - ay)` for a multiset `A` with `N` elements. -/
theorem reflectSeries_prod (A : Multiset K) : reflectSeries (Multiset.card A) (A.map fun a => X - C a).prod =
    (A.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [reflectSeries_apply]
  | cons a A ih =>
    have h1 : (X - C a).natDegree ≤ 1 := natDegree_X_sub_C_le a
    have h2 := (natDegree_multiset_prod_X_sub_C_eq_card A).le
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ← ih, Multiset.card_cons,
      add_comm]
    simp [reflectSeries_apply, reflect_mul _ _ h1 h2, reflect_sub, reflect_C]

/-- Two multisets with the same number of elements and the same product `∏ₐ (1 - ay)` are equal. -/
theorem eq_of_prod_one_sub_eq {A B : Multiset K} (hc : Multiset.card A = Multiset.card B)
    (h : (A.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod =
      (B.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod) : A = B := by
  rw [← reflectSeries_prod, ← reflectSeries_prod, hc] at h
  rw [← roots_multiset_prod_X_sub_C A, reflectSeries_injective _ h, roots_multiset_prod_X_sub_C]

/-- `∏_{a ∈ A} (1 - ay) · ∏_{a ∈ A} 1/(1 - ay) = 1`. -/
theorem prod_one_sub_mul_prod_invOneSub (A : Multiset K) :
    (A.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod * (A.map invOneSub).prod = 1 := by
  simp [← Multiset.prod_map_mul, one_sub_mul_invOneSub]

end Products

/-! ### The series of a box -/

section Series

open PowerSeries (C X coeff)

variable {R : Type*} [CommRing R]

/-- The function `φ(u - h)`, where `φ(u) = ∏ᵢ (u + εᵢ)/(u - εᵢ)`, as a power series in `y = u⁻¹`. -/
def boxSeries (ε₁ ε₂ h : R) : PowerSeries R :=
  (1 - C (h - ε₁) * X) * (1 - C (h - ε₂) * X) * (1 - C (h - eps₃ ε₁ ε₂) * X) *
    (invOneSub (h + ε₁) * invOneSub (h + ε₂) * invOneSub (h + eps₃ ε₁ ε₂))

/-- The eigenvalues of the `ψ_n` on the vacuum of level `ψ`: `ψ(u) = (u + σ₃ψ)/u`. -/
def vacSeq (ψ : R) (n : ℕ) : R := if n = 0 then ψ else 0

/-- The coefficient of `u^{-n-1}` in `χ(u)` is `σχ_n`. -/
theorem coeff_succ_psiSeries (σ : R) (χ : ℕ → R) (n : ℕ) : coeff (n + 1) (psiSeries σ χ) = σ * χ n := by
  rw [psiSeries, map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- The constant term of `χ(u)` is `1`. -/
theorem constantCoeff_psiSeries (σ : R) (χ : ℕ → R) : PowerSeries.constantCoeff (psiSeries σ χ) = 1 := by
  simp [psiSeries]

/-- The function of the vacuum is `(u + σψ)/u = 1 + σψy`. -/
theorem psiSeries_vacSeq (σ ψ : R) : psiSeries σ (vacSeq ψ) = 1 + C (σ * ψ) * X := by
  have h : PowerSeries.mk (vacSeq ψ) = C ψ := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_C, vacSeq]
  rw [psiSeries, h, map_mul]
  ring

/-- `φ(u - h) = (D³ + σ₂y²D + σ₃y³)/(D³ + σ₂y²D - σ₃y³)`, where `D = 1 - hy`. -/
theorem boxSeries_mul (ε₁ ε₂ h : R) : boxSeries ε₁ ε₂ h *
    ((1 - C h * X) ^ 3 + C (sigma₂ ε₁ ε₂) * X ^ 2 * (1 - C h * X) - C (sigma₃ ε₁ ε₂) * X ^ 3) =
      (1 - C h * X) ^ 3 + C (sigma₂ ε₁ ε₂) * X ^ 2 * (1 - C h * X) + C (sigma₃ ε₁ ε₂) * X ^ 3 := by
  calc _ = ((1 - C h * X) ^ 3 + C (sigma₂ ε₁ ε₂) * X ^ 2 * (1 - C h * X) + C (sigma₃ ε₁ ε₂) * X ^ 3) *
        (((1 - C (h + ε₁) * X) * invOneSub (h + ε₁)) * ((1 - C (h + ε₂) * X) * invOneSub (h + ε₂)) *
          ((1 - C (h + eps₃ ε₁ ε₂) * X) * invOneSub (h + eps₃ ε₁ ε₂))) := by
        rw [boxSeries]
        generalize invOneSub (h + eps₃ ε₁ ε₂) = f
        simp only [sigma₂, sigma₃, eps₃, map_add, map_sub, map_neg, map_mul]
        ring
    _ = _ := by simp only [one_sub_mul_invOneSub, mul_one]

/-- The constant term of `φ(u - h)` is `1`. -/
theorem constantCoeff_boxSeries (ε₁ ε₂ h : R) : PowerSeries.constantCoeff (boxSeries ε₁ ε₂ h) = 1 := by
  have h1 : ∀ c : R, PowerSeries.constantCoeff (invOneSub c) = 1 := fun c => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, invOneSub, PowerSeries.coeff_mk, pow_zero]
  simp [boxSeries, h1]

/-! #### Zeros and poles -/

/-- The zeros `h - εᵢ` of `∏_{h ∈ Λ} φ(u - h)`, before cancellation. -/
def boxZeros (ε₁ ε₂ : R) (Λ : Multiset R) : Multiset R := Λ.map (· - ε₁) + Λ.map (· - ε₂) + Λ.map (· - eps₃ ε₁ ε₂)

/-- The poles `h + εᵢ` of `∏_{h ∈ Λ} φ(u - h)`, before cancellation. -/
def boxPoles (ε₁ ε₂ : R) (Λ : Multiset R) : Multiset R := Λ.map (· + ε₁) + Λ.map (· + ε₂) + Λ.map (· + eps₃ ε₁ ε₂)

/-- `∏_{h ∈ Λ} φ(u - h) = ∏_z (1 - zy)/∏_p (1 - py)`, where the products are over the zeros and the poles. -/
theorem prod_boxSeries (ε₁ ε₂ : R) (Λ : Multiset R) : (Λ.map (boxSeries ε₁ ε₂)).prod =
    ((boxZeros ε₁ ε₂ Λ).map fun a => 1 - C a * X).prod * ((boxPoles ε₁ ε₂ Λ).map invOneSub).prod := by
  simp only [boxZeros, boxPoles, Multiset.map_add, Multiset.map_map, Multiset.prod_add, ← Multiset.prod_map_mul]
  rfl

/-! #### The substitution `u ↦ u - c` -/

/-- The function of the shifted sequence. In terms of `y = u⁻¹` the substitution `u ↦ u - c` is `y ↦ y/(1 - cy)`. -/
theorem psiSeries_shiftSeq (σ c : R) (χ : ℕ → R) :
    psiSeries σ (shiftSeq c χ) = (psiSeries σ χ).subst (X * invOneSub c) :=
  W1Inf.one_add_shift_series c σ χ

/-- The series `y/(1 - cy)` may be substituted for `y`. -/
theorem hasSubst_shift (c : R) : PowerSeries.HasSubst (X * invOneSub c) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (W1Inf.SpectralShift.constantCoeff_series c)

/-- The substitution maps `1 - ay` to `(1 - (a + c)y)/(1 - cy)`. -/
theorem subst_one_sub (c a : R) : PowerSeries.substAlgHom (hasSubst_shift c) (1 - C a * X) =
    (1 - C (a + c) * X) * invOneSub c := by
  rw [map_sub, map_one, ← PowerSeries.smul_eq_C_mul, map_smul, PowerSeries.substAlgHom_X, PowerSeries.smul_eq_C_mul,
    map_add]
  linear_combination -one_sub_mul_invOneSub c

/-- The substitution maps `1/(1 - ay)` to `(1 - cy)/(1 - (a + c)y)`. -/
theorem subst_invOneSub (c a : R) : PowerSeries.substAlgHom (hasSubst_shift c) (invOneSub a) =
    invOneSub (a + c) * (1 - C c * X) := by
  have h1 := congrArg (PowerSeries.substAlgHom (hasSubst_shift c)) (one_sub_mul_invOneSub a)
  rw [map_mul, map_one, subst_one_sub] at h1
  have h2 := one_sub_mul_invOneSub (a + c)
  have h3 := one_sub_mul_invOneSub c
  generalize PowerSeries.substAlgHom (hasSubst_shift c) (invOneSub a) = S at h1 ⊢
  linear_combination -S * h2 - S * (1 - C (a + c) * X) * invOneSub (a + c) * h3 + invOneSub (a + c) * (1 - C c * X) * h1

/-- The substitution maps `φ(u - h)` to `φ(u - (h + c))`. -/
theorem subst_boxSeries (ε₁ ε₂ c h : R) :
    PowerSeries.substAlgHom (hasSubst_shift c) (boxSeries ε₁ ε₂ h) = boxSeries ε₁ ε₂ (h + c) := by
  calc _ = boxSeries ε₁ ε₂ (h + c) * ((1 - C c * X) * invOneSub c) ^ 3 := by
        simp only [boxSeries, map_mul, subst_one_sub, subst_invOneSub, add_right_comm h _ c, add_sub_right_comm h c _]
        ring
    _ = _ := by rw [one_sub_mul_invOneSub, one_pow, mul_one]

end Series

section Field

open PowerSeries (C X coeff)

variable {K : Type*} [Field K] {ε₁ ε₂ : K}

/-- The eigenvalues of the `ψ_n` after boxes of the weights `h ∈ Λ` have been added to a state with the eigenvalues `χ`:
`ψ(u)` is multiplied by `∏_{h ∈ Λ} φ(u - h)`. Here `σ₃ ≠ 0`; for `σ₃ = 0` the definition gives zero. -/
def boxPsi (ε₁ ε₂ : K) (χ : ℕ → K) (Λ : Multiset K) (n : ℕ) : K :=
  (sigma₃ ε₁ ε₂)⁻¹ * coeff (n + 1) (psiSeries (sigma₃ ε₁ ε₂) χ * (Λ.map (boxSeries ε₁ ε₂)).prod)

/-- The function `χ(u)` determines the sequence `χ`. -/
theorem psiSeries_injective {σ : K} (hσ : σ ≠ 0) : Function.Injective (psiSeries σ) := fun χ χ' h =>
  funext fun n => mul_left_cancel₀ hσ (by rw [← coeff_succ_psiSeries, h, coeff_succ_psiSeries])

/-- The function of the sequence `boxPsi ε₁ ε₂ χ Λ` is `χ(u) ∏_{h ∈ Λ} φ(u - h)`. -/
theorem psiSeries_boxPsi (hσ : sigma₃ ε₁ ε₂ ≠ 0) (χ : ℕ → K) (Λ : Multiset K) :
    psiSeries (sigma₃ ε₁ ε₂) (boxPsi ε₁ ε₂ χ Λ) = psiSeries (sigma₃ ε₁ ε₂) χ * (Λ.map (boxSeries ε₁ ε₂)).prod := by
  ext n
  cases n with
  | zero =>
    have h : PowerSeries.constantCoeff (Λ.map (boxSeries ε₁ ε₂)).prod = 1 := by
      simp [map_multiset_prod, constantCoeff_boxSeries]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_psiSeries, constantCoeff_psiSeries, h, mul_one]
  | succ n => rw [coeff_succ_psiSeries, boxPsi, mul_inv_cancel_left₀ hσ]

/-- Without boxes the eigenvalues do not change. -/
theorem boxPsi_zero (hσ : sigma₃ ε₁ ε₂ ≠ 0) (χ : ℕ → K) : boxPsi ε₁ ε₂ χ 0 = χ :=
  psiSeries_injective hσ (by rw [psiSeries_boxPsi hσ, Multiset.map_zero, Multiset.prod_zero, mul_one])

/-- The boxes may be added one after the other. -/
theorem boxPsi_cons (hσ : sigma₃ ε₁ ε₂ ≠ 0) (χ : ℕ → K) (h : K) (Λ : Multiset K) :
    boxPsi ε₁ ε₂ χ (h ::ₘ Λ) = boxPsi ε₁ ε₂ (boxPsi ε₁ ε₂ χ Λ) {h} :=
  psiSeries_injective hσ (by
    rw [psiSeries_boxPsi hσ, psiSeries_boxPsi hσ, psiSeries_boxPsi hσ, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, mul_assoc, mul_comm (boxSeries ε₁ ε₂ h)])

/-- **One box.** The equation `χ'(u) = χ(u) φ(u - h)` as a recursion that expresses `χ'_{i+3}` by `χ'_i`, `χ'_{i+1}`,
`χ'_{i+2}` and the `χ_n`. The proof: let `P` and `Q` be the numerator and the denominator of `φ(u - h)`, so
`P - Q = 2σ₃y³`. For `G = ∑ χ_n yⁿ` and `G' = ∑ χ'_n yⁿ` the equation `(1 + σ₃yG')Q = (1 + σ₃yG)P` says that
`G'Q = GP + 2y²`. Compare the coefficients. -/
theorem boxPsi_singleton (hσ : sigma₃ ε₁ ε₂ ≠ 0) {χ χ' : ℕ → K} {h : K} (e : χ' = boxPsi ε₁ ε₂ χ {h}) :
    χ' 0 = χ 0 ∧ χ' 1 = χ 1 ∧ χ' 2 = χ 2 + 2 ∧ ∀ i,
      χ' (i + 3) - 3 * h * χ' (i + 2) + (3 * h ^ 2 + sigma₂ ε₁ ε₂) * χ' (i + 1) -
          (h ^ 3 + sigma₂ ε₁ ε₂ * h + sigma₃ ε₁ ε₂) * χ' i =
        χ (i + 3) - 3 * h * χ (i + 2) + (3 * h ^ 2 + sigma₂ ε₁ ε₂) * χ (i + 1) -
          (h ^ 3 + sigma₂ ε₁ ε₂ * h - sigma₃ ε₁ ε₂) * χ i := by
  let G := PowerSeries.mk χ
  let G' := PowerSeries.mk χ'
  have key : G' - (3 * h) • (X * G') + (3 * h ^ 2 + sigma₂ ε₁ ε₂) • (X ^ 2 * G') -
        (h ^ 3 + sigma₂ ε₁ ε₂ * h + sigma₃ ε₁ ε₂) • (X ^ 3 * G') =
      G - (3 * h) • (X * G) + (3 * h ^ 2 + sigma₂ ε₁ ε₂) • (X ^ 2 * G) -
        (h ^ 3 + sigma₂ ε₁ ε₂ * h - sigma₃ ε₁ ε₂) • (X ^ 3 * G) + 2 • X ^ 2 := by
    have h1 : 1 + C (sigma₃ ε₁ ε₂) * (X * G') = (1 + C (sigma₃ ε₁ ε₂) * (X * G)) * boxSeries ε₁ ε₂ h := by
      have := psiSeries_boxPsi hσ χ {h}
      rwa [← e, Multiset.map_singleton, Multiset.prod_singleton] at this
    have hs : C (sigma₃ ε₁ ε₂) * X ≠ 0 :=
      mul_ne_zero (fun h0 => hσ (PowerSeries.C_injective (h0.trans (map_zero _).symm))) PowerSeries.X_ne_zero
    refine mul_left_cancel₀ hs ?_
    simp only [PowerSeries.smul_eq_C_mul, map_add, map_sub, map_mul, map_pow, map_ofNat, two_nsmul]
    linear_combination (1 + C (sigma₃ ε₁ ε₂) * (X * G)) * boxSeries_mul ε₁ ε₂ h +
      ((1 - C h * X) ^ 3 + C (sigma₂ ε₁ ε₂) * X ^ 2 * (1 - C h * X) - C (sigma₃ ε₁ ε₂) * X ^ 3) * h1
  have H := fun n => congrArg (coeff n) key
  have H0 := H 0
  have H1 := H 1
  have H2 := H 2
  have H3 := fun i => H (i + 3)
  simp [G, G', PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow] at H0 H1 H2 H3
  exact ⟨H0, by linear_combination H1 + 3 * h * H0,
    by linear_combination H2 + 3 * h * (H1 + 3 * h * H0) - (3 * h ^ 2 + sigma₂ ε₁ ε₂) * H0, H3⟩

/-- **The first three eigenvalues.** Let `σ₃ ≠ 0`. If boxes of the weights in `Λ` are added to a state with the
eigenvalues `χ`, then those of `ψ₀` and `ψ₁` do not change, and that of `ψ₂ = 2L₀` grows by two with every box. -/
theorem boxPsi_low (hσ : sigma₃ ε₁ ε₂ ≠ 0) (χ : ℕ → K) (Λ : Multiset K) : boxPsi ε₁ ε₂ χ Λ 0 = χ 0 ∧
    boxPsi ε₁ ε₂ χ Λ 1 = χ 1 ∧ boxPsi ε₁ ε₂ χ Λ 2 = χ 2 + 2 * Multiset.card Λ := by
  induction Λ using Multiset.induction_on with
  | empty => simp [boxPsi_zero hσ]
  | cons h Λ ih =>
    obtain ⟨h0, h1, h2, -⟩ := boxPsi_singleton hσ (boxPsi_cons hσ χ h Λ)
    refine ⟨h0.trans ih.1, h1.trans ih.2.1, ?_⟩
    rw [h2, ih.2.2, Multiset.card_cons]
    push_cast
    ring

/-! #### The eigenvalues determine the weights of the boxes -/

/-- The element `[Λ] = ∑_{h ∈ Λ} [h]` of the group ring `ℤ[K]`. -/
private def divisor (Λ : Multiset K) : AddMonoidAlgebra ℤ K := (Λ.map fun h => AddMonoidAlgebra.single h 1).sum

/-- `[Λ + Λ'] = [Λ] + [Λ']`. -/
private theorem divisor_add (Λ Λ' : Multiset K) : divisor (Λ + Λ') = divisor Λ + divisor Λ' := by
  rw [divisor, Multiset.map_add, Multiset.sum_add]
  rfl

/-- A shift of the elements by `c` is the multiplication by `[c]`. -/
private theorem divisor_map_add (c : K) (Λ : Multiset K) :
    divisor (Λ.map (· + c)) = divisor Λ * AddMonoidAlgebra.single c 1 := by
  rw [divisor, divisor, Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun h _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, one_mul, Function.comp_apply]

omit [Field K] in
/-- `[Λ]` determines `Λ`: its coefficients are the multiplicities. -/
private theorem divisor_injective : Function.Injective (divisor (K := K)) := by
  classical
  have h : ∀ (Λ : Multiset K) (a : K), (divisor Λ).coeff a = Λ.count a := fun Λ a => by
    induction Λ using Multiset.induction_on with
    | empty => simp [divisor]
    | cons b Λ ih =>
      rw [divisor, Multiset.map_cons, Multiset.sum_cons, ← divisor, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Multiset.count_cons, Nat.cast_add, add_comm, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
      simp only [eq_comm]
  exact fun Λ Λ' e => Multiset.ext.mpr fun a => by exact_mod_cast (h Λ a).symm.trans (e ▸ h Λ' a)

/-- **The eigenvalues determine the weights of the boxes.** The functions `φ(u - h)` are multiplicatively independent:
the divisor of `∏ φ(u - h)` is the product of `∑ [h]` and `∑ᵢ ([-εᵢ] - [εᵢ])` in the group ring `ℤ[K]`, which has no
zero divisors. -/
theorem boxPsi_injective [CharZero K] (hσ : sigma₃ ε₁ ε₂ ≠ 0) (χ : ℕ → K) :
    Function.Injective (boxPsi ε₁ ε₂ χ) := by
  intro Λ Λ' h
  have h1 : (Λ.map (boxSeries ε₁ ε₂)).prod = (Λ'.map (boxSeries ε₁ ε₂)).prod := by
    have h2 := congrArg (psiSeries (sigma₃ ε₁ ε₂)) h
    rw [psiSeries_boxPsi hσ, psiSeries_boxPsi hσ] at h2
    refine mul_left_cancel₀ (fun h0 => ?_) h2
    have h3 := constantCoeff_psiSeries (sigma₃ ε₁ ε₂) χ
    rw [h0, map_zero] at h3
    exact zero_ne_one h3
  -- the zeros of one side and the poles of the other
  have h2 : boxZeros ε₁ ε₂ Λ + boxPoles ε₁ ε₂ Λ' = boxZeros ε₁ ε₂ Λ' + boxPoles ε₁ ε₂ Λ := by
    refine eq_of_prod_one_sub_eq (by simp only [boxZeros, boxPoles, Multiset.card_add, Multiset.card_map]; ring) ?_
    have e := prod_one_sub_mul_prod_invOneSub (boxPoles ε₁ ε₂ Λ)
    have e' := prod_one_sub_mul_prod_invOneSub (boxPoles ε₁ ε₂ Λ')
    rw [prod_boxSeries, prod_boxSeries] at h1
    rw [Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add]
    generalize ((boxPoles ε₁ ε₂ Λ).map fun a => 1 - C a * X).prod = q at e ⊢
    generalize ((boxPoles ε₁ ε₂ Λ').map fun a => 1 - C a * X).prod = q' at e' ⊢
    linear_combination q * q' * h1 - ((boxZeros ε₁ ε₂ Λ).map fun a => 1 - C a * X).prod * q' * e +
      ((boxZeros ε₁ ε₂ Λ').map fun a => 1 - C a * X).prod * q * e'
  have h3 := congrArg divisor h2
  have e : ∀ a b c : K, AddMonoidAlgebra.single a 1 + AddMonoidAlgebra.single b 1 + AddMonoidAlgebra.single c 1 =
      divisor {a, b, c} := fun a b c => by simp [divisor, add_assoc]
  simp only [boxZeros, boxPoles, sub_eq_add_neg, divisor_add, divisor_map_add, ← mul_add, e] at h3
  have h4 : (divisor Λ - divisor Λ') * (divisor {-ε₁, -ε₂, -eps₃ ε₁ ε₂} - divisor {ε₁, ε₂, eps₃ ε₁ ε₂}) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact divisor_injective (sub_eq_zero.mp h5)
  · -- `ε₁` is none of the numbers `-ε₁`, `-ε₂`, `-ε₃`
    have h6 : ε₁ ∈ ({-ε₁, -ε₂, -eps₃ ε₁ ε₂} : Multiset K) := by
      rw [divisor_injective (sub_eq_zero.mp h5)]
      exact Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h6
    refine absurd ?_ hσ
    rw [sigma₃]
    rcases h6 with h6 | h6 | h6
    · rw [self_eq_neg.mp h6, zero_mul, zero_mul]
    · rw [eps₃, h6, neg_neg, sub_self, mul_zero]
    · rw [eps₃] at h6
      rw [show ε₂ = 0 by linear_combination -h6, mul_zero, zero_mul]

/-! #### Shifts and products -/

/-- The product of two functions `1 + σ ∑ₙ pₙ u^{-n-1}` and `1 + σ ∑ₙ rₙ u^{-n-1}` does not depend on the order of the
factors. -/
theorem mulSeq_comm {σ : K} (hσ : σ ≠ 0) (p r : ℕ → K) : mulSeq σ p r = mulSeq σ r p :=
  psiSeries_injective hσ (by rw [series_mulSeq, series_mulSeq, mul_comm])

/-- **A factor can be cancelled.** The product of the functions with the coefficients `p` and `r` determines `r`, if `p`
is known. -/
theorem mulSeq_injective {R : Type*} [CommRing R] (σ : R) (p : ℕ → R) : Function.Injective (mulSeq σ p) :=
  fun r r' h => by
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := congrFun h n
      rw [mulSeq, mulSeq, Finset.sum_congr rfl fun i hi => by
        rw [ih (n - 1 - i) (by have := Finset.mem_range.mp hi; omega)]] at h1
      simpa using h1

/-- **A factor can be cancelled.** The product of the functions with the coefficients `p` and `r` determines `p`, if `r`
is known. -/
theorem mulSeq_injective_left {σ : K} (hσ : σ ≠ 0) (r : ℕ → K) : Function.Injective fun p => mulSeq σ p r :=
  fun p p' h => mulSeq_injective σ r (by rw [mulSeq_comm hσ, mulSeq_comm hσ r]; exact h)

/-- The function with the shifted variable `u - c` determines the function. -/
theorem shiftSeq_injective {R : Type*} [CommRing R] (c : R) :
    Function.Injective (shiftSeq c : (ℕ → R) → ℕ → R) := fun p p' h => by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := congrFun h n
    rw [shiftSeq, shiftSeq, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]] at h1
    simpa using h1

/-- A shift of `u` shifts the weights of the boxes. -/
theorem shiftSeq_boxPsi (hσ : sigma₃ ε₁ ε₂ ≠ 0) (c : K) (χ : ℕ → K) (Λ : Multiset K) :
    shiftSeq c (boxPsi ε₁ ε₂ χ Λ) = boxPsi ε₁ ε₂ (shiftSeq c χ) (Λ.map (· + c)) := by
  refine psiSeries_injective hσ ?_
  rw [psiSeries_boxPsi hσ, psiSeries_shiftSeq, psiSeries_shiftSeq, psiSeries_boxPsi hσ,
    ← PowerSeries.coe_substAlgHom (hasSubst_shift c), map_mul, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg _ (congrArg _ (Multiset.map_congr rfl fun h _ => subst_boxSeries ε₁ ε₂ c h))

/-- In a product of two functions the boxes are put together. -/
theorem mulSeq_boxPsi (hσ : sigma₃ ε₁ ε₂ ≠ 0) (χ χ' : ℕ → K) (Λ Λ' : Multiset K) :
    mulSeq (sigma₃ ε₁ ε₂) (boxPsi ε₁ ε₂ χ Λ) (boxPsi ε₁ ε₂ χ' Λ') =
      boxPsi ε₁ ε₂ (mulSeq (sigma₃ ε₁ ε₂) χ χ') (Λ + Λ') := by
  refine psiSeries_injective hσ ?_
  rw [series_mulSeq, psiSeries_boxPsi hσ, psiSeries_boxPsi hσ, psiSeries_boxPsi hσ, series_mulSeq, Multiset.map_add,
    Multiset.prod_add, mul_mul_mul_comm]

/-- `(u + σψ)/u · (u + σψ + σχ)/(u + σψ) = (u + σ(ψ + χ))/u`. -/
theorem mulSeq_vacSeq {σ : K} (hσ : σ ≠ 0) (ψ χ : K) :
    mulSeq σ (vacSeq ψ) (shiftSeq (-(σ * ψ)) (vacSeq χ)) = vacSeq (ψ + χ) := by
  have e : ∀ ψ, psiSeries σ (vacSeq ψ) = 1 - C (-(σ * ψ)) * X := fun ψ => by
    rw [psiSeries_vacSeq, map_neg, neg_mul, sub_neg_eq_add]
  refine psiSeries_injective hσ ?_
  rw [series_mulSeq, psiSeries_shiftSeq, e, e, e, ← PowerSeries.coe_substAlgHom (hasSubst_shift _), subst_one_sub,
    show -(σ * (ψ + χ)) = -(σ * χ) + -(σ * ψ) by ring]
  linear_combination (1 - C (-(σ * χ) + -(σ * ψ)) * X) * one_sub_mul_invOneSub (-(σ * ψ))

end Field

/-! ### Operators -/

section Operators

open Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {ε₁ ε₂ σ₂ σ₃ τ : K} {E F Ψ : ℕ → Module.End K M}
  {x : M} {χ : ℕ → K}

/-- If `ax = τx`, then `[a, b]x = a(bx) - τbx`. -/
theorem lie_apply_of_eigenvector {a : Module.End K M} (hx : a x = τ • x) (b : Module.End K M) :
    ⁅a, b⁆ x = a (b x) - τ • b x := by
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hx, map_smul]

/-- If `[a, e_j] = c e_j` for all `j`, then `[a, E(p)] = c E(p)`. -/
theorem lie_polyOp {a : Module.End K M} {c : K} (hE : ∀ j, ⁅a, E j⁆ = c • E j) (p : K[X]) :
    ⁅a, polyOp E p⁆ = c • polyOp E p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, lie_add, hp, hq, smul_add]
  | monomial j b => rw [polyOp_monomial, lie_smul, hE, smul_comm]

/-- If `[a, e_j] = c e_j` for all `j` and `ax = τx`, then `a E(p)x = (τ + c) E(p)x`. -/
theorem apply_polyOp_of_lie {a : Module.End K M} {c : K} (hE : ∀ j, ⁅a, E j⁆ = c • E j) (hx : a x = τ • x) (p : K[X]) :
    a (polyOp E p x) = (τ + c) • polyOp E p x := by
  rw [add_smul, ← LinearMap.smul_apply c, ← lie_polyOp hE, lie_apply_of_eigenvector hx, add_sub_cancel]

/-- The relations between the `ψ_i` and the `e_j`, summed over the coefficients of a polynomial `p`. -/
theorem Relations.psie_polyOp (h : Relations σ₂ σ₃ E F Ψ) (i : ℕ) (p : K[X]) :
    ⁅Ψ (i + 3), polyOp E p⁆ - (3 : K) • ⁅Ψ (i + 2), polyOp E (X * p)⁆ + (3 : K) • ⁅Ψ (i + 1), polyOp E (X ^ 2 * p)⁆ -
      ⁅Ψ i, polyOp E (X ^ 3 * p)⁆ + σ₂ • (⁅Ψ (i + 1), polyOp E p⁆ - ⁅Ψ i, polyOp E (X * p)⁆) -
        σ₃ • anti (Ψ i) (polyOp E p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, lie_add, anti, add_mul] at hp hq ⊢
    linear_combination (norm := module) hp + hq
  | monomial j b =>
    have h1 := h.psie i j
    simp only [cubic, anti] at h1
    simp only [X_pow_mul, monomial_mul_X_pow, X_mul_monomial, polyOp_monomial, lie_smul, anti, mul_smul_comm,
      smul_mul_assoc]
    linear_combination (norm := module) b • h1

/-- If `x` is a joint eigenvector of the `ψ_n`, then `6 E(Xp)x = (ψ₃ - χ₃ - 2σ₃χ₀) E(p)x`. This is the relation
`[ψ₃, e_j] = 6e_{j+1} + σ₃(ψ₀e_j + e_jψ₀)`, summed over the coefficients of `p`. -/
theorem Relations.polyOp_X_mul (h : Relations σ₂ σ₃ E F Ψ) (hx : ∀ n, Ψ n x = χ n • x) (p : K[X]) :
    (6 : K) • polyOp E (X * p) x = Ψ 3 (polyOp E p x) - (χ 3 + 2 * σ₃ * χ 0) • polyOp E p x := by
  have h0 : ∀ j, ⁅Ψ 0, E j⁆ = (0 : K) • E j := fun j => by rw [h.psi0_e, zero_smul]
  have h1 : ∀ j, ⁅Ψ 1, E j⁆ = (0 : K) • E j := fun j => by rw [h.psi1_e, zero_smul]
  have h2 := LinearMap.congr_fun (h.psie_polyOp 0 p) x
  simp only [zero_add, lie_polyOp h.psi2_e, lie_polyOp h1, lie_polyOp h0, zero_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, lie_apply_of_eigenvector (hx 3), anti,
    mul_apply_eq_comp, hx 0, map_smul, apply_polyOp_of_lie h0 (hx 0)] at h2
  linear_combination (norm := module) -h2

/-- If `E((X - h)p)x = 0` for a joint eigenvector `x`, then `E(Xᵏp)x = hᵏ E(p)x`. -/
theorem Relations.polyOp_X_pow_mul [CharZero K] (hY : Relations σ₂ σ₃ E F Ψ) (hx : ∀ n, Ψ n x = χ n • x) {h : K}
    {p : K[X]} (hp : polyOp E ((X - C h) * p) x = 0) (k : ℕ) : polyOp E (X ^ k * p) x = h ^ k • polyOp E p x := by
  have h1 : polyOp E (X * p) x = h • polyOp E p x := by
    rwa [sub_mul, map_sub, LinearMap.sub_apply, ← smul_eq_C_mul, map_smul, LinearMap.smul_apply, sub_eq_zero] at hp
  induction k with
  | zero => rw [pow_zero, one_mul, pow_zero, one_smul]
  | succ k ih =>
    refine smul_right_injective M (by norm_num : (6 : K) ≠ 0) ?_
    beta_reduce
    rw [pow_succ', mul_assoc, hY.polyOp_X_mul hx, ih, map_smul, smul_comm _ (h ^ k), ← smul_sub, ← hY.polyOp_X_mul hx,
      h1]
    module

/-- **Adding a box.** Let `x` be a joint eigenvector of the `ψ_n`, and let `E((X - h)p)x = 0`. Then `E(p)x` is a joint
eigenvector, and `ψ(u)` is multiplied by `φ(u - h)`. -/
theorem Relations.psi_polyOp_E [CharZero K] (hY : Relations (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) E F Ψ)
    (hσ : sigma₃ ε₁ ε₂ ≠ 0) (hx : ∀ n, Ψ n x = χ n • x) {h : K} {p : K[X]} (hp : polyOp E ((X - C h) * p) x = 0)
    (n : ℕ) : Ψ n (polyOp E p x) = boxPsi ε₁ ε₂ χ {h} n • polyOp E p x := by
  have hk := hY.polyOp_X_pow_mul hx hp
  obtain ⟨h0, h1, h2, h3⟩ := boxPsi_singleton hσ (χ := χ) (h := h) rfl
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [apply_polyOp_of_lie (c := 0) (fun j => by rw [hY.psi0_e, zero_smul]) (hx 0), add_zero, h0]
    | 1 => rw [apply_polyOp_of_lie (c := 0) (fun j => by rw [hY.psi1_e, zero_smul]) (hx 1), add_zero, h1]
    | 2 => rw [apply_polyOp_of_lie hY.psi2_e (hx 2), h2]
    | i + 3 =>
      have h4 := LinearMap.congr_fun (hY.psie_polyOp i p) x
      have hk1 := hk 1
      rw [pow_one, pow_one] at hk1
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, anti,
        mul_apply_eq_comp, lie_apply_of_eigenvector (hx _), hk1, hk, hx, map_smul, ih i (by omega),
        ih (i + 1) (by omega), ih (i + 2) (by omega)] at h4
      linear_combination (norm := module) h4 - h3 i • polyOp E p x

end Operators

end W1Infinity.Yangian
