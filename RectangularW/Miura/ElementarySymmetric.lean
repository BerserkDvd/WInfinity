module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The elementary symmetric functions of the numbers `1, …, L`

The coefficients of a product `(∂ - x_{L-1}) ⋯ (∂ - x₀)` with matrices `xᵢ` are, up to derivatives of the `xᵢ`, the
elementary symmetric functions `eₛ` of the matrices. Near the point where `xᵢ` is the number `i + 1`, their constant and
their linear part contain the numbers

* `eₛ(1, …, L)`, the coefficients of the polynomial `esymmPoly L = ∏_{j<L} (1 + (j + 1)z)`, and
* `eₛ(1, …, L)` without the number `i + 1`, the coefficients of `esymmPolyOmit L i`, the product without the factor with
  `j = i`.

If `xᵢ = i + 1 + yᵢ`, then the linear part of `eₛ₊₁` is `∑ᵢ mₛᵢ yᵢ`, where `mₛᵢ` is the coefficient of `zˢ` in
`esymmPolyOmit L i`. The recursion in `L` for such sums is `sum_esymmPolyOmit_succ`. The matrix `(mₛᵢ)`, `s, i < L`, is
invertible (`exists_inverse_esymmPolyOmit`). So with a linear change of the variables the linear part of `eₛ₊₁` becomes
a variable (`sum_esymmPolyOmit_smul`).

*Proof.* The polynomial with the index `i` vanishes at the points `z = -1/(k + 1)`, `k ≠ i`, and not at
`z = -1/(i + 1)`. So the values of the `L` polynomials, whose degrees are smaller than `L`, at these `L` points form a
diagonal matrix without zeros on the diagonal.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open Polynomial

/-- The product of the polynomials `1 + (j + 1)z` for `j < L`. The coefficient of `zˢ` is the elementary symmetric
function `eₛ(1, …, L)`. -/
def esymmPoly (L : ℕ) : ℚ[X] := ∏ j ∈ Finset.range L, (1 + C (j + 1 : ℚ) * X)

/-- The product of the polynomials `1 + (j + 1)z` for `j < L`, `j ≠ i`. The coefficient of `zˢ` is the elementary
symmetric function `eₛ` of the numbers `1, …, L` without `i + 1`. -/
def esymmPolyOmit (L i : ℕ) : ℚ[X] := ∏ j ∈ (Finset.range L).erase i, (1 + C (j + 1 : ℚ) * X)

/-- The product without factors is one. -/
@[simp] theorem esymmPoly_zero : esymmPoly 0 = 1 := rfl

/-- The function `e₀` is one. -/
@[simp] theorem coeff_esymmPoly_zero (L : ℕ) : (esymmPoly L).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, esymmPoly, eval_prod]; simp

/-- The coefficients of the product of a polynomial and `1 + cz`. -/
private theorem coeff_mul_linear (p : ℚ[X]) (c : ℚ) (s : ℕ) :
    (p * (1 + C c * X)).coeff (s + 1) = p.coeff (s + 1) + c * p.coeff s := by
  rw [mul_add, mul_one, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C, mul_comm c]

/-- **The recursion** `eₛ₊₁(1, …, L + 1) = eₛ₊₁(1, …, L) + (L + 1) eₛ(1, …, L)`. -/
theorem coeff_esymmPoly_succ (L s : ℕ) :
    (esymmPoly (L + 1)).coeff (s + 1) = (esymmPoly L).coeff (s + 1) + (L + 1) * (esymmPoly L).coeff s := by
  rw [← coeff_mul_linear, esymmPoly, Finset.prod_range_succ, esymmPoly]

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- **The recursion for the linear part** of the elementary symmetric functions. -/
theorem sum_esymmPolyOmit_succ (y : ℕ → M) (L s : ℕ) :
    ∑ i ∈ Finset.range (L + 1), algebraMap ℚ R ((X * esymmPolyOmit (L + 1) i).coeff (s + 1)) • y i =
      ∑ i ∈ Finset.range L, algebraMap ℚ R ((X * esymmPolyOmit L i).coeff (s + 1)) • y i +
        algebraMap ℚ R (L + 1) • ∑ i ∈ Finset.range L, algebraMap ℚ R ((X * esymmPolyOmit L i).coeff s) • y i +
        algebraMap ℚ R ((esymmPoly L).coeff s) • y L := by
  have h1 : ∀ i ∈ Finset.range L, (X * esymmPolyOmit (L + 1) i).coeff (s + 1) =
      (X * esymmPolyOmit L i).coeff (s + 1) + (L + 1 : ℚ) * (X * esymmPolyOmit L i).coeff s := fun i hi => by
    have hi' := Finset.mem_range.mp hi
    rw [← coeff_mul_linear, mul_assoc, esymmPolyOmit, esymmPolyOmit, Finset.range_add_one,
      Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp), mul_comm (1 + _)]
  have h2 : (X * esymmPolyOmit (L + 1) L).coeff (s + 1) = (esymmPoly L).coeff s := by
    rw [coeff_X_mul, esymmPolyOmit, Finset.range_add_one, Finset.erase_insert (by simp), esymmPoly]
  rw [Finset.sum_range_succ, h2, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h1 i hi, map_add, map_mul, add_smul, mul_smul]

/-- **The matrix of the coefficients** of the polynomials `esymmPolyOmit L i`, `i < L`, **is invertible.** -/
theorem exists_inverse_esymmPolyOmit (L : ℕ) : ∃ B : ℕ → ℕ → ℚ, ∀ s < L, ∀ t < L,
    ∑ i ∈ Finset.range L, (esymmPolyOmit L i).coeff s * B i t = if s = t then 1 else 0 := by
  have hc : ∀ k : ℕ, (k + 1 : ℚ) ≠ 0 := fun k => by positivity
  -- the points of evaluation
  let z : ℕ → ℚ := fun k => -(k + 1 : ℚ)⁻¹
  have hev : ∀ i k, (esymmPolyOmit L i).eval (z k) = ∏ j ∈ (Finset.range L).erase i, (1 + (j + 1 : ℚ) * z k) :=
    fun i k => by simp [esymmPolyOmit, eval_prod]
  have h0 : ∀ i < L, ∀ k < L, i ≠ k → (esymmPolyOmit L i).eval (z k) = 0 := fun i _ k hk h => by
    rw [hev]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_range.mpr hk⟩) ?_
    change 1 + (k + 1 : ℚ) * -(k + 1 : ℚ)⁻¹ = 0
    rw [mul_neg, mul_inv_cancel₀ (hc k), add_neg_cancel]
  have h1 : ∀ k < L, (esymmPolyOmit L k).eval (z k) ≠ 0 := fun k _ => by
    rw [hev]
    refine Finset.prod_ne_zero_iff.mpr fun j hj h => Finset.ne_of_mem_erase hj ?_
    have h2 := hc k
    change 1 + (j + 1 : ℚ) * -(k + 1 : ℚ)⁻¹ = 0 at h
    field_simp at h
    have h3 : (j : ℚ) = k := by linear_combination -h
    exact_mod_cast h3
  have hdeg : ∀ i < L, (esymmPolyOmit L i).natDegree < L := fun i hi => by
    refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_)) ?_
    · exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range, smul_eq_mul, mul_one]
      omega
  let M : Matrix (Fin L) (Fin L) ℚ := fun s i => (esymmPolyOmit L i).coeff s
  let N : Matrix (Fin L) (Fin L) ℚ := fun k s => ((esymmPolyOmit L k).eval (z k))⁻¹ * z k ^ (s : ℕ)
  have hNM : N * M = 1 := by
    ext k i
    have e : ∑ s : Fin L, N k s * M s i = ((esymmPolyOmit L k).eval (z k))⁻¹ * (esymmPolyOmit L i).eval (z k) := by
      rw [eval_eq_sum_range' (hdeg i i.2), Finset.mul_sum, ← Fin.sum_univ_eq_sum_range fun s =>
        ((esymmPolyOmit L k).eval (z k))⁻¹ * ((esymmPolyOmit L i).coeff s * z k ^ s)]
      exact Finset.sum_congr rfl fun s _ => by change _ * _ * _ = _; ring
    rw [Matrix.mul_apply, e]
    by_cases h : k = i
    · subst h; rw [inv_mul_cancel₀ (h1 k k.2), Matrix.one_apply_eq]
    · rw [h0 i i.2 k k.2 fun h' => h (Fin.ext h'.symm), mul_zero, Matrix.one_apply_ne h]
  have hMN : M * N = 1 := mul_eq_one_comm.mp hNM
  refine ⟨fun i t => ((esymmPolyOmit L i).eval (z i))⁻¹ * z i ^ t, fun s hs t ht => ?_⟩
  have h2 := congrFun (congrFun hMN ⟨s, hs⟩) ⟨t, ht⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  rw [← Fin.sum_univ_eq_sum_range fun i => (esymmPolyOmit L i).coeff s *
    (((esymmPolyOmit L i).eval (z i))⁻¹ * z i ^ t)]
  simpa using h2

/-- **A linear change of the variables.** Let `B` be the matrix of `exists_inverse_esymmPolyOmit`. For
`yᵢ = ∑ₜ Bᵢₜ xₜ` the linear part of `eₛ₊₁` is `xₛ`. -/
theorem sum_esymmPolyOmit_smul {L : ℕ} {B : ℕ → ℕ → ℚ} (hB : ∀ s < L, ∀ t < L,
    ∑ i ∈ Finset.range L, (esymmPolyOmit L i).coeff s * B i t = if s = t then 1 else 0) (x : Fin L → M) (s : Fin L) :
    ∑ i ∈ Finset.range L, algebraMap ℚ R ((X * esymmPolyOmit L i).coeff (s + 1)) •
      ∑ t : Fin L, algebraMap ℚ R (B i t) • x t = x s := by
  simp only [Finset.smul_sum, smul_smul, coeff_X_mul, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← map_sum]
  rw [Finset.sum_congr rfl fun t _ => by rw [hB s s.2 t t.2], Finset.sum_eq_single s]
  · simp
  · exact fun t _ ht => by rw [ite_eq_right fun h => ht (Fin.ext h.symm), map_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

end RectangularW
