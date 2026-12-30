module

public import RectangularW.Miura.Copies

import RectangularW.Miura.CurrentProducts
import VertexAlgebraTools.Basic.LowPoles
import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Sugawara vector of `𝔤𝔩(I)` without its normalization

Let `J` be the matrix of the currents of one copy of the affine vertex algebra of `𝔤𝔩(I)` with the form
`α tr(xy) + tr(x) tr(y)`, and let `κ = α + K`, where `K` is the number of elements of `I`. The vector `½ tr JJ`
(`sugawara`) exists for every `α`, also if `κ` is not invertible.

* `cur_sugawara`: `J₍₁₎(½ tr JJ) = κ J`, and the other products with `n ≥ 0` vanish.
* `sugawara_prod_zero`: the operator `(½ tr JJ)₍₀₎` on any vector in terms of the modes of the currents.
* `sugawara_prod_zero_cur`: this operator acts on the currents as `κ ∂`.
* `cur_T_trace`: the products of the currents with `∂ tr J`, which is used for background charges.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (α : R)

/-- The Sugawara vector `½ tr JJ = ½ ∑ J^{ab}₍₋₁₎J^{ba}` of the copy `i`, without the usual factor `1/(α + K)`. -/
def sugawara (i : ℕ) : AffineCopies I α :=
  ratHalf R • ∑ a, ∑ b, prod (𝕜 := R) (-1) (cur α i a b) (cur α i b a)

/-- The products of the currents with the Sugawara vector of the same copy: `J₍₁₎(½ tr JJ) = κ J`, and the other
products with `n ≥ 0` vanish. -/
theorem cur_sugawara (i : ℕ) (c d : I) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (cur α i c d) (sugawara α i) =
    if n = 1 then (α + Fintype.card I) • cur α i c d else 0 := by
  have h : prod (𝕜 := R) (n : ℤ) (cur α i c d) (∑ a, ∑ b, prod (𝕜 := R) (-1) (cur α i a b) (cur α i b a)) =
      ∑ a, ∑ b, prod (𝕜 := R) (-1) (cur α i a b) (prod (𝕜 := R) (n : ℤ) (cur α i c d) (cur α i b a)) +
        (∑ e, prod (𝕜 := R) (n - 1 : ℤ) (cur α i c e) (cur α i e d) -
          ∑ e, prod (𝕜 := R) (n - 1 : ℤ) (cur α i e d) (cur α i c e)) +
        if n = 1 then α • cur α i c d + dl R c d • ∑ e, cur α i e e else 0 := by
    have h1 : ∀ a b : I, prod (𝕜 := R) (n : ℤ) (cur α i c d) (prod (𝕜 := R) (-1) (cur α i a b) (cur α i b a)) =
        prod (𝕜 := R) (-1) (cur α i a b) (prod (𝕜 := R) (n : ℤ) (cur α i c d) (cur α i b a)) +
          (dl R a d • prod (𝕜 := R) (n - 1 : ℤ) (cur α i c b) (cur α i b a) -
            dl R c b • prod (𝕜 := R) (n - 1 : ℤ) (cur α i a d) (cur α i b a)) +
          (if n = 1 then (1 : R) else 0) •
            (α * (dl R a d * dl R c b) + dl R c d * dl R a b) • cur α i b a := fun a b => by
      rw [cur_comm, ← sub_eq_add_neg]
      congr 1
      by_cases hn : n = 1
      · subst hn
        rw [ite_eq_left (by norm_num), ite_eq_left rfl, Nat.cast_one, Int.cast_one, one_mul, one_smul]
      · rw [ite_eq_right (by omega), ite_eq_right hn, zero_smul]
    simp only [map_sum, h1, add_smul, mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_dl_smul, sum_dl_smul']
    split_ifs <;> module
  rw [sugawara, map_smul, h]
  rcases n with _ | _ | n
  · simp only [Nat.cast_zero, cur_zero, map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul,
      sum_dl_smul', zero_sub, ite_eq_right zero_ne_one]
    module
  · simp only [zero_add, Nat.cast_one, cur_one, cur_zero, sub_self, ite_true, map_smul, map_add, prod_neg_one_vac,
      mul_smul, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul, sum_dl_smul',
      sum_dl_self]
    linear_combination (norm := module) two_mul_ratHalf (R := R) •
      (α • cur α i c d + (Fintype.card I : R) • cur α i c d)
  · have h1 : ∀ e, prod (𝕜 := R) (((n + 1 + 1 : ℕ) : ℤ) - 1) (cur α i c e) (cur α i e d) =
        prod (𝕜 := R) (((n + 1 + 1 : ℕ) : ℤ) - 1) (cur α i e d) (cur α i c e) := fun e => by
      rw [show ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, cur_prod, cur_prod]
      simp only [Nat.succ_ne_zero, ite_false, mul_comm]
    simp only [h1, cur_ge_two α i i _ _ _ _ (show (2 : ℤ) ≤ ((n + 1 + 1 : ℕ) : ℤ) by push_cast; omega), map_zero,
      Finset.sum_const_zero, sub_self, add_zero, smul_zero, ite_eq_right (show ¬ n + 1 + 1 = 1 by omega)]

/-- The operator `(½ tr JJ)₍₀₎` of the Sugawara vector in terms of the modes of the currents:
`(½ tr JJ)₍₀₎z = ∑_{j ≤ N} ∑ J^{ab}₍₋₁₋ⱼ₎J^{ba}₍ⱼ₎z`, if the modes `J^{ab}₍ₙ₎` with `n > N` annihilate `z`. -/
theorem sugawara_prod_zero (i : ℕ) (z : AffineCopies I α) (N : ℕ)
    (h : ∀ (n : ℕ) (a b : I), N < n → prod (𝕜 := R) (n : ℤ) (cur α i a b) z = 0) :
    prod (𝕜 := R) 0 (sugawara α i) z = ∑ j ∈ Finset.range (N + 1), ∑ a : I, ∑ b : I,
      prod (𝕜 := R) (-1 - (j : ℤ)) (cur α i a b) (prod (𝕜 := R) (j : ℤ) (cur α i b a) z) := by
  have h1 : prod (𝕜 := R) 0 (∑ a : I, ∑ b : I, prod (𝕜 := R) (-1) (cur α i a b) (cur α i b a)) z =
      ∑ a : I, ∑ b : I, ∑ j ∈ Finset.range (N + 1),
        (prod (𝕜 := R) (-1 - (j : ℤ)) (cur α i a b) (prod (𝕜 := R) (j : ℤ) (cur α i b a) z) +
          prod (𝕜 := R) (-1 - (j : ℤ)) (cur α i b a) (prod (𝕜 := R) (j : ℤ) (cur α i a b) z)) := by
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      normal_prod_zero _ _ z N (fun n hn => h n a b hn) fun n hn => h n b a hn
  have h2 : prod (𝕜 := R) 0 (∑ a : I, ∑ b : I, prod (𝕜 := R) (-1) (cur α i a b) (cur α i b a)) z =
      (2 : R) • ∑ j ∈ Finset.range (N + 1), ∑ a : I, ∑ b : I,
        prod (𝕜 := R) (-1 - (j : ℤ)) (cur α i a b) (prod (𝕜 := R) (j : ℤ) (cur α i b a) z) := by
    rw [h1, two_smul, Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [sugawara, map_smul, LinearMap.smul_apply, h2, smul_smul, mul_comm, two_mul_ratHalf, one_smul]

/-- **The Sugawara identity** `(½ tr JJ)₍₀₎J^{cd} = κ ∂J^{cd}` for the currents. -/
theorem sugawara_prod_zero_cur (i : ℕ) (c d : I) : prod (𝕜 := R) 0 (sugawara α i) (cur α i c d) =
    (α + Fintype.card I) • T (𝕜 := R) (cur α i c d) := by
  have h (j : ℕ) : prod (𝕜 := R) (0 + (j : ℤ)) (cur α i c d) (sugawara α i) =
      if j = 1 then (α + Fintype.card I) • cur α i c d else 0 := by rw [zero_add]; exact cur_sugawara α i c d j
  rw [skew_formula, finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h, ite_eq_right (by omega), iterate_map_zero, smul_zero], Finset.sum_range_succ, Finset.sum_range_one, h, h]
  simp [intSign, invFact]

/-- The products of the currents with the derivative of the trace of the currents of the same copy:
`J^{cd}₍₂₎(∂ tr J) = 2κ δ_{cd}|0⟩`, and the other products with `n ≥ 0` vanish. -/
theorem cur_T_trace (i : ℕ) (c d : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (cur α i c d) (T (𝕜 := R) (∑ a, cur α i a a)) =
      (if n = 2 then 2 * ((α + Fintype.card I) * dl R c d) else 0) • vac (𝕜 := R) := by
  have h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) (cur α i c d) (∑ a, cur α i a a) =
      (if n = 1 then (α + Fintype.card I) * dl R c d else 0) • vac (𝕜 := R) := fun n => by
    rcases n with _ | _ | n
    · simp only [map_sum, Nat.cast_zero, cur_zero, Finset.sum_sub_distrib, sum_dl_smul, sum_dl_smul', sub_self,
        ite_eq_right zero_ne_one, zero_smul]
    · simp only [map_sum, zero_add, Nat.cast_one, cur_one, ite_true, add_smul, mul_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, sum_dl_smul', sum_dl_self]
      module
    · rw [map_sum, ite_eq_right (by omega), zero_smul]
      exact Finset.sum_eq_zero fun a _ => cur_ge_two α i i c d a a (by push_cast; omega)
  rw [prod_T_right, h, map_smul, T_vac, smul_zero, zero_add]
  rcases n with _ | n
  · rw [Nat.cast_zero, Int.cast_zero, zero_smul, ite_eq_right (by omega), zero_smul]
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, h, smul_smul]
    by_cases hn : n = 1
    · subst hn; norm_num
    · rw [ite_eq_right hn, ite_eq_right (by omega), mul_zero]

end RectangularW
