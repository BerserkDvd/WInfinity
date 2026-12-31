module

public import RectangularW.Super.Miura.Copies

import RectangularW.Super.Miura.CurrentProducts
import VertexAlgebraTools.Basic.MatrixProducts
import VertexAlgebraTools.Basic.LowPoles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Sugawara vector of `𝔤𝔩(I)` for even and odd indices, without its normalization

Let `J` be the matrix of the currents `J^{ab} = (-1)^{|b|} E_ab` of one copy of the affine vertex superalgebra of
`𝔤𝔩(I)` with the form `α str(xy) + str(x) str(y)`, for the parities `p` of the indices. Let `κ = α + K₁ - K₂`, where
`K₁` is the number of the even indices and `K₂` the number of the odd ones. The vector

`½ str JJ = ½ ∑ (-1)^{|a|} J^{ab}₍₋₁₎J^{ba}`   (`sugawara`)

exists for every `α`, also if `κ` is not invertible. It is even (`sugawara_even`). The formulas are those for even
indices (`RectangularW.Miura.Sugawara`) with the supertrace `str x = ∑ (-1)^{|a|} x^{aa}` of matrices of vectors in the
place of the trace, and with `K₁ - K₂` in the place of `K`. There are no other signs.

* `cur_sugawara`: `J₍₁₎(½ str JJ) = κ J`, and the other products with `n ≥ 0` vanish.
* `sugawara_prod_zero`: the operator `(½ str JJ)₍₀₎` on any vector in terms of the modes of the currents.
* `sugawara_prod_zero_cur`: this operator acts on the currents as `κ ∂`.
* `cur_T_trace`: the products of the currents with `∂ str J`, which is used for background charges.

*Proof of the first point.* The zero modes of the currents annihilate the supertrace of the matrix `JJ`. The products
`J₍ₙ₎` with `n ≥ 1` follow from the products of a current with a matrix `J U` (`cur_matrix_mul`) for `U = J`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (p : I → Parity) (α : R)

/-- The Sugawara vector `½ str JJ = ½ ∑ (-1)^{|a|} J^{ab}₍₋₁₎J^{ba}` of the copy `i`, without the usual factor
`1/(α + K₁ - K₂)`. -/
def sugawara (i : ℕ) : AffineCopies p α :=
  ratHalf R • ∑ a, sgn R (p a) • ∑ b, prod (𝕜 := R) (-1) (cur p α i a b) (cur p α i b a)

/-- The Sugawara vector is even. -/
theorem sugawara_even (i : ℕ) : proj (𝕜 := R) .even (sugawara p α i) = sugawara p α i := by
  rw [sugawara, map_smul, supertrace_even (matrix_mul_homog (cur_homog p α i) (cur_homog p α i) (-1))]

/-- The products of the currents with the Sugawara vector of the same copy: `J₍₁₎(½ str JJ) = κ J`, and the other
products with `n ≥ 0` vanish. -/
theorem cur_sugawara (i : ℕ) (c d : I) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (cur p α i c d) (sugawara p α i) =
    if n = 1 then (α + sdim R p) • cur p α i c d else 0 := by
  rw [sugawara, map_smul]
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, zeroMode_supertrace (zeroMode_matrix_mul (cur_homog p α i c d) (cur_homog p α i)
      (cur_zero p α i c d) (cur_zero p α i c d) (-1)), smul_zero, ite_eq_right zero_ne_one]
  · -- the two sums over the inner index in `J^{cd}₍₁₎(JJ)^{aa}`, and the last term with a simple pole
    have h1 : ∀ a, ∑ e, Parity.koszulSign R (p c + p d) (p a + p e) •
        prod (𝕜 := R) (-1) (cur p α i a e) (prod (𝕜 := R) 1 (cur p α i c d) (cur p α i e a)) =
          triSign R p c d a • dl R c a • α • cur p α i a d + dl R c d • cur p α i a a := fun a => by
      have h : ∀ e, Parity.koszulSign R (p c + p d) (p a + p e) •
          prod (𝕜 := R) (-1) (cur p α i a e) (prod (𝕜 := R) 1 (cur p α i c d) (cur p α i e a)) =
            dl R e d • triSign R p c d a • dl R c a • α • cur p α i a e + dl R e a • dl R c d • cur p α i a e :=
          fun e => by
        rw [cur_one, map_smul, prod_vac_neg_one]
        linear_combination (norm := module)
          (α * dl R e d * dl R c a) • koszulSign_mul_triSign (R := R) (p := p) c d a e • cur p α i a e +
            dl R e a • dl_mul_koszulSign (R := R) (p := p) c d (p a + p e) • cur p α i a e
      simp only [h, Finset.sum_add_distrib, sum_dl_smul']
    have h2 : ∀ a, ∑ e, prod (𝕜 := R) 0 (cur p α i c e) (cur p α i e a) =
        sdim R p • cur p α i c a - dl R c a • ∑ e, sgn R (p e) • cur p α i e e := fun a => by
      simp only [cur_zero, dl_self, one_smul, triSign_self_right, smul_sub, Finset.sum_sub_distrib, sum_sgn_smul,
        smul_comm (sgn R _), Finset.smul_sum]
    have h3 : ∀ a, triSign R p c d a • prod (𝕜 := R) 0 (cur p α i a d) (cur p α i c a) =
        dl R c d • cur p α i a a - cur p α i c d := fun a => by
      rw [cur_zero, triSign_rotate a d c, triSign_left_comm d c a, smul_smul, triSign_mul_self, one_smul, dl_self,
        one_smul]
    have h4 : ∀ a, sgn R (p a) •
        prod (𝕜 := R) 1 (cur p α i c d) (∑ b, prod (𝕜 := R) (-1) (cur p α i a b) (cur p α i b a)) =
          sgn R (p a) • triSign R p c d a • dl R c a • α • cur p α i a d +
            sgn R (p a) • triSign R p c d a • dl R a d •
              ((α + sdim R p) • cur p α i c a - dl R c a • ∑ e, sgn R (p e) • cur p α i e e) +
            dl R c d • sgn R (p a) • cur p α i a a + sgn R (p a) • cur p α i c d := fun a => by
      have h := cur_matrix_mul p α (cur p α i) i 1 c d a a
      rw [Nat.cast_one, sub_self, h1, h2, ite_eq_left rfl] at h
      linear_combination (norm := module) sgn R (p a) • h - sgn R (p a) • h3 a
    simp only [zero_add, Nat.cast_one, ite_true, map_sum, map_smul] at h4 ⊢
    simp only [h4, Finset.sum_add_distrib, sum_sgn_triSign_dl, sum_sgn_triSign_dl', ← Finset.smul_sum, sum_sgn_smul]
    linear_combination (norm := module) two_mul_ratHalf (R := R) • ((α + sdim R p) • cur p α i c d)
  · -- the products `J₍ₙ₊₁₎J` are symmetric up to the sign for the exchange, and those with one more mode vanish
    have h1 : ∀ a, sgn R (p a) • triSign R p c d a • prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (cur p α i a d) (cur p α i c a) =
        prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (cur p α i c a) (cur p α i a d) := fun a => by
      rw [cur_prod, cur_prod, ite_eq_right (Nat.succ_ne_zero n), ite_eq_right (Nat.succ_ne_zero n),
        show triSign R p c d a = triSign R p a d c by rw [triSign_rotate a d c, triSign_left_comm d c a]]
      split_ifs
      · rw [smul_smul, smul_smul, triSign_self_right, dl_self]
        congr 1
        linear_combination (sgn R (p a) * α * dl R c d) * triSign_mul_self (R := R) (p := p) a d c +
          (dl R c a * sgn R (p a)) * dl_mul_triSign (R := R) (p := p) a d c +
            (dl R c a * dl R a d) * sgn_mul_self (R := R) (p a)
      · rw [smul_zero, smul_zero]
    have h2 : ∀ a, sgn R (p a) • prod (𝕜 := R) ((n + 1 + 1 : ℕ) : ℤ) (cur p α i c d)
        (∑ b, prod (𝕜 := R) (-1) (cur p α i a b) (cur p α i b a)) =
          sgn R (p a) • triSign R p c d a • dl R a d •
            ∑ e, prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (cur p α i c e) (cur p α i e a) -
          prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (cur p α i c a) (cur p α i a d) := fun a => by
      rw [cur_matrix_mul, ← h1, show ((n + 1 + 1 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
        ite_eq_right (by omega)]
      simp only [cur_ge_two p α i i _ _ _ _ (show (2 : ℤ) ≤ ((n + 1 + 1 : ℕ) : ℤ) by push_cast; omega), map_zero,
        smul_zero, Finset.sum_const_zero, zero_add, add_zero, smul_sub]
    rw [map_sum, ite_eq_right (by omega)]
    simp only [map_smul, h2, Finset.sum_sub_distrib, sum_sgn_triSign_dl, sub_self, smul_zero]

/-- The operator `(½ str JJ)₍₀₎` of the Sugawara vector in terms of the modes of the currents:
`(½ str JJ)₍₀₎z = ∑_{j ≤ N} ∑ (-1)^{|a|} J^{ab}₍₋₁₋ⱼ₎J^{ba}₍ⱼ₎z`, if the modes `J^{ab}₍ₙ₎` with `n > N` annihilate
`z`. -/
theorem sugawara_prod_zero (i : ℕ) (z : AffineCopies p α) (N : ℕ)
    (h : ∀ (n : ℕ) (a b : I), N < n → prod (𝕜 := R) (n : ℤ) (cur p α i a b) z = 0) :
    prod (𝕜 := R) 0 (sugawara p α i) z = ∑ j ∈ Finset.range (N + 1), ∑ a, sgn R (p a) • ∑ b,
      prod (𝕜 := R) (-1 - (j : ℤ)) (cur p α i a b) (prod (𝕜 := R) (j : ℤ) (cur p α i b a) z) := by
  let G (a b : I) : AffineCopies p α := ∑ j ∈ Finset.range (N + 1),
    prod (𝕜 := R) (-1 - (j : ℤ)) (cur p α i a b) (prod (𝕜 := R) (j : ℤ) (cur p α i b a) z)
  -- the two terms of the operators `(J^{ab}₍₋₁₎J^{ba})₍₀₎` give the same supertrace
  have h1 : ∀ a b, prod (𝕜 := R) 0 (prod (𝕜 := R) (-1) (cur p α i a b) (cur p α i b a)) z =
      G a b + Parity.koszulSign R (p a + p b) (p b + p a) • G b a := fun a b => by
    rw [normal_prod_zero_of_homogeneous (cur_homog p α i a b) (cur_homog p α i b a) z N (fun n hn => h n a b hn)
      fun n hn => h n b a hn, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sugawara, map_smul, LinearMap.smul_apply, Finset.sum_comm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h1, Finset.sum_add_distrib, smul_add,
    supertrace_swap G, ← Finset.smul_sum]
  rw [← two_smul R, smul_smul, two_mul_ratHalf, one_smul]
  exact Finset.sum_congr rfl fun a _ => congrArg _ Finset.sum_comm

/-- **The Sugawara identity** `(½ str JJ)₍₀₎J^{cd} = κ ∂J^{cd}` for the currents. -/
theorem sugawara_prod_zero_cur (i : ℕ) (c d : I) : prod (𝕜 := R) 0 (sugawara p α i) (cur p α i c d) =
    (α + sdim R p) • T (𝕜 := R) (cur p α i c d) := by
  have h (j : ℕ) : prod (𝕜 := R) (0 + (j : ℤ)) (cur p α i c d) (sugawara p α i) =
      if j = 1 then (α + sdim R p) • cur p α i c d else 0 := by rw [zero_add]; exact cur_sugawara p α i c d j
  rw [skew_symmetry (𝕜 := R) 0 (sugawara_even p α i) (cur_homog p α i c d), Parity.koszulSign_even_left, one_smul,
    finiteSum_eq_sum_range (N := 2) fun j hj => by
      rw [h, ite_eq_right (by omega), iterate_map_zero, smul_zero], Finset.sum_range_succ, Finset.sum_range_one, h, h]
  simp [intSign, invFact]

/-- The products of the currents with the derivative of the supertrace of the currents of the same copy:
`J^{cd}₍₂₎(∂ str J) = 2κ δ_{cd}|0⟩`, and the other products with `n ≥ 0` vanish. -/
theorem cur_T_trace (i : ℕ) (c d : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (cur p α i c d) (T (𝕜 := R) (∑ a, sgn R (p a) • cur p α i a a)) =
      (if n = 2 then 2 * ((α + sdim R p) * dl R c d) else 0) • vac (𝕜 := R) := by
  have h : ∀ n : ℕ, prod (𝕜 := R) (n : ℤ) (cur p α i c d) (∑ a, sgn R (p a) • cur p α i a a) =
      (if n = 1 then (α + sdim R p) * dl R c d else 0) • vac (𝕜 := R) := fun n => by
    rcases n with _ | _ | n
    · rw [Nat.cast_zero, zeroMode_supertrace (cur_zero p α i c d), ite_eq_right zero_ne_one, zero_smul]
    · have h1 : ∀ a, sgn R (p a) • prod (𝕜 := R) 1 (cur p α i c d) (cur p α i a a) =
          sgn R (p a) • triSign R p c d a • dl R a d • (α * dl R c a) • vac (𝕜 := R) +
            sgn R (p a) • dl R c d • vac (𝕜 := R) := fun a => by rw [cur_one, dl_self]; module
      simp only [map_sum, map_smul, zero_add, Nat.cast_one, h1, ite_true, Finset.sum_add_distrib, sum_sgn_triSign_dl,
        sum_sgn_smul]
      module
    · rw [map_sum, ite_eq_right (by omega), zero_smul]
      exact Finset.sum_eq_zero fun a _ => by rw [map_smul, cur_ge_two p α i i c d a a (by push_cast; omega), smul_zero]
  rw [prod_T_right, h, map_smul, T_vac, smul_zero, zero_add]
  rcases n with _ | n
  · rw [Nat.cast_zero, Int.cast_zero, zero_smul, ite_eq_right (by omega), zero_smul]
  · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, h, smul_smul]
    by_cases hn : n = 1
    · subst hn; norm_num
    · rw [ite_eq_right hn, ite_eq_right (by omega), mul_zero]

end RectangularW.Super
