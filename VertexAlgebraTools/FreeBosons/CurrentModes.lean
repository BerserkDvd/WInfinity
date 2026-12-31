module

public import VertexAlgebraTools.Basic.Homomorphisms

import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Modes of a free current

A vector `a` of a vertex superalgebra is a current of level `κ` (`IsCurrent a κ`) if `a₍₀₎a = 0`, `a₍₁₎a = κ|0⟩` and
`a₍ₖ₎a = 0` for `k ≥ 2`. The image of a current under a homomorphism is a current of the same level (`IsCurrent.map`).
For algebras without odd vectors this file contains the following products.

* `IsCurrent.comm_int`: the commutators of the modes, `[a₍ₘ₎, a₍ₙ₎] = m κ δ_{m+n,0}`.
* The products `a₍ₙ₎x`, `n ≥ 0`, for the derivatives `x = Ta, T²a` and for the normally ordered words
  `x = aa, aaa, a Ta`, in most cases only for `n ≤ 3`. For example `a₍₂₎Ta = 2κ|0⟩` (`IsCurrent.two_T`) and
  `a₍₁₎(aaa) = 3κ aa` (`IsCurrent.one_cube`).
* Some products of these words with each other: `(aa)₍₃₎(aa) = 2κ²|0⟩` (`IsCurrent.sq_three_sq`), `(aa)₍ₙ₎(aaa) = 0` for
  `n ≥ 4` (`IsCurrent.sq_ge_cube`) and `(aaa)₍₅₎(aaa) = 6κ³|0⟩` (`IsCurrent.cube_five_cube`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

section Current

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- `a(z)a(w) ~ κ/(z-w)²`. -/
structure IsCurrent (a : V) (κ : R) : Prop where
  zero : prod (𝕜 := R) 0 a a = 0
  one : prod (𝕜 := R) 1 a a = κ • vac (𝕜 := R)
  ge_two : ∀ k : ℕ, 2 ≤ k → prod (𝕜 := R) (k : ℤ) a a = 0

/-- **The image of a current** under a homomorphism of vertex superalgebras is a current of the same level. -/
theorem IsCurrent.map {W : Type*} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] (f : VertexAlgHom R V W)
    {a : V} {κ : R} (h : IsCurrent (R := R) a κ) : IsCurrent (R := R) (f a) κ where
  zero := by rw [← f.map_prod, h.zero, map_zero]
  one := by rw [← f.map_prod, h.one, map_smul, f.map_vac]
  ge_two k hk := by rw [← f.map_prod, h.ge_two k hk, map_zero]

end Current

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V]

namespace IsCurrent

variable {a : V} {κ : R} (h : IsCurrent a κ)

include h

/-- The commutator `[a₍ₘ₎, a₍ₙ₎] = m κ δ_{m+n,0}` for all integers `m`, `n`. -/
theorem comm_int (m n : ℤ) (x : V) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n a x) = prod (𝕜 := R) n a (prod (𝕜 := R) m a x) +
      if m + n = 0 then ((m : R) * κ) • x else 0 := by
  have e0 : prod (𝕜 := R) ((0 : ℕ) : ℤ) a a = 0 := h.zero
  have e1 : prod (𝕜 := R) ((1 : ℕ) : ℤ) a a = κ • vac (𝕜 := R) := h.one
  rw [comm_formula, finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [h.ge_two j hj, map_zero, LinearMap.zero_apply, smul_zero], Finset.sum_range_succ,
    Finset.sum_range_one, e0, e1, map_zero, LinearMap.zero_apply, smul_zero, zero_add,
    genChoose_one_right, map_smul, LinearMap.smul_apply]
  congr 1
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, hmn, Nat.cast_one, zero_sub, vac_neg_one, smul_smul]
  · rw [ite_eq_right hmn, vac_prod_ne _ _ (by push_cast; omega), smul_zero, smul_zero]

/-- The modes `a₍ₘ₎` and `a₍ₙ₎` commute if `m + n ≠ 0`. -/
theorem comm_int_ne {m n : ℤ} (hmn : m + n ≠ 0) (x : V) :
    prod (𝕜 := R) m a (prod (𝕜 := R) n a x) = prod (𝕜 := R) n a (prod (𝕜 := R) m a x) := by
  rw [h.comm_int, ite_eq_right hmn, add_zero]

/-- `[a₍ₘ₎, a₍ₙ₎] = m κ δ_{m+n,0}` for `m ≥ 0`. -/
theorem comm (m : ℕ) (n : ℤ) (x : V) :
    prod (𝕜 := R) (m : ℤ) a (prod (𝕜 := R) n a x) =
      prod (𝕜 := R) n a (prod (𝕜 := R) (m : ℤ) a x) +
        if (m : ℤ) + n = 0 then ((m : R) * κ) • x else 0 := by
  rw [h.comm_int, Int.cast_natCast]

theorem comm_ne {m : ℕ} {n : ℤ} (hmn : (m : ℤ) + n ≠ 0) (x : V) :
    prod (𝕜 := R) (m : ℤ) a (prod (𝕜 := R) n a x) =
      prod (𝕜 := R) n a (prod (𝕜 := R) (m : ℤ) a x) := h.comm_int_ne hmn x

theorem one_neg_one (x : V) : prod (𝕜 := R) 1 a (prod (𝕜 := R) (-1) a x) =
    prod (𝕜 := R) (-1) a (prod (𝕜 := R) 1 a x) + κ • x := by
  have e := h.comm 1 (-1) x
  rw [ite_eq_left (by norm_num)] at e
  simpa using e

theorem two_neg_one (x : V) : prod (𝕜 := R) 2 a (prod (𝕜 := R) (-1) a x) =
    prod (𝕜 := R) (-1) a (prod (𝕜 := R) 2 a x) := h.comm_ne (m := 2) (n := -1) (by norm_num) x

theorem three_neg_one (x : V) : prod (𝕜 := R) 3 a (prod (𝕜 := R) (-1) a x) =
    prod (𝕜 := R) (-1) a (prod (𝕜 := R) 3 a x) := h.comm_ne (m := 3) (n := -1) (by norm_num) x

theorem zero_neg_one (x : V) : prod (𝕜 := R) 0 a (prod (𝕜 := R) (-1) a x) =
    prod (𝕜 := R) (-1) a (prod (𝕜 := R) 0 a x) := h.comm_ne (m := 0) (n := -1) (by norm_num) x

theorem two : prod (𝕜 := R) 2 a a = 0 := h.ge_two 2 (le_refl 2)

theorem three : prod (𝕜 := R) 3 a a = 0 := h.ge_two 3 (by norm_num)

/-! ### Derivatives of the current -/

theorem zero_T : prod (𝕜 := R) 0 a (T (𝕜 := R) a) = 0 := by
  rw [prod_T_right, h.zero, map_zero]; simp

theorem one_T : prod (𝕜 := R) 1 a (T (𝕜 := R) a) = 0 := by
  rw [prod_T_right, h.one, map_smul, T_vac, smul_zero, sub_self, h.zero, smul_zero, add_zero]

/-- For a current `a` of level `κ` the product `a₍₂₎(Ta)` is `2κ|0⟩`. -/
theorem two_T : prod (𝕜 := R) 2 a (T (𝕜 := R) a) = (2 * κ) • vac (𝕜 := R) := by
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  rw [prod_T_right, h.two, map_zero, zero_add, e, h.one, smul_smul]
  push_cast; rfl

theorem three_T : prod (𝕜 := R) 3 a (T (𝕜 := R) a) = 0 := by
  have e : (3 : ℤ) - 1 = 2 := by norm_num
  rw [prod_T_right, h.three, map_zero, zero_add, e, h.two, smul_zero]

theorem one_TT : prod (𝕜 := R) 1 a (T (𝕜 := R) (T (𝕜 := R) a)) = 0 := by
  rw [prod_T_right, h.one_T, map_zero, zero_add, sub_self, h.zero_T, smul_zero]

theorem two_TT : prod (𝕜 := R) 2 a (T (𝕜 := R) (T (𝕜 := R) a)) = 0 := by
  have e : (2 : ℤ) - 1 = 1 := by norm_num
  rw [prod_T_right, h.two_T, map_smul, T_vac, smul_zero, zero_add, e, h.one_T, smul_zero]

theorem three_TT : prod (𝕜 := R) 3 a (T (𝕜 := R) (T (𝕜 := R) a)) = (6 * κ) • vac (𝕜 := R) := by
  have e : (3 : ℤ) - 1 = 2 := by norm_num
  rw [prod_T_right, h.three_T, map_zero, zero_add, e, h.two_T, smul_smul]
  congr 1
  push_cast; ring

/-! ### Quadratic and cubic words -/

theorem one_sq : prod (𝕜 := R) 1 a (prod (𝕜 := R) (-1) a a) = (2 * κ) • a := by
  rw [h.one_neg_one, h.one, map_smul, prod_neg_one_vac]; module

theorem two_sq : prod (𝕜 := R) 2 a (prod (𝕜 := R) (-1) a a) = 0 := by
  rw [h.two_neg_one, h.two, map_zero]

theorem three_sq : prod (𝕜 := R) 3 a (prod (𝕜 := R) (-1) a a) = 0 := by
  rw [h.three_neg_one, h.three, map_zero]

/-- For a current `a` of level `κ` the product `a₍₁₎(aaa)` is `3κ aa`. Here `aa` and `aaa` are the normally ordered
products `a₍₋₁₎a` and `a₍₋₁₎(a₍₋₁₎a)`. -/
theorem one_cube : prod (𝕜 := R) 1 a (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) =
    (3 * κ) • prod (𝕜 := R) (-1) a a := by
  rw [h.one_neg_one, h.one_sq, map_smul]; module

theorem two_cube : prod (𝕜 := R) 2 a (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) = 0 := by
  rw [h.two_neg_one, h.two_sq, map_zero]

theorem three_cube : prod (𝕜 := R) 3 a (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) = 0 := by
  rw [h.three_neg_one, h.three_sq, map_zero]

theorem one_mul_T : prod (𝕜 := R) 1 a (prod (𝕜 := R) (-1) a (T (𝕜 := R) a)) =
    κ • T (𝕜 := R) a := by
  rw [h.one_neg_one, h.one_T, map_zero, zero_add]

theorem two_mul_T : prod (𝕜 := R) 2 a (prod (𝕜 := R) (-1) a (T (𝕜 := R) a)) = (2 * κ) • a := by
  rw [h.two_neg_one, h.two_T, map_smul, prod_neg_one_vac]

theorem three_mul_T : prod (𝕜 := R) 3 a (prod (𝕜 := R) (-1) a (T (𝕜 := R) a)) = 0 := by
  rw [h.three_neg_one, h.three_T, map_zero]

/-- `T(aa) = 2 a Ta`. -/
theorem T_sq : T (𝕜 := R) (prod (𝕜 := R) (-1) a a) =
    (2 : R) • prod (𝕜 := R) (-1) a (T (𝕜 := R) a) := by
  -- `a₍₋₂₎a = (Ta)₍₋₁₎a` and `a₍₋₁₎Ta` differ by `T` of nonnegative products
  have h1 : prod (𝕜 := R) (-1) (T (𝕜 := R) a) a = prod (𝕜 := R) (-1) a (T (𝕜 := R) a) := by
    rw [skew_formula]
    have h2 : ∀ j : ℕ, 1 ≤ j → (intSign R (-1 + 1 + j) * invFact R j) •
        ((T (𝕜 := R))^[j]) (prod (𝕜 := R) (-1 + j) a (T (𝕜 := R) a)) = 0 := by
      intro j hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hv : ∃ c : R, prod (𝕜 := R) (-1 + ((i + 1 : ℕ) : ℤ)) a (T (𝕜 := R) a) =
          c • vac (𝕜 := R) := by
        have e : (-1 : ℤ) + ((i + 1 : ℕ) : ℤ) = (i : ℕ) := by push_cast; ring
        rw [e]
        rcases i with _ | _ | _ | i
        · exact ⟨0, by rw [zero_smul]; exact h.zero_T⟩
        · exact ⟨0, by rw [zero_smul]; exact h.one_T⟩
        · exact ⟨_, h.two_T⟩
        · refine ⟨0, ?_⟩
          rw [prod_T_right, h.ge_two _ (by omega), map_zero, zero_add]
          have e2 : (((i + 1 + 1 + 1 : ℕ) : ℤ)) - 1 = ((i + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [e2, h.ge_two _ (by omega), smul_zero, zero_smul]
      obtain ⟨c, hc⟩ := hv
      have hT : ∀ i : ℕ, ((T (𝕜 := R))^[i + 1]) (c • vac (𝕜 := R) (V := V)) = 0 := by
        intro i
        induction i with
        | zero => rw [Function.iterate_one, map_smul, T_vac, smul_zero]
        | succ i ih => rw [Function.iterate_succ_apply', ih, map_zero]
      rw [hc, hT, smul_zero]
    rw [finiteSum_eq_sum_range h2, Finset.sum_range_one]
    have e : intSign R (-1 + 1 + ((0 : ℕ) : ℤ)) = 1 := by simp [intSign]
    rw [e, invFact_zero, one_mul, one_smul]
    simp
  rw [T_prod, h1, two_smul]

/-! ### Products of the powers of the current -/

theorem ge_two_mul {k : ℕ} (hk : 2 ≤ k) {x : V} (hx : prod (𝕜 := R) (k : ℤ) a x = 0) :
    prod (𝕜 := R) (k : ℤ) a (prod (𝕜 := R) (-1) a x) = 0 := by
  rw [h.comm_ne (by omega), hx, map_zero]

theorem ge_two_sq {k : ℕ} (hk : 2 ≤ k) :
    prod (𝕜 := R) (k : ℤ) a (prod (𝕜 := R) (-1) a a) = 0 := h.ge_two_mul hk (h.ge_two k hk)

theorem ge_two_cube {k : ℕ} (hk : 2 ≤ k) :
    prod (𝕜 := R) (k : ℤ) a (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) = 0 :=
  h.ge_two_mul hk (h.ge_two_sq hk)

theorem zero_sq : prod (𝕜 := R) 0 a (prod (𝕜 := R) (-1) a a) = 0 := by
  rw [h.zero_neg_one, h.zero, map_zero]

theorem zero_cube : prod (𝕜 := R) 0 a (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) = 0 := by
  rw [h.zero_neg_one, h.zero_sq, map_zero]

/-- For a current `a` of level `κ` the product `(aa)₍₃₎(aa)` is `2κ²|0⟩`. Here `aa` is the normally ordered product
`a₍₋₁₎a`. -/
theorem sq_three_sq : prod (𝕜 := R) 3 (prod (𝕜 := R) (-1) a a) (prod (𝕜 := R) (-1) a a) =
    (2 * κ ^ 2) • vac (𝕜 := R) := by
  rw [normal_formula, finiteSum_eq_sum_range (N := 2) fun j hj => ?_, Finset.sum_range_succ,
    Finset.sum_range_one]
  · have e0 : prod (𝕜 := R) (3 + ((0 : ℕ) : ℤ)) a (prod (𝕜 := R) (-1) a a) = 0 := h.three_sq
    have e1 : prod (𝕜 := R) (3 + ((1 : ℕ) : ℤ)) a (prod (𝕜 := R) (-1) a a) = 0 :=
      h.ge_two_sq (k := 4) (by norm_num)
    have e2 : prod (𝕜 := R) ((0 : ℕ) : ℤ) a (prod (𝕜 := R) (-1) a a) = 0 := h.zero_sq
    have e3 : prod (𝕜 := R) ((1 : ℕ) : ℤ) a (prod (𝕜 := R) (-1) a a) = (2 * κ) • a := h.one_sq
    have e4 : (3 : ℤ) - 1 - ((1 : ℕ) : ℤ) = 1 := by norm_num
    rw [e0, e1, e2, e3, map_zero, map_zero, map_zero, zero_add, zero_add, zero_add, e4, map_smul,
      h.one, smul_smul]
    congr 1; ring
  · have e : (3 : ℤ) + j = ((3 + j : ℕ) : ℤ) := by push_cast; rfl
    rw [e, h.ge_two_sq (by omega), h.ge_two_sq hj, map_zero, map_zero, add_zero]

/-- For a current `a` the products `(aa)₍ₙ₎(aaa)` with `n ≥ 4` are zero. Here `aa` and `aaa` are the normally ordered
products `a₍₋₁₎a` and `a₍₋₁₎(a₍₋₁₎a)`. -/
theorem sq_ge_cube {n : ℕ} (hn : 4 ≤ n) : prod (𝕜 := R) (n : ℤ) (prod (𝕜 := R) (-1) a a)
    (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) = 0 := by
  rw [normal_formula]
  refine finiteSum_eq_zero fun j => ?_
  have e : (n : ℤ) + j = ((n + j : ℕ) : ℤ) := by push_cast; rfl
  rw [e, h.ge_two_cube (by omega), map_zero, zero_add]
  rcases j with _ | _ | j
  · rw [Nat.cast_zero, h.zero_cube, map_zero]
  · have e1 : (n : ℤ) - 1 - ((0 + 1 : ℕ) : ℤ) = ((n - 2 : ℕ) : ℤ) := by omega
    have e2 : prod (𝕜 := R) ((0 + 1 : ℕ) : ℤ) a (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) =
      (3 * κ) • prod (𝕜 := R) (-1) a a := h.one_cube
    rw [e1, e2, map_smul, h.ge_two_sq (by omega), smul_zero]
  · rw [h.ge_two_cube (by omega), map_zero]

/-- `(aaa)₍₅₎(aaa) = 6κ³|0⟩`. -/
theorem cube_five_cube : prod (𝕜 := R) 5 (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a))
    (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) = (6 * κ ^ 3) • vac (𝕜 := R) := by
  have e5 : ∀ j : ℕ, prod (𝕜 := R) (5 + (j : ℤ)) (prod (𝕜 := R) (-1) a a)
      (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) = 0 := fun j => by
    have e : (5 : ℤ) + j = ((5 + j : ℕ) : ℤ) := by push_cast; rfl
    rw [e, h.sq_ge_cube (by omega)]
  rw [normal_formula, finiteSum_eq_sum_range (N := 2) fun j hj => ?_, Finset.sum_range_succ,
    Finset.sum_range_one]
  · have e2 : prod (𝕜 := R) ((0 : ℕ) : ℤ) a
      (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) = 0 := h.zero_cube
    have e3 : prod (𝕜 := R) ((1 : ℕ) : ℤ) a (prod (𝕜 := R) (-1) a (prod (𝕜 := R) (-1) a a)) =
      (3 * κ) • prod (𝕜 := R) (-1) a a := h.one_cube
    have e4 : (5 : ℤ) - 1 - ((1 : ℕ) : ℤ) = 3 := by norm_num
    rw [e5, e5, e2, e3, map_zero, map_zero, map_zero, zero_add, zero_add, zero_add, e4, map_smul,
      h.sq_three_sq, smul_smul]
    congr 1; ring
  · rw [e5, h.ge_two_cube hj, map_zero, map_zero, add_zero]

end IsCurrent

end VertexAlgebraTools
