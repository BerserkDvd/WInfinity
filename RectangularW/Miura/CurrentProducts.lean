module

public import RectangularW.Miura.Operator

import VertexAlgebraTools.Basic.LowPoles
import VertexAlgebraTools.Basic.EvenAlgebras
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The operator products of the field of weight one

Let `Uₛ = miura α L s` be the coefficients of the matrix Miura operator with `L` factors. The products of `U₁` with all
`Uₛ` are linear:

`U₁^{ab}₍₀₎ Uₛ^{cd} = δ_{cb} Uₛ^{ad} - δ_{ad} Uₛ^{cb}`   (`miura_one_prod_zero`),

`U₁^{ab}₍ₙ₊₁₎ U_{r+n+1}^{cd} = (-α)ⁿ [L - r]ₙ₊₁ (α δ_{ad} U_r^{cb} + δ_{ab} U_r^{cd})`   (`miura_one_prod_succ`),

where `[x]ₖ = x(x-1)⋯(x-k+1)`, and `U₁₍ₙ₎Uₛ = 0` for `n > s` (`miura_one_prod_of_lt`). So `U₁` gives currents of `𝔤𝔩(I)`
with the form `L(α tr(xy) + tr(x) tr(y))`. With the coefficients on the other side of the derivatives these are the
formulas of Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §3 and Appendix B.

*Proof.* Induction on `L` with the recursion `miura_succ`. The new current commutes with the old fields, and the modes
`U₁₍ₙ₎` act on a normally ordered product by the commutator formula.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-- `[x + 1]ₙ₊₁ = [x]ₙ₊₁ + (n + 1) [x]ₙ`. -/
theorem descPoch_add_one_succ {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    descPoch (x + 1) (n + 1) = descPoch x (n + 1) + (n + 1) * descPoch x n := by
  rw [descPoch_succ_left, add_sub_cancel_right, descPoch_succ]; ring

/-- The commutator of the modes of two currents of the same copy:
`[J^{ab}₍ₘ₎, J^{cd}₍ₙ₎] = δ_{cb} J^{ad}₍ₘ₊ₙ₎ - δ_{ad} J^{cb}₍ₘ₊ₙ₎ + m δ_{m+n,0} (α δ_{cb} δ_{ad} + δ_{ab} δ_{cd})`. -/
theorem cur_comm {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] (α : R) (i : ℕ) (a b c d : I)
    (m n : ℤ) (x : AffineCopies I α) :
    prod (𝕜 := R) m (cur α i a b) (prod (𝕜 := R) n (cur α i c d) x) =
      prod (𝕜 := R) n (cur α i c d) (prod (𝕜 := R) m (cur α i a b) x) +
        (dl R c b • prod (𝕜 := R) (m + n) (cur α i a d) x - dl R a d • prod (𝕜 := R) (m + n) (cur α i c b) x) +
        if m + n = 0 then ((m : R) * (α * (dl R c b * dl R a d) + dl R a b * dl R c d)) • x else 0 := by
  rw [comm_double_pole fun k hk => cur_ge_two α i i a b c d (by exact_mod_cast hk), cur_zero, cur_one]
  congr 1
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  · rw [map_smul, LinearMap.smul_apply, smul_smul]
    split_ifs with h
    · rw [h, zero_sub, vac_neg_one]
    · rw [vac_prod_ne _ _ (by omega), smul_zero]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] (α : R)

/-- The modes `U₁₍ₙ₎`, `n ≥ 0`, on the fields `Uₛ₊₁` with one more factor of the Miura operator. -/
private theorem miura_one_prod_step (L s n : ℕ) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (miura α (L + 1) 1 a b) (miura α (L + 1) (s + 1) c d) =
      prod (𝕜 := R) (n : ℤ) (miura α L 1 a b) (miura α L (s + 1) c d) +
        ∑ e, prod (𝕜 := R) (-1) (cur α L c e) (prod (𝕜 := R) (n : ℤ) (miura α L 1 a b) (miura α L s e d)) -
        α • T (𝕜 := R) (prod (𝕜 := R) (n : ℤ) (miura α L 1 a b) (miura α L s c d)) -
        (α * n) • prod (𝕜 := R) (n - 1 : ℤ) (miura α L 1 a b) (miura α L s c d) +
        (dl R c b • ∑ e, prod (𝕜 := R) (n - 1 : ℤ) (cur α L a e) (miura α L s e d) -
          prod (𝕜 := R) (n - 1 : ℤ) (cur α L c b) (miura α L s a d)) +
        if n = 1 then (α * dl R c b) • miura α L s a d + dl R a b • miura α L s c d else 0 := by
  have hJ : ∀ e : I, prod (𝕜 := R) (n : ℤ) (cur α L a b) (prod (𝕜 := R) (-1) (cur α L c e) (miura α L s e d)) =
      dl R c b • prod (𝕜 := R) (n - 1 : ℤ) (cur α L a e) (miura α L s e d) -
        dl R a e • prod (𝕜 := R) (n - 1 : ℤ) (cur α L c b) (miura α L s e d) +
        if n = 1 then (α * (dl R c b * dl R a e) + dl R a b * dl R c e) • miura α L s e d else 0 := fun e => by
    rw [cur_comm, cur_miura α le_rfl, map_zero, zero_add, ← sub_eq_add_neg]
    congr 1
    by_cases h : n = 1
    · subst h
      rw [ite_eq_left (by norm_num), ite_eq_left rfl, Nat.cast_one, Int.cast_one, one_mul]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  have hJT : prod (𝕜 := R) (n : ℤ) (cur α L a b) (T (𝕜 := R) (miura α L s c d)) = 0 := by
    rw [prod_T_right, cur_miura α le_rfl, map_zero, zero_add]
    rcases n with _ | n
    · simp
    · rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, cur_miura α le_rfl, smul_zero]
  have hU : ∀ e : I, prod (𝕜 := R) (n : ℤ) (miura α L 1 a b) (prod (𝕜 := R) (-1) (cur α L c e) (miura α L s e d)) =
      prod (𝕜 := R) (-1) (cur α L c e) (prod (𝕜 := R) (n : ℤ) (miura α L 1 a b) (miura α L s e d)) := fun e =>
    (cur_miura_comm α le_rfl 1 c e a b (-1) n _).symm
  have h1 : miura α (L + 1) 1 a b = miura α L 1 a b + cur α L a b := by
    rw [miura_one, miura_one, Finset.sum_range_succ]
  have hd : ∀ y : I → AffineCopies I α, ∑ e, (if n = 1 then (α * (dl R c b * dl R a e) + dl R a b * dl R c e) • y e
      else 0) = if n = 1 then (α * dl R c b) • y a + dl R a b • y c else 0 := fun y => by
    split_ifs with h
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, sum_dl_smul]
    · exact Finset.sum_const_zero
  rw [h1, map_add, LinearMap.add_apply, miura_succ]
  simp only [map_add, map_sub, map_sum, map_smul, hJ, hJT, hU, cur_miura α le_rfl, prod_T_right,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul, hd]
  module

/-- The zero modes of `U₁` act on the matrix indices of `Uₛ` by the adjoint action. -/
theorem miura_one_prod_zero (L s : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (miura α L 1 a b) (miura α L s c d) =
      dl R c b • miura α L s a d - dl R a d • miura α L s c b := by
  induction L generalizing s c d with
  | zero =>
    rw [miura_zero_succ, map_zero, LinearMap.zero_apply]
    rcases s with _ | s
    · rw [miura_zero, miura_zero, smul_comm, sub_self]
    · rw [miura_zero_succ, miura_zero_succ, smul_zero, smul_zero, sub_self]
  | succ L ih =>
    rcases s with _ | s
    · rw [miura_zero, miura_zero, miura_zero, map_smul, prod_vac_nonneg _ _ le_rfl, smul_zero, smul_comm, sub_self]
    · have h := miura_one_prod_step α L s 0 a b c d
      simp only [Nat.cast_zero, ih, mul_zero, zero_smul, sub_zero, zero_sub] at h
      rw [h, ite_eq_right (by omega), miura_succ, miura_succ]
      simp only [map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_dl_smul']
      module

/-- The product of `U₁` and `Uₛ` has no poles of order larger than `s + 1`. -/
theorem miura_one_prod_of_lt (L : ℕ) {s n : ℕ} (h : s < n) (a b c d : I) :
    prod (𝕜 := R) (n : ℤ) (miura α L 1 a b) (miura α L s c d) = 0 := by
  induction L generalizing s n c d with
  | zero => rw [miura_zero_succ, map_zero, LinearMap.zero_apply]
  | succ L ih =>
    rcases s with _ | s
    · rw [miura_zero, map_smul, prod_vac_nonneg _ _ (by omega), smul_zero]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [miura_one_prod_step, ih h, ite_eq_right (by omega)]
      simp only [ih (by omega : s < n.succ), show ((n.succ : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring,
        ih (by omega : s < n), cur_miura α le_rfl, map_zero, Finset.sum_const_zero, smul_zero, add_zero, sub_zero]

/-- The poles of order `n + 2` in the product of `U₁` and `U_{r+n+1}`. -/
theorem miura_one_prod_succ (L r n : ℕ) (a b c d : I) :
    prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (miura α L 1 a b) (miura α L (r + n + 1) c d) =
      ((-α) ^ n * descPoch ((L : R) - r) (n + 1)) •
        ((α * dl R a d) • miura α L r c b + dl R a b • miura α L r c d) := by
  induction L generalizing r n c d with
  | zero =>
    rw [miura_zero_succ, map_zero, LinearMap.zero_apply]
    rcases r with _ | r
    · rw [Nat.cast_zero, sub_self, descPoch_succ_left, zero_mul, mul_zero, zero_smul]
    · rw [miura_zero_succ, miura_zero_succ, smul_zero, smul_zero, add_zero, smul_zero]
  | succ L ih =>
    -- the mode `n` of `U₁` and the double pole of the current
    have h1 : -((α * ((n + 1 : ℕ) : R)) • prod (𝕜 := R) (n : ℤ) (miura α L 1 a b) (miura α L (r + n) c d)) +
        (if n + 1 = 1 then (α * dl R c b) • miura α L (r + n) a d + dl R a b • miura α L (r + n) c d else 0) =
        ((-α) ^ n * ((n + 1) * descPoch ((L : R) - r) n)) •
          ((α * dl R a d) • miura α L r c b + dl R a b • miura α L r c d) := by
      rcases n with _ | n
      · rw [Nat.cast_zero, miura_one_prod_zero, ite_eq_left rfl, pow_zero, descPoch_zero]
        push_cast
        module
      · rw [← add_assoc, ih, ite_eq_right (by omega)]
        push_cast
        module
    -- the terms with the current `J_L` and with the derivative
    have h2 : ∑ e, prod (𝕜 := R) (-1) (cur α L c e)
          (prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (miura α L 1 a b) (miura α L (r + n) e d)) -
        α • T (𝕜 := R) (prod (𝕜 := R) ((n + 1 : ℕ) : ℤ) (miura α L 1 a b) (miura α L (r + n) c d)) =
        ((-α) ^ n * descPoch (((L + 1 : ℕ) : R) - r) (n + 1)) •
          ((α * dl R a d) • (miura α (L + 1) r c b - miura α L r c b) +
            dl R a b • (miura α (L + 1) r c d - miura α L r c d)) := by
      rcases r with _ | r
      · simp only [miura_one_prod_of_lt α L (by omega : 0 + n < n + 1), miura_zero, map_zero, smul_zero, sub_self,
          Finset.sum_const_zero, add_zero]
      · simp only [show r + 1 + n = r + n + 1 by omega, ih, miura_succ, map_smul, map_add, Finset.sum_add_distrib,
          ← Finset.smul_sum]
        push_cast
        rw [add_sub_add_right_eq_sub]
        module
    have h3 : descPoch (((L + 1 : ℕ) : R) - r) (n + 1) =
        descPoch ((L : R) - r) (n + 1) + (n + 1) * descPoch ((L : R) - r) n := by
      rw [← descPoch_add_one_succ]; push_cast; congr 1; ring
    rw [miura_one_prod_step, ih, add_sub_assoc, h2, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring]
    simp only [cur_miura α le_rfl, Finset.sum_const_zero, smul_zero, sub_self, add_zero]
    rw [sub_eq_add_neg, add_assoc, h1, h3]
    module

end RectangularW
