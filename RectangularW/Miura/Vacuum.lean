module

public import RectangularW.Miura.Operator
public import VertexAlgebraTools.OperatorProducts.VacuumFunctional

import VertexAlgebraTools.Basic.EvenAlgebras

/-!
# The vacuum expectation value on the copies of the affine vertex algebra

`copiesVacExp α` is the vacuum expectation value on the copies of the affine vertex algebra of `𝔤𝔩(I)`: the only
linear functional that is one on the vacuum and vanishes on the image of the creation modes of all currents
(`copiesVacExp_unique`). It also vanishes on the images of the following modes.

* The zero modes of the currents (`copiesVacExp_cur_zero`). So the functional is invariant under `𝔤𝔩(I)`.
* The modes `Uₛ₍ₙ₎` with `n < s - 1` of the coefficients of the matrix Miura operator (`copiesVacExp_miura_of_lt`), in
  particular the creation modes of `U₁, U₂, …` (`copiesVacExp_miura`). The reason is that the `Uₛ` are combinations of
  normally ordered products of currents and their derivatives.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I]

section Currents

variable (α : R)

/-- **The vacuum expectation value** on the copies of the affine vertex algebra of `𝔤𝔩(I)`: the linear functional that
is one on the vacuum and vanishes on the image of the creation modes of all currents. -/
def copiesVacExp : AffineCopies I α →ₗ[R] R := voaVacExp (IsLie.copies (J := ℕ) (currentOPE_isLie (I := I) α))

/-- The vacuum expectation value of the vacuum is one. -/
theorem copiesVacExp_vac : copiesVacExp (I := I) α (vac (𝕜 := R)) = 1 := voaVacExp_vac _

/-- The vacuum expectation value vanishes on the image of the creation modes of the currents. -/
theorem copiesVacExp_cur (i : ℕ) (a b : I) (r : ℕ) (v : AffineCopies I α) :
    copiesVacExp α (prod (𝕜 := R) (-1 - (r : ℤ)) (cur α i a b) v) = 0 := voaVacExp_gen _ (i, a, b) r v

/-- The vacuum expectation value is the only functional with these two properties. -/
theorem copiesVacExp_unique {ε : AffineCopies I α →ₗ[R] R} (h1 : ε (vac (𝕜 := R)) = 1)
    (h2 : ∀ (i : ℕ) (a b : I) (r : ℕ) (v : AffineCopies I α),
      ε (prod (𝕜 := R) (-1 - (r : ℤ)) (cur α i a b) v) = 0) : ε = copiesVacExp α :=
  voaVacExp_unique _ h1 fun ⟨i, a, b⟩ => h2 i a b

/-- The vacuum expectation value vanishes on the images of the zero modes of the currents. -/
theorem copiesVacExp_cur_zero (i : ℕ) (a b : I) (v : AffineCopies I α) :
    copiesVacExp α (prod (𝕜 := R) 0 (cur α i a b) v) = 0 :=
  voaVacExp_zero_mode _ (a := (i, a, b)) (fun c => ite_self (c := i = c.1) (0 : R)) v

end Currents

variable [Fintype I]

/-- The vacuum expectation value vanishes on the image of the modes `Uₛ₍ₙ₎` with `n < s - 1`. -/
theorem copiesVacExp_miura_of_lt (α : R) (L : ℕ) {s : ℕ} {n : ℤ} (h : n < (s : ℤ) - 1) (a b : I)
    (v : AffineCopies I α) : copiesVacExp α (prod (𝕜 := R) n (miura α L s a b) v) = 0 := by
  have h0 : ∀ (n : ℤ) (a b : I) (v : AffineCopies I α), n < -1 →
      copiesVacExp α (prod (𝕜 := R) n (dl R a b • vac (𝕜 := R)) v) = 0 := fun n a b v hn => by
    rw [map_smul, LinearMap.smul_apply, vac_prod_ne _ _ (by omega), smul_zero, map_zero]
  induction L generalizing s a b n v with
  | zero =>
    cases s with
    | zero => rw [miura_zero]; exact h0 n a b v (by push_cast at h; omega)
    | succ s => rw [miura_zero_succ, map_zero, LinearMap.zero_apply, map_zero]
  | succ L ih =>
    cases s with
    | zero => rw [miura_zero]; exact h0 n a b v (by push_cast at h; omega)
    | succ s =>
      push_cast at h
      have h1 : ∀ e, copiesVacExp α
          (prod (𝕜 := R) n (prod (𝕜 := R) (-1) (cur α L a e) (miura α L s e b)) v) = 0 := fun e => by
        rw [normal_formula]
        refine finiteSum_mem (LinearMap.ker (copiesVacExp (I := I) α)) fun j => ?_
        rw [LinearMap.mem_ker, map_add, copiesVacExp_cur, zero_add, ih (by omega)]
      rw [miura_succ, map_sub, map_add, map_sum, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, map_sub, map_add, map_sum, map_smul,
        ih (s := s + 1) (by push_cast; omega), prod_T_left, map_smul, ih (by omega), smul_zero, smul_zero, sub_zero,
        zero_add]
      exact Finset.sum_eq_zero fun e _ => h1 e

/-- The vacuum expectation value vanishes on the image of the creation modes of the coefficients `U₁, U₂, …` of the
Miura operator, and on the image of the creation modes of the derivatives of all coefficients. -/
theorem copiesVacExp_miura (α : R) (L : ℕ) {s r : ℕ} (h : 0 < s + r) (a b : I) (v : AffineCopies I α) :
    copiesVacExp α (prod (𝕜 := R) (-1 - (r : ℤ)) (miura α L s a b) v) = 0 :=
  copiesVacExp_miura_of_lt α L (by omega) a b v

end RectangularW
