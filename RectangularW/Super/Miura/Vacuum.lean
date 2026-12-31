module

public import RectangularW.Super.Miura.Operator
public import VertexAlgebraTools.OperatorProducts.VacuumFunctional

/-!
# The vacuum expectation value on the copies of the affine vertex superalgebra

Let `p` be the parities of the elements of a set `I` of matrix indices. `copiesVacExp p α` is the vacuum expectation
value on the copies of the affine vertex superalgebra of `𝔤𝔩(I)`: the only linear functional that is one on the vacuum
and vanishes on the image of the creation modes of all currents `J^{ab} = (-1)^{|b|} E_ab` (`copiesVacExp_unique`). It
also vanishes on the odd vectors (`copiesVacExp_odd`) and on the images of the following modes.

* The zero modes of the currents (`copiesVacExp_cur_zero`). So the functional is invariant under `𝔤𝔩(I)`.
* The modes `Uₛ₍ₙ₎` with `n < s - 1` of the coefficients of the matrix Miura operator (`copiesVacExp_miura_of_lt`), in
  particular the creation modes of `U₁, U₂, …` (`copiesVacExp_miura`). The reason is that the `Uₛ` are combinations of
  normally ordered products of currents and their derivatives.

For even indices this is the functional of `RectangularW.Miura.Vacuum`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R I : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq I] (p : I → Parity) (α : R)

/-- **The vacuum expectation value** on the copies of the affine vertex superalgebra of `𝔤𝔩(I)`: the linear functional
that is one on the vacuum and vanishes on the image of the creation modes of all currents. -/
def copiesVacExp : AffineCopies p α →ₗ[R] R := voaVacExp (IsLie.copies (J := ℕ) (currentOPE_isLie p α))

/-- The vacuum expectation value of the vacuum is one. -/
theorem copiesVacExp_vac : copiesVacExp p α (vac (𝕜 := R)) = 1 := voaVacExp_vac _

/-- The vacuum expectation value vanishes on the image of the creation modes of the currents. -/
theorem copiesVacExp_cur (i : ℕ) (a b : I) (r : ℕ) (v : AffineCopies p α) :
    copiesVacExp p α (prod (𝕜 := R) (-1 - (r : ℤ)) (cur p α i a b) v) = 0 := by
  rw [cur, signedCurrent, map_smul, LinearMap.smul_apply, map_smul, copiesVacExp, voaVacExp_gen, smul_zero]

/-- The vacuum expectation value is the only functional with these two properties. -/
theorem copiesVacExp_unique {ε : AffineCopies p α →ₗ[R] R} (h1 : ε (vac (𝕜 := R)) = 1)
    (h2 : ∀ (i : ℕ) (a b : I) (r : ℕ) (v : AffineCopies p α),
      ε (prod (𝕜 := R) (-1 - (r : ℤ)) (cur p α i a b) v) = 0) : ε = copiesVacExp p α :=
  voaVacExp_unique _ h1 fun ⟨i, a, b⟩ r v => by
    have h : Voa.gen _ (i, a, b) = sgn R (p b) • cur p α i a b := by
      rw [cur, signedCurrent, smul_smul, sgn_mul_self, one_smul]
    rw [h, map_smul, LinearMap.smul_apply, map_smul, h2, smul_zero]

/-- The vacuum expectation value vanishes on the images of the zero modes of the currents. -/
theorem copiesVacExp_cur_zero (i : ℕ) (a b : I) (v : AffineCopies p α) :
    copiesVacExp p α (prod (𝕜 := R) 0 (cur p α i a b) v) = 0 := by
  rw [cur, signedCurrent, map_smul, LinearMap.smul_apply, map_smul, copiesVacExp,
    voaVacExp_zero_mode _ (a := (i, a, b)) (fun c => ite_self (c := i = c.1) (0 : R)), smul_zero]

/-- The vacuum expectation value of an odd vector is zero. -/
theorem copiesVacExp_odd (v : AffineCopies p α) : copiesVacExp p α (proj (𝕜 := R) Parity.odd v) = 0 :=
  voaVacExp_odd _ v

instance : IsEvenFunctional (copiesVacExp p α) := ⟨copiesVacExp_odd p α⟩

variable [Fintype I]

/-- The vacuum expectation value vanishes on the image of the modes `Uₛ₍ₙ₎` with `n < s - 1`. -/
theorem copiesVacExp_miura_of_lt (L : ℕ) {s : ℕ} {n : ℤ} (h : n < (s : ℤ) - 1) (a b : I) (v : AffineCopies p α) :
    copiesVacExp p α (prod (𝕜 := R) n (miura p α L s a b) v) = 0 := by
  have h0 : ∀ (n : ℤ) (a b : I) (v : AffineCopies p α), n < -1 →
      copiesVacExp p α (prod (𝕜 := R) n (dl R a b • vac (𝕜 := R)) v) = 0 := fun n a b v hn => by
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
      have h1 : ∀ e, copiesVacExp p α
          (prod (𝕜 := R) n (prod (𝕜 := R) (-1) (cur p α L a e) (miura p α L s e b)) v) = 0 := fun e => by
        rw [borcherds_iterate (𝕜 := R) v (-1) n (cur_homog p α L a e) (miura_homog p α L s e b)]
        refine finiteSum_mem (LinearMap.ker (copiesVacExp p α)) fun j => ?_
        rw [LinearMap.mem_ker, map_smul, map_sub, map_smul, copiesVacExp_cur, ih (by omega), smul_zero, sub_zero,
          smul_zero]
      simp only [miura_succ, map_sub, map_add, map_sum, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, prod_T_left, h1, ih (s := s + 1) (n := n) (by push_cast; omega),
        ih (s := s) (n := n - 1) (by omega), smul_zero, Finset.sum_const_zero, add_zero, sub_zero]

/-- The vacuum expectation value vanishes on the image of the creation modes of the coefficients `U₁, U₂, …` of the
Miura operator, and on the image of the creation modes of the derivatives of all coefficients. -/
theorem copiesVacExp_miura (L : ℕ) {s r : ℕ} (h : 0 < s + r) (a b : I) (v : AffineCopies p α) :
    copiesVacExp p α (prod (𝕜 := R) (-1 - (r : ℤ)) (miura p α L s a b) v) = 0 :=
  copiesVacExp_miura_of_lt p α L (by omega) a b v

end RectangularW.Super
