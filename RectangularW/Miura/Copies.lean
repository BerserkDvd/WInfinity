module

public import VertexAlgebraTools.OperatorProducts.Copies
public import VertexAlgebraTools.OperatorProducts.EvenAffineGl

import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis

/-!
# Copies of the affine vertex algebra of `𝔤𝔩(I)`

`AffineCopies I α` is the vertex algebra of countably many commuting copies of the affine vertex algebra of `𝔤𝔩(I)`
with the form `α tr(xy) + tr(x) tr(y)`. The vector `cur α i a b` is the current of the matrix unit `E_ab` in the copy
`i`. The products of the currents are `cur_zero`, `cur_one` and `cur_ge_two`.

With this form the current of the identity matrix has the level `K(α + K)`, where `K` is the number of elements of `I`.
It is the form for which the coefficients of a product of the operators `α∂ - J` close under operator products, see
Gaiotto, Rapčák and Zhou, arXiv:2309.16929, §3, and Eberhardt and Procházka, arXiv:1910.00041, §3.1.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### Copies of the affine vertex algebra of `𝔤𝔩(I)` -/

section Affine

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]

/-- The currents of `𝔤𝔩(I)` with the form `α tr(xy) + tr(x) tr(y)`. -/
abbrev currentOPE (I : Type*) [DecidableEq I] (α : R) : LinearOPE R (I × I) := evenGlOPE I α 1

/-- The operator products of the currents satisfy skew-symmetry and the Jacobi identity. -/
theorem currentOPE_isLie (α : R) : IsLie (currentOPE I α) := glOPE_isLie _ α 1

variable [Algebra ℚ R]

/-- Countably many commuting copies of the affine vertex algebra of `𝔤𝔩(I)` with the form `α tr(xy) + tr(x) tr(y)`. -/
abbrev AffineCopies (I : Type*) [DecidableEq I] (α : R) : Type _ := (copies ℕ (currentOPE I α)).Voa

/-- The current of the matrix unit `E_ab` in the copy `i`. -/
def cur (α : R) (i : ℕ) (a b : I) : AffineCopies I α := Voa.gen _ (i, (a, b))

variable (α : R)

/-- The simple pole of two currents of the same copy: `J(x)₍₀₎J(y) = J([x, y])`. -/
theorem cur_zero (i : ℕ) (a b c d : I) :
    prod (𝕜 := R) 0 (cur α i a b) (cur α i c d) = dl R c b • cur α i a d - dl R a d • cur α i c b := by
  rw [cur, cur, (gen_hasOPE (copies ℕ (currentOPE I α))).zero, copies_lin_self, copies_simple_self,
    show (currentOPE I α).simple (a, b) (c, d) = 0 from rfl, zero_smul, add_zero, Finsupp.linearCombination_mapDomain,
    linComb_evenGlOPE]
  rfl

/-- The double pole of two currents of the same copy: `J(x)₍₁₎J(y) = α tr(xy) + tr(x) tr(y)`. -/
theorem cur_one (i : ℕ) (a b c d : I) : prod (𝕜 := R) 1 (cur α i a b) (cur α i c d) =
    (α * (dl R c b * dl R a d) + dl R a b * dl R c d) • vac (𝕜 := R) := by
  rw [cur, cur, (gen_hasOPE (copies ℕ (currentOPE I α))).one, copies_double_self, evenGlOPE_double, one_mul]

/-- Two currents have no poles of higher order. -/
theorem cur_ge_two (i j : ℕ) (a b c d : I) {n : ℤ} (hn : 2 ≤ n) :
    prod (𝕜 := R) n (cur α i a b) (cur α j c d) = 0 :=
  (gen_hasOPE (copies ℕ (currentOPE I α))).ge_two _ _ n hn

/-- The currents of different copies commute. -/
theorem cur_ne {i j : ℕ} (h : i ≠ j) (a b c d : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (cur α i a b) (cur α j c d) = 0 := by
  have h' := gen_hasOPE (copies ℕ (currentOPE I α))
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, cur, cur, h'.zero, copies_lin_ne h, copies_simple_ne h, map_zero, zero_smul, add_zero]
  · rw [zero_add, Nat.cast_one, cur, cur, h'.one, copies_double_ne h, zero_smul]
  · exact cur_ge_two α i j a b c d (by push_cast; omega)

/-- The products of two currents of the same copy. -/
theorem cur_prod (i : ℕ) (a b c d : I) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (cur α i a b) (cur α i c d) =
    if n = 0 then dl R c b • cur α i a d - dl R a d • cur α i c b
    else if n = 1 then (α * (dl R c b * dl R a d) + dl R a b * dl R c d) • vac (𝕜 := R) else 0 := by
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, cur_zero, ite_eq_left rfl]
  · rw [zero_add, Nat.cast_one, cur_one, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [cur_ge_two _ _ _ _ _ _ _ (by push_cast; omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end Affine

end RectangularW
