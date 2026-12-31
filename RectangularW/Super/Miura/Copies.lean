module

public import VertexAlgebraTools.OperatorProducts.SignedAffineGl

import VertexAlgebraTools.OperatorProducts.AffineGlAndPairsBasis

/-!
# Copies of the affine vertex superalgebra of `𝔤𝔩(I)` for even and odd indices

Let `p` be the parities of the elements of a set `I` of matrix indices. `AffineCopies p α` is the vertex superalgebra of
countably many commuting copies of the affine vertex superalgebra of `𝔤𝔩(I)` with the form
`α str(xy) + str(x) str(y)`. If `E_ab` is the current of the matrix unit with the indices `a, b` in the copy `i`, then

`cur p α i a b = J^{ab} = (-1)^{|b|} E_ab`.

In this normalization, which is that of `VertexAlgebraTools.OperatorProducts.SignedAffineGl`, products of matrices of
fields contain no signs. The operator products contain one sign, `σ(a,b,c) = (-1)^{|a||b| + |b||c| + |c||a|}`
(`triSign`):

`J^{ab}₍₀₎J^{cd} = σ(a,b,c) (δ_cb J^{ad} - δ_ad J^{cb})`   (`cur_zero`),

`J^{ab}₍₁₎J^{cd} = (α σ(a,b,c) δ_cb δ_ad + δ_ab δ_cd) |0⟩`   (`cur_one`),

and there are no poles of higher order (`cur_ge_two`). Let `K₁` be the number of the even indices and `K₂` the number of
the odd ones. With this form the current of the identity matrix has the level `(K₁ - K₂)(α + K₁ - K₂)`. It is the form
for which the coefficients of a product of the operators `α∂ - J` close under operator products, see Rapčák,
arXiv:1910.00031, §4. For even indices this is the vertex algebra of `RectangularW.Miura.Copies`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]

/-- The currents of `𝔤𝔩(I)` for the parities `p` of the indices, with the form `α str(xy) + str(x) str(y)`. -/
abbrev currentOPE (p : I → Parity) (α : R) : LinearOPE R (I × I) := glOPE p α 1

/-- The operator products of the currents satisfy skew-symmetry and the Jacobi identity. -/
theorem currentOPE_isLie (p : I → Parity) (α : R) : IsLie (currentOPE p α) := glOPE_isLie _ α 1

variable [Algebra ℚ R]

/-- Countably many commuting copies of the affine vertex superalgebra of `𝔤𝔩(I)` for the parities `p` of the indices,
with the form `α str(xy) + str(x) str(y)`. -/
abbrev AffineCopies (p : I → Parity) (α : R) : Type _ := (copies ℕ (currentOPE p α)).Voa

/-- The current `J^{ab} = (-1)^{|b|} E_ab` in the copy `i`. -/
def cur (p : I → Parity) (α : R) (i : ℕ) (a b : I) : AffineCopies p α :=
  signedCurrent R p (fun x => Voa.gen _ (i, x)) a b

variable (p : I → Parity) (α : R)

/-- The currents `E_ab` of one copy. -/
private theorem hasOPE_cur (i : ℕ) : HasOPE (currentOPE p α) fun x => Voa.gen (copies ℕ (currentOPE p α)) (i, x) :=
  hasOPE_copy (gen_hasOPE _) i

/-- The current with the indices `a, b` has the parity `|a| + |b|`. -/
theorem cur_homog (i : ℕ) (a b : I) : proj (𝕜 := R) (p a + p b) (cur p α i a b) = cur p α i a b :=
  signedCurrent_homog (hasOPE_cur p α i) a b

/-- The simple pole of two currents of the same copy. -/
theorem cur_zero (i : ℕ) (a b c d : I) : prod (𝕜 := R) 0 (cur p α i a b) (cur p α i c d) =
    triSign R p a b c • (dl R c b • cur p α i a d - dl R a d • cur p α i c b) :=
  signedCurrent_zero (hasOPE_cur p α i) a b c d

/-- The double pole of two currents of the same copy. -/
theorem cur_one (i : ℕ) (a b c d : I) : prod (𝕜 := R) 1 (cur p α i a b) (cur p α i c d) =
    (α * (triSign R p a b c * (dl R c b * dl R a d)) + dl R a b * dl R c d) • vac (𝕜 := R) := by
  rw [cur, cur, signedCurrent_one (hasOPE_cur p α i), one_mul]

/-- The currents of different copies commute. -/
theorem cur_ne {i j : ℕ} (h : i ≠ j) (a b c d : I) (n : ℕ) :
    prod (𝕜 := R) (n : ℤ) (cur p α i a b) (cur p α j c d) = 0 := signedCurrent_ne (gen_hasOPE _) h a b c d n

/-- Two currents have no poles of higher order. -/
theorem cur_ge_two (i j : ℕ) (a b c d : I) {n : ℤ} (hn : 2 ≤ n) :
    prod (𝕜 := R) n (cur p α i a b) (cur p α j c d) = 0 := by
  by_cases h : i = j
  · subst h; exact signedCurrent_ge_two (hasOPE_cur p α i) a b c d hn
  · lift n to ℕ using by omega
    exact cur_ne p α h a b c d n

/-- The products of two currents of the same copy. -/
theorem cur_prod (i : ℕ) (a b c d : I) (n : ℕ) : prod (𝕜 := R) (n : ℤ) (cur p α i a b) (cur p α i c d) =
    if n = 0 then triSign R p a b c • (dl R c b • cur p α i a d - dl R a d • cur p α i c b)
    else if n = 1 then
      (α * (triSign R p a b c * (dl R c b * dl R a d)) + dl R a b * dl R c d) • vac (𝕜 := R) else 0 := by
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, cur_zero, ite_eq_left rfl]
  · rw [zero_add, Nat.cast_one, cur_one, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [cur_ge_two _ _ _ _ _ _ _ _ (by push_cast; omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end RectangularW.Super
