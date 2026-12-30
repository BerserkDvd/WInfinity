module

public import VertexAlgebraTools.DifferentialOperators.ArbitraryExponents

/-!
# Matrices of pseudo-differential operators with arbitrary exponents

Let `A` and `H` be matrices of pseudo-differential operators in `n` variables, and let `λ₀, …, λ_{n-1}` be arbitrary
elements of the base ring. Since `∂^λ H ∂^(-λ) = tauVec λ H`, the operator `A ∂^λ` commutes with `H` if
`H A = A (tauVec λ H)`, where `tauVec λ` acts on every matrix element (`MatrixCommutesWith`). For integer exponents this
is the usual commutator (`matrixCommutesWith_intCast`). For matrices of size one this is `Calogero.CommutesWith` in
`VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Calogero
open PsiDS

variable {R : Type*} [CommRing R] {n : ℕ}

section Exponents

variable [Algebra ℚ R] {m : Type*} [Fintype m]

/-- **The matrix of operators `A ∂^λ` commutes with `H`**, that is, `H (A ∂^λ) = (A ∂^λ) H`. Since
`∂^λ B = tauVec λ B ∂^λ` for every operator `B`, this is the equation `H A = A (tauVec λ H)`, where `tauVec λ` acts on
the matrix elements of `H`. -/
def MatrixCommutesWith (H : Matrix m m (MultivarPsiDO n R)) (lam : Fin n → R) (A : Matrix m m (MultivarPsiDO n R)) :
    Prop := H * A = A * H.map (tauVec lam)

/-- An operator that commutes with `-H` commutes with `H`. -/
theorem MatrixCommutesWith.of_neg {H : Matrix m m (MultivarPsiDO n R)} {lam : Fin n → R}
    {A : Matrix m m (MultivarPsiDO n R)} (h : MatrixCommutesWith (-H) lam A) : MatrixCommutesWith H lam A := by
  have h1 : (-H).map (tauVec lam) = -H.map (tauVec lam) := Matrix.ext fun x y => map_neg (tauVec lam) (H x y)
  rw [MatrixCommutesWith, h1, neg_mul, mul_neg, neg_inj] at h
  exact h

/-- For integer exponents `k` the operator `A ∂^k` is a matrix of pseudo-differential operators, and the condition is
that it commutes with `H`. -/
theorem matrixCommutesWith_intCast [DecidableEq m] {H A : Matrix m m (MultivarPsiDO n R)} (k : Fin n → ℤ) :
    MatrixCommutesWith H (fun i => (k i : R)) A ↔ Commute H (A * Matrix.scalar m (xiPow k)) := by
  have h1 : H.map (tauVec fun i => (k i : R)) * Matrix.scalar m (xiPow k) = Matrix.scalar m (xiPow k) * H := by
    ext x y : 2
    rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, xiPow_mul_eq]
  have h2 : Matrix.scalar m (xiPow k) * Matrix.scalar m (xiPow (-k) : MultivarPsiDO n R) = 1 := by
    rw [← map_mul, xiPow_mul_xiPow, add_neg_cancel, xiPow_zero, map_one]
  rw [MatrixCommutesWith, Commute, SemiconjBy, mul_assoc A, ← h1, ← mul_assoc, ← mul_assoc]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have h3 := congrArg (· * Matrix.scalar m (xiPow (-k))) h
  simp only [mul_assoc, h2, mul_one] at h3
  exact h3

end Exponents

end VertexAlgebraTools
