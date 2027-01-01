module

public import W1Infinity.Yangian.Signed.Jacobi

/-!
# Vanishing on the derived algebra of matrix labels

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift.Central
open Parameters
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k : Type*) [Field k] [Algebra ℚ k] (K : ℕ)
local notation "P" => Poly k
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "g" => A.gen K a b
local notation "A₀" => Universal k K

variable {B : Type*} [Ring B] [Algebra (Poly k) B]
  {f : Bool → (Universal k K →ₐ[Poly k] B)} {c : B} (r : Laws k K f c)
local notation "U" => f false
local notation "D" => f true

local notation "H" => A.satisfies K a b
local notation "v" X:max n:max => U (g (some X, 0, n))
local notation "w" X:max n:max => D (g (some X, 0, n))

local notation "β" => form k K
local notation "W" => remainder k K f c

omit [Algebra ℚ k] in
/-- The form is invariant under the adjoint action: `β([X,Z], T) + β(Z, [X,T]) = 0`. -/
theorem form_invariant (X Z T : Mat P K) :
    β (X*Z-Z*X) T + β Z (X*T-T*X) = 0 := by
  simp only [form, sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_mul_comm X Z,
    Matrix.trace_mul_comm X T, Matrix.mul_assoc, Matrix.trace_mul_cycle' Z T X]
  ring

omit [Algebra ℚ k] in
/-- Jacobi relation for the matrix labels. -/
theorem matrix_jacobi (X Z T : Mat P K) :
    (X*Z-Z*X)*T-T*(X*Z-Z*X) + (Z*(X*T-T*X)-(X*T-T*X)*Z) =
      X*(Z*T-T*Z)-(Z*T-T*Z)*X := by
  rw [← matrix_difference k K X Z T, sub_eq_add_neg _ ((X*T-T*X)*Z-Z*(X*T-T*X)), neg_sub]

/-- Linearity of the residual bracket in a matrix label. -/
theorem remainder_linear (T : Mat P K) (d : P) (X : Mat P K) :
    W (d • X) T = d • W X T := by
  have e (m : ℕ) (Z : Mat P K) : g (some (d • Z), 0, m) = d • g (some Z, 0, m) :=
    ((H).matLinear 0 m).map_smul d Z
  rw [remainder, remainder, form, form, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, e, e, map_smul, map_smul, smul_lie, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_add, smul_sub, ← mul_smul]
  congr 2
  ring

/-- Difference between the actual and predicted matrix commutators. -/
def discrepancy (f : Bool → A₀ →ₐ[P] B) (c : B) (T : Mat P K) : Mat P K →ₗ[P] B where
  toFun X := remainder k K f c X T
  map_add' X Z := remainder_add_left k K X Z T
  map_smul' d X := remainder_linear k K T d X

variable [NeZero K]
include r

/-- The residual bracket is invariant under the matrix action. -/
theorem remainder_invariant (X Z T : Mat P K) :
    W (X*Z-Z*X) T + W Z (X*T-T*X) = 0 := by
  have e : ⁅v X 0, w Z 1⁆ = w (X*Z-Z*X) 1 := by
    rw [← (matrix_poles k K r X).1, local_current k K]
  have j : v ((X*Z-Z*X)*T-T*(X*Z-Z*X)) 0 + v (Z*(X*T-T*X)-(X*T-T*X)*Z) 0 =
      v (X*(Z*T-T*Z)-(Z*T-T*Z)*X) 0 := by
    let l := (U).toLinearMap.comp ((H).matLinear 0 0)
    exact (map_add l _ _).symm.trans (congrArg l (matrix_jacobi k K X Z T))
  have q : ⁅v X 0, W Z T⁆ = 0 := by rw [← lie_skew, remainder_origin k K r, neg_zero]
  rw [remainder, lie_add, lie_smul, comm_charge k K r, smul_zero, add_zero,
    lie_sub, leibniz_lie, e, local_current k K, local_current k K] at q
  rw [remainder, remainder, add_add_add_comm, ← add_smul, form_invariant, zero_smul, add_zero,
    ← add_sub_add_comm, j]
  exact q

/-- Evaluate the residual bracket on a commutator. -/
theorem remainder_commutator (X Z T : Mat P K) : W (X*Z-Z*X) T = 0 := by
  refine alternating_zero (R := P)
    (fun x y z : Mat P K => W (x*y-y*x) z) ?_ ?_ X Z T
  · intro x y z
    let l := discrepancy k K f c z
    exact (congrArg l (neg_sub (y*x) (x*y)).symm).trans (map_neg l _)
  intro x y z
  have t := remainder_invariant k K r x y z
  rw [remainder_skew k K r y, ← sub_eq_add_neg] at t
  exact sub_eq_zero.mp t

end W1Infinity.DoubleCurrent.LoopShift.Central
