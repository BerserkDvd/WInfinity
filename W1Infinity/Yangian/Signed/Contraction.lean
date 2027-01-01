module

public import W1Infinity.Yangian.Signed.Action

/-!
# Action on the quadratic contraction terms in (A3)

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

variable {B : Type*} [Ring B] [Algebra (Poly k) B]
  {f : Bool → (Universal k K →ₐ[Poly k] B)} {c : B} (r : Laws k K f c)
local notation "U" => f false
local notation "D" => f true

local notation "F" => D (g (none, 0, 1))

local notation "H" => A.satisfies K a b
local notation "v" X:max n:max => U (g (some X, 0, n))
local notation "w" X:max n:max => D (g (some X, 0, n))
local notation "A₁" X:max n:max => U (g (some X, 1, n))

local notation "O" m:max n:max X:max Z:max => U (omegaPair (g) m n X Z)
local notation "M" n:max X:max Z:max => U (mixed a b (g) n X Z)
local notation "I" i:max j:max => Matrix.single i j (1:P)

/-- Evaluate the contraction in a label of a current. -/
theorem contract_label (X Z : Mat P K) :
    (∑ i : Fin K, ∑ j : Fin K, (Z * I j i).trace • v (X * I i j) 0) = v (X*Z) 0 := by
  let l := (U).toLinearMap.comp ((H).matLinear 0 0)
  change (∑ i : Fin K, ∑ j : Fin K, (Z * I j i).trace • l (X * I i j)) = l (X * Z)
  simp only [← map_smul, ← map_sum, ← mul_smul_comm, ← Finset.mul_sum]
  have e : (∑ i : Fin K, ∑ j : Fin K, (Z * I j i).trace • I i j) = Z := by
    apply Eq.trans _ (Matrix.matrix_eq_sum_single Z).symm
    simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, Matrix.smul_single,
      smul_eq_mul, mul_one]
  rw [e]

variable [NeZero K]
include r

/-- The matrix contraction at the zero mode. -/
theorem omega_zero (X Z : Mat P K) : ⁅F, O 0 0 X Z⁆ = 0 := by
  simp only [omegaPair, map_sum, map_mul, lie_sum, lie_prod, matrix_pole_zero k K r,
    zero_mul, mul_zero, zero_add, Finset.sum_const_zero]

/-- Evaluate the contraction on the right. -/
theorem omega_right (X Z : Mat P K) : ⁅F, O 0 1 X Z⁆ = b • (v (X*Z) 0 * c) := by
  have e (L T : Mat P K) : ⁅F, v L 0 * v T 1⁆ = b • ((T.trace • v L 0) * c) := by
    rw [lie_prod, matrix_pole_zero k K r, (matrix_poles k K r T).2.2, zero_mul, zero_add,
      mul_smul_comm, smul_mul_assoc, mul_smul]
  simp only [omegaPair, map_sum, map_mul, lie_sum, e, ← Finset.smul_sum, ← Finset.sum_mul]
  rw [contract_label k K]

/-- Evaluate the contraction on the left. -/
theorem omega_left (X Z : Mat P K) : ⁅F, O 1 0 X Z⁆ = b • (v (Z*X) 0 * c) := by
  have e (L T : Mat P K) : ⁅F, v L 1 * v T 0⁆ = b • ((L.trace • v T 0) * c) := by
    rw [lie_prod, matrix_pole_zero k K r, (matrix_poles k K r L).2.2, mul_zero, add_zero,
      smul_mul_assoc, smul_mul_assoc, r.comm, mul_smul]
  simp only [omegaPair, map_sum, map_mul, lie_sum, e, ← Finset.smul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm, contract_label k K]

/-- The mixed relation with one index equal to one. -/
theorem mixed_one (X Z : Mat P K) :
    ⁅F, M 1 X Z⁆ = w (X*Z-Z*X) 1 := by
  simp only [mixed, Finset.sum_range_one, Nat.sub_self, map_add, map_sub, map_smul,
    lie_add, lie_sub, lie_smul, matrix_pole_pair k K r, matrix_pole_zero k K r, omega_zero k K r,
    smul_zero, sub_zero, add_zero, Nat.cast_one, one_smul]

/-- The mixed relation along a row. -/
theorem mixed_row (X Z : Mat P K) (n : ℕ) :
    ⁅w X 2, v Z n⁆ = ⁅F, M n X Z⁆ := by
  have comm : ⁅A₁ X 0, v Z n⁆ = M n X Z := by
    rw [Gluing.copy_lie k K]
    exact congrArg (U) (sub_eq_zero.mp ((H) (.matrix n X Z)))
  rw [← matrix_pole_linear k K r, lie_lie, comm]
  have e : ⁅A₁ X 0, ⁅F, v Z n⁆⁆ = 0 := by
    match n with
    | 0 => rw [matrix_pole_zero k K r, lie_zero]
    | 1 => rw [(matrix_poles k K r Z).2.2, lie_smul, comm_charge k K r, smul_zero]
    | n+2 => rw [matrix_pole_high k K r, lie_zero]
  rw [e, sub_zero]

/-- `T_{0,2}(X)` of the second copy and `T_{0,1}(Z)` of the first copy have the bracket `T_{0,1}([X,Z])` of the second
copy. -/
theorem two_one (X Z : Mat P K) : ⁅w X 2, v Z 1⁆ = w (X*Z-Z*X) 1 := by
  rw [mixed_row k K r, mixed_one k K r]

/-- `T_{0,1}(X)` of the second copy and `T_{0,2}(Z)` of the first copy have the bracket `T_{0,1}([X,Z])` of the first
copy. -/
theorem one_two (X Z : Mat P K) : ⁅w X 1, v Z 2⁆ = v (X*Z-Z*X) 1 := by
  have h : ⁅v Z 2, w X 1⁆ = v (Z*X-X*Z) 1 :=
    two_one k K (reverse_laws k K r) Z X
  rw [← lie_skew, h]
  change -U ((H).matLinear 0 1 (Z*X-X*Z)) = U ((H).matLinear 0 1 (X*Z-Z*X))
  rw [← map_neg, ← map_neg, neg_sub]

end W1Infinity.DoubleCurrent.LoopShift.Central
