module

public import W1Infinity.Yangian.Signed.Contraction

/-!
# The diagonal central term at opposite first matrix modes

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

local notation "F" => D (g (none, 0, 1))
local notation "P₀" => U (g (none, 1, 0))

local notation "H" => A.satisfies K a b
local notation "v" X:max n:max => U (g (some X, 0, n))
local notation "w" X:max n:max => D (g (some X, 0, n))

local notation "δ" => eps3 K a b

local notation "M" n:max X:max Z:max => U (mixed a b (g) n X Z)

variable [NeZero K]
include r

/-- The bracket of `t_{0,1}` of the second copy with the right-hand side of the matrix equation of (A3) in the first
copy, for `n = 2` and two equal labels. -/
theorem mixed_diagonal (X : Mat P K) :
    ⁅F, M 2 X X⁆ = (-(2:P)*b*(δ*(X*X).trace+a*X.trace*X.trace)) • c := by
  have zero (j l : ℕ) : g (some 0, j, l) = 0 := ((H).matLinear j l).map_zero
  have e (Z : Mat P K) : ⁅F, v Z 1⁆ = (b*Z.trace) • c := (matrix_poles k K r Z).2.2
  simp only [mixed, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show 2-1 = (1:ℕ) from rfl, Nat.sub_self, sub_self, zero,
    map_add, map_sub, map_smul, map_zero, lie_add, lie_sub, lie_smul, lie_zero,
    omega_right k K r, omega_left k K r, e, zero_mul, mul_zero, one_mul, mul_one,
    Matrix.trace_add, smul_zero, add_zero]
  have hv : (2:P) * rat (P) (1/2) = 1 := by
    rw [mul_comm]
    simpa only [one_div, Nat.cast_ofNat] using inv_nat (P) (n := 2) (by decide)
  rw [Nat.cast_ofNat, mul_assoc (δ) 2, hv, mul_one]
  module

/-- Twice the bracket of `T_{0,1}(X)` of the second copy with `T_{0,1}(X)` of the first copy is the bracket in
`mixed_diagonal`. -/
theorem double_diagonal (X : Mat P K) :
    (2:P) • ⁅w X 1, v X 1⁆ = ⁅F, M 2 X X⁆ := by
  have t : ⁅w X 1, v X 2⁆ = 0 := by
    rw [one_two k K r, sub_self]
    exact (map_zero (((U).toLinearMap).comp ((H).matLinear 0 1)))
  have z := congrArg (fun x : B => ⁅P₀, x⁆) t
  rw [leibniz_lie, lower_reverse k K r, smul_lie, low_vertical k K, lie_smul,
    mixed_row k K r, lie_zero, Nat.cast_one, neg_one_smul, neg_add_eq_zero] at z
  simpa only [one_add_one_eq_two, Nat.cast_ofNat] using z.symm

/-- The diagonal bracket at the first index. -/
theorem first_diagonal (X : Mat P K) :
    ⁅w X 1, v X 1⁆ = -(b*(δ*(X*X).trace+a*X.trace*X.trace)) • c := by
  apply cancel_nat (R := P) (n := 2) (by decide)
  rw [Nat.cast_ofNat, double_diagonal k K r, mixed_diagonal k K r]
  module

omit r [NeZero K] in
/-- Invariant trace form governing the central extension. -/
def form (X Z : Mat P K) : P := b*(δ*(X*Z).trace+a*X.trace*Z.trace)

omit r [NeZero K] in
/-- The difference between the pole bracket and the expected central term. -/
def remainder (f : Bool → A₀ →ₐ[P] B) (c : B) (X Z : Mat P K) : B :=
  ⁅f true (g (some X, 0, 1)), f false (g (some Z, 0, 1))⁆ -
    f false (g (some (X*Z-Z*X), 0, 0)) + form k K X Z • c

local notation "β" => form k K
local notation "W" => remainder k K f c

omit r [NeZero K] [Algebra ℚ k] in
/-- The form is symmetric. -/
theorem form_comm (X Z : Mat P K) : β X Z = β Z X := by
  rw [form, form, Matrix.trace_mul_comm, mul_right_comm a]

omit [NeZero K] r in
/-- Additivity of the remainder in its first argument. -/
theorem remainder_add_left (X Z T : Mat P K) : W (X+Z) T = W X T + W Z T := by
  simp only [remainder, form, Matrix.trace_add, add_mul, mul_add, add_smul,
    add_sub_add_comm, show ∀ m x y, g (some (x+y), 0, m) = g (some x, 0, m) + g (some y, 0, m)
      from fun m => ((H).matLinear 0 m).map_add, map_add, add_lie]
  abel

omit [NeZero K] r in
/-- Additivity of the remainder in its second argument. -/
theorem remainder_add_right (X Z T : Mat P K) : W X (Z+T) = W X Z + W X T := by
  simp only [remainder, form, Matrix.trace_add, add_mul, mul_add, add_smul,
    add_sub_add_comm, show ∀ m x y, g (some (x+y), 0, m) = g (some x, 0, m) + g (some y, 0, m)
      from fun m => ((H).matLinear 0 m).map_add, map_add, lie_add]
  abel

/-- The remainder on two equal labels. -/
theorem remainder_self (X : Mat P K) : W X X = 0 := by
  have zero : g (some 0, 0, 0) = 0 := ((H).matLinear 0 0).map_zero
  rw [remainder, first_diagonal k K r, sub_self, zero, map_zero, sub_zero, form, neg_smul, neg_add_cancel]

/-- Skew symmetry of the remainder. -/
theorem remainder_skew (X Z : Mat P K) : W X Z = -W Z X := by
  have t := remainder_self k K r (X+Z)
  rw [remainder_add_left, remainder_add_right, remainder_add_right,
    remainder_self k K r, remainder_self k K r, zero_add, add_zero] at t
  exact eq_neg_of_add_eq_zero_left t

end W1Infinity.DoubleCurrent.LoopShift.Central
