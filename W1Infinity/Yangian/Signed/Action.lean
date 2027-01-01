module

public import W1Infinity.Yangian.Signed.Poles

/-!
# The brackets of `t_{0,1}` of the second copy with the modes of the first copy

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

local notation "p" => (a*b*eps3 K a b)
variable {B : Type*} [Ring B] [Algebra (Poly k) B]
  {f : Bool → (Universal k K →ₐ[Poly k] B)} {c : B} (r : Laws k K f c)
local notation "U" => f false
local notation "D" => f true

local notation "F" => D (g (none, 0, 1))
local notation "P₀" => U (g (none, 1, 0))
local notation "Q" => U (g (none, 1, 2))
local notation "Q₀" => D (g (none, 1, 2))
local notation "H" => A.satisfies K a b
local notation "v" X:max n:max => U (g (some X, 0, n))
local notation "w" X:max n:max => D (g (some X, 0, n))
local notation "A₁" X:max n:max => U (g (some X, 1, n))
local notation "s₀" n:max => U (g (none, 0, n))
local notation "s₁" n:max => D (g (none, 0, n))

/-- The bracket with `t_{1,2}` raises the index on the vertical axis of each copy. -/
theorem high_vertical (i : Bool) (s : Slot P K) (n : ℕ) :
    ⁅f i (g (none, 1, 2)), f i (g (s, 0, n))⁆ = (n:P) • f i (g (s, 0, n+1)) := by
  rw [Gluing.copy_lie k K, (H).vertical, map_smul]

/-- The bracket with `t_{1,0}` lowers the index on the vertical axis of each copy. -/
theorem low_vertical (i : Bool) (s : Slot P K) (n : ℕ) :
    ⁅f i (g (none, 1, 0)), f i (g (s, 0, n+1))⁆ =
      ((n+1:ℕ):P) • f i (g (s, 0, n)) := by
  rw [Gluing.copy_lie k K, (H).low 1 0 (by decide), map_smul]
  simp

/-- The vertical current commutator in all degrees. -/
theorem vertical_comm (i : Bool) (s : Slot P K) (n m : ℕ) :
    ⁅f i (g (none, 0, n)), f i (g (s, 0, m))⁆ = 0 := by
  rw [Gluing.copy_lie k K, (H).scalar_current, map_zero]

/-- The current relation within a single chart. -/
theorem local_current (i : Bool) (X Z : Mat P K) (n m : ℕ) :
    ⁅f i (g (some X, 0, n)), f i (g (some Z, 0, m))⁆ =
      f i (g (some (X*Z-Z*X), 0, n+m)) := by
  rw [Gluing.copy_lie k K, (H).current]

include r

/-- Commutator with the double pole. -/
theorem double_pole_comm (s : Slot P K) (n : ℕ) :
    ⁅⁅F, Q⁆, U (g (s, 0, n))⁆ = 0 := by
  rw [pole_raise k K r, add_lie, vertical_comm k K, smul_lie, ← lie_skew,
    lie_prod, lie_smul, comm_charge k K r, smul_zero, zero_mul, mul_zero, zero_add, zero_add, neg_zero, smul_zero]

/-- Propagate the pole relation by repeated adjoint actions. -/
theorem pole_iterate (s : Slot P K) (n : ℕ)
    (h : ⁅Q, ⁅F, U (g (s, 0, n+1))⁆⁆ = 0) :
    ⁅F, U (g (s, 0, n+2))⁆ = 0 := by
  apply cancel_nat (R := P) (n := n+1) (by omega)
  rw [← lie_smul, ← high_vertical k K, leibniz_lie, double_pole_comm k K r, h, zero_add, smul_zero]

/-- The scalar pole relation at higher indices. -/
theorem scalar_pole_high (n : ℕ) : ⁅F, s₀ (n+2)⁆ = 0 := by
  induction n with
  | zero =>
    apply pole_iterate k K r
    rw [r.scalarPole, lie_smul, comm_charge k K r, smul_zero]
  | succ n ih =>
    apply pole_iterate k K r
    rw [ih, lie_zero]

/-- Commutator of the momentum and the opposite pole. -/
theorem momentum_pole : ⁅F, P₀⁆ = s₁ 2 := by
  have t : P₀ = - (Q₀) - p • (F*c) := by
    rw [r.down, neg_sub, sub_neg_eq_add, add_comm, add_sub_cancel_right]
  rw [t, lie_sub, lie_neg, ← lie_skew (F) (Q₀), neg_neg,
    high_vertical k K, Nat.cast_one, one_smul, lie_smul, lie_prod, lie_self, comm_charge k K r,
    zero_mul, mul_zero, zero_add, smul_zero, sub_zero]

/-- The reverse lowering identity. -/
theorem lower_reverse (s : Slot P K) (n : ℕ) :
    ⁅P₀, D (g (s, 0, n))⁆ = -(n:P) • D (g (s, 0, n+1)) := by
  have t : P₀ = - (Q₀) - p • (F*c) := by
    rw [r.down, neg_sub, sub_neg_eq_add, add_comm, add_sub_cancel_right]
  rw [t, sub_lie, neg_lie, high_vertical k K, smul_lie, ← lie_skew (F*c),
    lie_prod, comm_charge k K r, ← lie_skew _ (F), vertical_comm k K, neg_zero, zero_mul, mul_zero,
    zero_add, neg_zero, smul_zero, sub_zero, neg_smul]

variable [NeZero K]

/-- The matrix pole bracket at higher indices. -/
theorem matrix_pole_high (X : Mat P K) (n : ℕ) : ⁅F, v X (n+2)⁆ = 0 := by
  induction n with
  | zero =>
    apply pole_iterate k K r
    rw [(matrix_poles k K r X).2.2, lie_smul, comm_charge k K r, smul_zero]
  | succ n ih =>
    apply pole_iterate k K r
    rw [ih, lie_zero]

/-- The matrix pole bracket at the origin. -/
theorem matrix_pole_zero (X : Mat P K) : ⁅F, v X 0⁆ = 0 := by
  rw [← (matrix_poles k K r X).1, vertical_comm k K]

/-- The opposite matrix pole bracket on a pair of modes. -/
theorem matrix_pole_pair (X : Mat P K) (n : ℕ) :
    ⁅s₁ n, A₁ X 1⁆ = (n:P) • w X n := by
  have t := congrArg (fun y : B => ⁅y, s₁ n⁆) (matrix_poles k K r X).2.1
  rw [Gluing.copy_lie k K, weight (H), map_smul, neg_lie, ← lie_skew _ (s₁ n), neg_neg] at t
  exact t.symm

/-- The linear matrix pole bracket. -/
theorem matrix_pole_linear (X : Mat P K) : ⁅F, A₁ X 0⁆ = w X 2 := by
  have e : ⁅P₀, A₁ X 1⁆ = A₁ X 0 := by
    rw [Gluing.copy_lie k K, (H).low 1 0 (by decide)]
    simp
  rw [← e, leibniz_lie, momentum_pole k K r, matrix_pole_pair k K r,
    matrix_pole_pair k K r, Nat.cast_one, one_smul, lower_reverse k K r, Nat.cast_one,
    neg_one_smul, Nat.cast_ofNat]
  module

end W1Infinity.DoubleCurrent.LoopShift.Central
