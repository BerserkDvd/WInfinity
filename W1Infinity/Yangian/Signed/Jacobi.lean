module

public import W1Infinity.Yangian.Signed.Defect

/-!
# Elimination of the alternating remainder by Jacobi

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

local notation "P₀" => U (g (none, 1, 0))

local notation "H" => A.satisfies K a b
local notation "v" X:max n:max => U (g (some X, 0, n))
local notation "w" X:max n:max => D (g (some X, 0, n))

local notation "W" => remainder k K f c

/-- A function of three variables that is skew in the first two and symmetric in the last two vanishes. -/
theorem alternating_zero {R A T : Type*} [CommRing R] [Algebra ℚ R]
    [Ring A] [Algebra R A] (t : T → T → T → A)
    (h : ∀ x y z, t x y z = -t y x z)
    (e : ∀ x y z, t x y z = t x z y) (x y z : T) : t x y z = 0 := by
  have u : t x y z = -t x y z := by
    conv_lhs => rw [h x y z, e y x z, h y z x, neg_neg, e z y x, h z x y, e x z y]
  apply cancel_nat (R := R) (n := 2) (by decide)
  rw [Nat.cast_ofNat, two_smul, smul_zero]
  exact eq_neg_iff_add_eq_zero.mp u

/-- Expand the difference of the two nested Lie brackets. -/
theorem lie_difference {A : Type*} [Ring A] (x y z : A) :
    ⁅⁅x, y⁆, z⁆ - ⁅⁅x, z⁆, y⁆ = ⁅x, ⁅y, z⁆⁆ := by
  rw [lie_lie, ← lie_skew ⁅x, z⁆ y, sub_neg_eq_add, sub_add_cancel]

omit [Algebra ℚ k] in
/-- The corresponding difference of brackets of matrix labels. -/
theorem matrix_difference (X Z T : Mat P K) :
    (X*Z-Z*X)*T-T*(X*Z-Z*X) - ((X*T-T*X)*Z-Z*(X*T-T*X)) = X*(Z*T-T*Z)-(Z*T-T*Z)*X :=
  lie_difference X Z T

variable [NeZero K]
include r

/-- The momentum bracket of the remainder. -/
theorem remainder_momentum (X Z : Mat P K) : ⁅P₀, W X Z⁆ = 0 := by
  have z : ⁅P₀, v (X*Z-Z*X) 0⁆ = 0 := by
    rw [Gluing.copy_lie k K, (H).low 1 0 (by decide)]
    simp
  rw [remainder, lie_add, lie_sub, lie_smul, comm_charge k K r, smul_zero, add_zero, z, sub_zero,
    leibniz_lie, lower_reverse k K r, smul_lie, two_one k K r, low_vertical k K,
    Nat.cast_one, neg_one_smul, one_smul, ← (matrix_poles k K r Z).1,
    local_current k K, Nat.add_zero, neg_add_cancel]

/-- Symmetry identity for the remainder under interchange of labels. -/
theorem remainder_symmetry (X Z T : Mat P K) :
    ⁅W X Z, v T 1⁆ = ⁅W X T, v Z 1⁆ := by
  have e (A L : Mat P K) :
      ⁅W X A, v L 1⁆ =
        ⁅⁅w X 1, v A 1⁆, v L 1⁆ - v ((X*A-A*X)*L-L*(X*A-A*X)) 1 := by
    rw [remainder, add_lie, sub_lie, smul_lie, ← lie_skew c,
      comm_charge k K r, neg_zero, smul_zero, add_zero, local_current k K]
  rw [e, e, sub_eq_sub_iff_sub_eq_sub, lie_difference, local_current k K, one_two k K r]
  let l := (U).toLinearMap.comp ((H).matLinear 0 1)
  exact (congrArg l (matrix_difference k K X Z T).symm).trans (map_sub l _ _)

/-- The remainder commutes with the currents `T_{0,1}(T)` of the first copy. -/
theorem remainder_first (X Z T : Mat P K) : ⁅W X Z, v T 1⁆ = 0 := by
  refine alternating_zero (R := P)
    (fun x y z : Mat P K => ⁅W x y, v z 1⁆) ?_ (remainder_symmetry k K r) X Z T
  intro x y z
  rw [remainder_skew k K r x y, neg_lie]

/-- The remainder commutes with the currents `T_{0,0}(T)`. -/
theorem remainder_origin (X Z T : Mat P K) : ⁅W X Z, v T 0⁆ = 0 := by
  have h : ⁅P₀, v T 1⁆ = v T 0 := by
    rw [low_vertical k K, Nat.cast_one, one_smul]
  rw [← h, leibniz_lie, ← lie_skew _ (P₀), remainder_momentum k K r, neg_zero, zero_lie,
    remainder_first k K r, lie_zero, zero_add]

end W1Infinity.DoubleCurrent.LoopShift.Central
