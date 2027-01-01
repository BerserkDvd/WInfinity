module

public import W1Infinity.Yangian.Signed.Invariant

/-!
# The first mixed matrix bracket including the central term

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

local notation "v" X:max n:max => U (g (some X, 0, n))
local notation "w" X:max n:max => D (g (some X, 0, n))

local notation "I" i:max j:max => Matrix.single i j (1:P)
local notation "β" => form k K
local notation "W" => remainder k K f c

/-- A linear map on matrices that vanishes on commutators is a multiple of the trace. -/
theorem matrix_trace_factor {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {n : ℕ} [NeZero n]
    (l : Mat R n →ₗ[R] A) (e : ∀ x y, l (x*y-y*x) = 0) (X : Mat R n) :
    l X = X.trace • l (Matrix.single 0 0 1) := by
  have cycle (x y : Mat R n) : l (x*y) = l (y*x) := by
    have h := e x y
    rw [map_sub, sub_eq_zero] at h
    exact h
  have diag (i : Fin n) (d : R) :
      l (Matrix.single i i d) = d • l (Matrix.single 0 0 1) := by
    have t := cycle (Matrix.single i 0 d) (Matrix.single 0 i 1)
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, one_mul] at t
    rw [t, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have off (i j : Fin n) (d : R) (h : j ≠ i) : l (Matrix.single i j d) = 0 := by
    have t := cycle (Matrix.single i 0 d) (Matrix.single 0 j 1)
    rw [Matrix.single_mul_single_same, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ h,
      map_zero] at t
    exact t
  conv_lhs => rw [Matrix.matrix_eq_sum_single X, map_sum]
  rw [Matrix.trace, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, Finset.sum_eq_single i]
  · exact diag _ _
  · exact fun j _ h => off i j _ h
  simp

variable [NeZero K]
include r

/-- The residual bilinear form vanishes. -/
theorem remainder_zero (X Z : Mat P K) : W X Z = 0 := by
  have t (x z : Mat P K) : W x z = x.trace • W (I 0 0) z :=
    matrix_trace_factor (discrepancy k K f c z) (fun u y => remainder_commutator k K r u y z) x
  rw [t X Z, remainder_skew k K r, t Z, remainder_self k K r, smul_zero, neg_zero, smul_zero]

/-- The first signed current bracket including the central correction. -/
theorem first_bracket (X Z : Mat P K) :
    ⁅w X 1, v Z 1⁆ = v (X*Z-Z*X) 0 - β X Z • c := by
  have t := remainder_zero k K r X Z
  rw [remainder, add_eq_zero_iff_eq_neg] at t
  rw [sub_eq_add_neg, ← t, add_sub_cancel]

end W1Infinity.DoubleCurrent.LoopShift.Central
