module

public import W1Infinity.Yangian.Signed.Rows

/-!
# The signed affine Lie brackets for all polynomial labels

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

local notation "δ" => eps3 K a b

local notation "u" x:max n:max => U (g (x, 0, n))

local notation "κ" => levelForm k K
local notation "V" => current k K f

/-- The current commutator for nonnegative indices. -/
theorem current_nonneg (x : Slot P K) {m : ℤ} (h : 0 ≤ m) : V x m = u x m.toNat := by
  rw [current, ite_eq_left h]

/-- Interchanging two currents reverses the bracket. -/
theorem current_antisym (x y : Slot P K) (m : ℤ) (h : 0 ≤ m) :
    ⁅V y 0, V x m⁆ = -⁅V x 0, V y m⁆ := by
  rw [current_zero, current_zero, current_nonneg k K _ h, current_nonneg k K _ h,
    ← lie_skew (u y 0), vertical_sum k K, Nat.add_zero]

/-- Bracket of currents in the same chart. -/
theorem same_side (x y : Slot P K) (m n : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ⁅V x m, V y n⁆ = ⁅V x 0, V y (m+n)⁆ +
      if m+n = 0 then (m:P) • κ x y • c else 0 := by
  rw [current_zero, current_nonneg k K _ hm, current_nonneg k K _ hn,
    current_nonneg k K y (show 0 ≤ m+n by omega), vertical_sum k K,
    show (m+n).toNat = m.toNat+n.toNat by omega]
  split
  · rw [show m = 0 by omega, Int.cast_zero, zero_smul, add_zero]
  rw [add_zero]

variable [NeZero K]
include r

/-- The current relation when the sum of the indices is nonnegative. -/
theorem above (x y : Slot P K) (m n : ℤ) (h : 0 ≤ m+n) :
    ⁅V x m, V y n⁆ = ⁅V x 0, V y (m+n)⁆ +
      if m+n = 0 then (m:P) • κ x y • c else 0 := by
  by_cases hm : 0 ≤ m
  · by_cases hn : 0 ≤ n
    · exact same_side k K x y m n hm hn
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l:ℤ) := ⟨(-n).toNat, by omega⟩
    rw [← lie_skew, negative_row k K r y x l m (by omega), add_comm (-(l:ℤ)) m,
      current_antisym k K x y _ h, level_symm k K y x, neg_add, neg_neg]
    split
    · rw [neg_smul, neg_neg, show m = (l:ℤ) by omega]
    rw [neg_zero]
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = -(l:ℤ) := ⟨(-m).toNat, by omega⟩
  rw [negative_row k K r x y l n h, Int.cast_neg]

/-- The current relation for arbitrary signed indices. -/
theorem signed_bracket (x y : Slot P K) (m n : ℤ) :
    ⁅V x m, V y n⁆ = ⁅V x 0, V y (m+n)⁆ +
      if m+n = 0 then (m:P) • κ x y • c else 0 := by
  by_cases h : 0 ≤ m+n
  · exact above k K r x y m n h
  have t := above k K (reverse_laws k K r) x y (-m) (-n) (by omega)
  rw [current_reverse k K r, current_reverse k K r, ← neg_add,
    current_reverse k K r, ite_eq_right (show -(m+n) ≠ 0 by omega), add_zero] at t
  have e := current_reverse k K r x 0
  rw [neg_zero] at e
  rw [e] at t
  rw [ite_eq_right (show m+n ≠ 0 by omega), add_zero]
  exact t

/-- The matrix current at zero acts on every row. -/
theorem origin_matrix (X Z : Mat P K) (n : ℤ) :
    ⁅V (some X) 0, V (some Z) n⁆ = V (some (X*Z-Z*X)) n := by
  rw [current_zero, current, current]
  split
  · rw [local_current k K, Nat.zero_add]
  rw [← (matrix_poles k K r X).1, local_current k K, Nat.zero_add]

omit [NeZero K] in
/-- The scalar current at zero is central among the currents. -/
theorem origin_scalar (x : Slot P K) (n : ℤ) : ⁅V none 0, V x n⁆ = 0 := by
  rw [current_zero, current]
  split
  · rw [vertical_comm k K]
  rw [← r.origin, vertical_comm k K]

/-- Affine commutator of two matrix currents. -/
theorem affine_matrix (X Z : Mat P K) (m n : ℤ) :
    ⁅V (some X) m, V (some Z) n⁆ = V (some (X*Z-Z*X)) (m+n) +
      if m = -n then ((m:P)*b*(δ*(X*Z).trace + a*X.trace*Z.trace)) • c else 0 := by
  rw [signed_bracket k K r, origin_matrix k K r, levelForm, form]
  simp only [add_eq_zero_iff_eq_neg, mul_assoc, mul_smul]

/-- Heisenberg commutator of the scalar currents. -/
theorem affine_scalar (m n : ℤ) :
    ⁅V none m, V none n⁆ = if m = -n then (-(m:P)*K) • c else 0 := by
  rw [signed_bracket k K r, origin_scalar k K r, levelForm, zero_add]
  simp only [add_eq_zero_iff_eq_neg, mul_smul, neg_smul, smul_neg]

/-- Affine commutator of a scalar current and a matrix current. -/
theorem affine_mixed (X : Mat P K) (m n : ℤ) :
    ⁅V none m, V (some X) n⁆ = if m = -n then (-(m:P)*b*X.trace) • c else 0 := by
  rw [signed_bracket k K r, origin_scalar k K r, levelForm, zero_add]
  simp only [add_eq_zero_iff_eq_neg, mul_smul, neg_smul, smul_neg]

end W1Infinity.DoubleCurrent.LoopShift.Central
