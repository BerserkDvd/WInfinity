module

public import W1Infinity.Yangian.Signed.First

/-!
# Raising recursion on mixed-sign brackets for arbitrary labels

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

local notation "Q" => U (g (none, 1, 2))
local notation "Q₀" => D (g (none, 1, 2))

local notation "u" x:max n:max => U (g (x, 0, n))
local notation "d" x:max n:max => D (g (x, 0, n))

/-- The recursion for the affine current commutator. -/
theorem affine_recursion {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
    (q j : A) (x y z : ℕ → A) (h : A)
    (h₀ : ∀ n, ⁅x 0, y n⁆ = z n)
    (h₁ : ⁅x 1, y 1⁆ = z 0 - h)
    (hq : ⁅q, h⁆ = 0)
    (hx : ∀ n : ℕ, ⁅j, x n⁆ = (n:R) • x (n+1))
    (hy : ∀ n : ℕ, ⁅q, y n⁆ = (n:R) • y (n+1))
    (hz : ∀ n : ℕ, ⁅q, z n⁆ = (n:R) • z (n+1))
    (hj : ∀ n : ℕ, ⁅j, z (n+1)⁆ = -((n+1:ℕ):R) • z n)
    (hr : ∀ n, ⁅⁅x 1, q⁆, y n⁆ = z n)
    (hl : ∀ m n : ℕ, ⁅x m, ⁅j, y (n+1)⁆⁆ = -((n+1:ℕ):R) • ⁅x m, y n⁆)
    (m n : ℕ) :
    ⁅x m, y (m+n)⁆ = z n - if n = 0 then (m:R) • h else 0 := by
  cases m with
  | zero => simp only [Nat.zero_add, h₀, Nat.cast_zero, zero_smul, ite_self, sub_zero]
  | succ m =>
    induction m generalizing n with
    | zero =>
      rw [Nat.zero_add, Nat.add_comm 1 n]
      induction n with
      | zero => simpa using h₁
      | succ n ih =>
        apply cancel_nat (R := R) (n := n+1) (by omega)
        rw [← lie_smul, ← hy, leibniz_lie, hr, ih, lie_sub, hz]
        simp only [Nat.succ_ne_zero, ite_false, sub_zero]
        have t : ⁅q, if n = 0 then ((1:ℕ):R) • h else 0⁆ = 0 := by
          split
          · rw [lie_smul, hq, smul_zero]
          rw [lie_zero]
        rw [t, sub_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]
    | succ m ih =>
      apply cancel_nat (R := R) (n := m+1) (by omega)
      rw [← smul_lie, ← hx, lie_lie, show m+1+1+n=m+1+n+1 by omega, hl,
        show m+1+n+1=m+1+(n+1) by omega, ih,
        ite_eq_right (Nat.succ_ne_zero n), sub_zero, hj, ih]
      split <;> subst_vars <;> push_cast <;> module

variable [NeZero K]
include r

/-- Both chart descriptions agree at index zero. -/
theorem zero_identification (x : Slot P K) : d x 0 = u x 0 := by
  cases x with
  | none => exact r.origin
  | some X => exact (matrix_poles k K r X).1

/-- The bracket of `t_{0,1}` of the second copy with a mode of the first copy on the vertical axis, of positive index,
is a multiple of the charge. -/
theorem polar_scalar (x : Slot P K) (n : ℕ) : ∃ t : P, ⁅F, u x (n+1)⁆ = t • c := by
  cases n with
  | zero =>
    cases x with
    | none => exact ⟨_, r.scalarPole⟩
    | some X => exact ⟨_, (matrix_poles k K r X).2.2⟩
  | succ n =>
    refine ⟨0, ?_⟩
    rw [zero_smul]
    cases x with
    | none => exact scalar_pole_high k K r n
    | some X => exact matrix_pole_high k K r X n

/-- Descend through the common row of the two charts. -/
theorem descent_across (x : Slot P K) (n : ℕ) :
    ∃ t : P, ⁅Q₀, u x (n+1)⁆ = -((n+1:ℕ):P) • u x n + t • (c*c) := by
  obtain ⟨t, ht⟩ := polar_scalar k K r x n
  refine ⟨-(p*t), ?_⟩
  rw [r.down, sub_lie, neg_lie, low_vertical k K, smul_lie,
    ← lie_skew (F*c), lie_prod, comm_charge k K r, ← lie_skew _ (F), ht,
    mul_zero, add_zero, neg_mul, neg_neg, smul_mul_assoc, neg_smul, neg_smul,
    ← mul_smul, sub_eq_add_neg]

/-- Descent through a nested commutator. -/
theorem nested_descent (x y : Slot P K) (m n : ℕ) :
    ⁅d x m, ⁅Q₀, u y (n+1)⁆⁆ = -((n+1:ℕ):P) • ⁅d x m, u y n⁆ := by
  obtain ⟨t, ht⟩ := descent_across k K r y n
  rw [ht, lie_add, lie_smul, lie_smul, lie_prod, comm_charge k K r, zero_mul, mul_zero, zero_add,
    smul_zero, add_zero]

/-- Compute two successive raising steps. -/
theorem double_raising (x y : Slot P K) (n : ℕ) :
    ⁅⁅d x 1, Q⁆, u y n⁆ = ⁅d x 0, u y n⁆ := by
  obtain ⟨t, ht⟩ := descent_across k K (reverse_laws k K r) x 0
  change ⁅Q, d x 1⁆ = -((0+1:ℕ):P) • d x 0 + t • (-c * -c) at ht
  rw [← lie_skew (d x 1), ht, neg_lie, add_lie, smul_lie, smul_lie, neg_mul_neg,
    ← lie_skew (c*c), lie_prod, comm_charge k K r, zero_mul, mul_zero, zero_add, zero_add, neg_zero, smul_zero,
    add_zero, Nat.cast_one, neg_one_smul, neg_neg]

/-- The recursion for a bracket with mixed labels. -/
theorem mixed_recursion (x y : Slot P K) (t : P)
    (e : ⁅d x 1, u y 1⁆ = ⁅d x 0, u y 0⁆ - t • c) (m n : ℕ) :
    ⁅d x m, u y (m+n)⁆ = ⁅d x 0, u y n⁆ - if n = 0 then (m:P) • t • c else 0 := by
  refine affine_recursion (R := P) (Q) (Q₀) (fun l => d x l) (fun l => u y l)
    (fun l => ⁅d x 0, u y l⁆) (t • c) (fun _ => rfl) e ?_
    (high_vertical k K true x) (high_vertical k K false y) ?_ ?_
    (double_raising k K r x y) (nested_descent k K r x y) m n
  · rw [lie_smul, comm_charge k K r, smul_zero]
  · intro l
    rw [zero_identification k K r, leibniz_lie, high_vertical k K, Nat.cast_zero, zero_smul,
      zero_lie, zero_add, high_vertical k K, lie_smul]
  intro l
  rw [leibniz_lie, high_vertical k K, Nat.cast_zero, zero_smul, zero_lie, zero_add,
    nested_descent k K r]

end W1Infinity.DoubleCurrent.LoopShift.Central
