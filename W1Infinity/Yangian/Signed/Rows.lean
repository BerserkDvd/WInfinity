module

public import W1Infinity.Yangian.Signed.Recursion

/-!
# All scalar and matrix pairs on and above the mixed-sign diagonal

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
local notation "E" => U (g (none, 0, 1))

local notation "w" X:max n:max => D (g (some X, 0, n))

local notation "s₀" n:max => U (g (none, 0, n))

local notation "β" => form k K

local notation "u" x:max n:max => U (g (x, 0, n))
local notation "d" x:max n:max => D (g (x, 0, n))

/-- The central coefficient of the affine bracket for a pair of labels. -/
def levelForm : Slot P K → Slot P K → P
  | none, none => -(K:P)
  | some X, some Z => β X Z
  | none, some Z => -(b*Z.trace)
  | some X, none => -(b*X.trace)

local notation "κ" => levelForm k K

omit [Algebra ℚ k] in
/-- The central coefficient is symmetric in the two labels. -/
theorem level_symm (x y : Slot P K) : κ x y = κ y x := by
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  exact form_comm k K _ _

/-- The sum of the vertical indices in the bracket. -/
theorem vertical_sum (i : Bool) (x y : Slot P K) (n m : ℕ) :
    ⁅f i (g (x, 0, n)), f i (g (y, 0, m))⁆ =
      ⁅f i (g (x, 0, 0)), f i (g (y, 0, n+m))⁆ := by
  cases x with
  | none => rw [vertical_comm k K, vertical_comm k K]
  | some X =>
    cases y with
    | none => rw [← lie_skew, vertical_comm k K, neg_zero, ← lie_skew, vertical_comm k K, neg_zero]
    | some Z => rw [local_current k K, local_current k K, Nat.zero_add]

/-- A signed current in the target of two chart maps. -/
def current (f : Bool → A₀ →ₐ[P] B) (x : Slot P K) (m : ℤ) : B :=
  if 0 ≤ m then f false (g (x, 0, m.toNat)) else f true (g (x, 0, (-m).toNat))

local notation "V" => current k K f

/-- The nonnegative part of the current. -/
theorem current_nat (x : Slot P K) (m : ℕ) : V x m = u x m := by
  rw [current, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]

/-- The current at zero. -/
theorem current_zero (x : Slot P K) : V x 0 = u x 0 := current_nat k K x 0

variable [NeZero K]
include r

/-- The current at a negative index. -/
theorem current_neg (x : Slot P K) (m : ℕ) : V x (-(m:ℤ)) = d x m := by
  rw [current]
  split
  · have hm : m = 0 := by omega
    subst m
    exact (zero_identification k K r x).symm
  rw [neg_neg, Int.toNat_natCast]

/-- The current after reversing the two charts. -/
theorem current_reverse (x : Slot P K) (m : ℤ) :
    current k K (fun i => f (!i)) x (-m) = V x m := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = n ∨ m = -(n:ℤ) := by
    by_cases h : 0 ≤ m
    · exact ⟨m.toNat, Or.inl (by omega)⟩
    exact ⟨(-m).toNat, Or.inr (by omega)⟩
  rcases hn with rfl|rfl
  · rw [current_neg k K (reverse_laws k K r), current_nat]
    rfl
  rw [neg_neg, current_nat, current_neg k K r]
  rfl

/-- The first row identity for every label. -/
theorem first_all (x y : Slot P K) :
    ⁅d x 1, u y 1⁆ = ⁅d x 0, u y 0⁆ - κ x y • c := by
  rw [zero_identification k K r]
  cases x with
  | none =>
    rw [vertical_comm k K]
    cases y with
    | none => rw [r.scalarPole, levelForm, neg_smul, zero_sub, neg_neg]
    | some Z => rw [(matrix_poles k K r Z).2.2, levelForm, neg_smul, zero_sub, neg_neg]
  | some X =>
    cases y with
    | none =>
      have h : ⁅E, w X 1⁆ = (b*X.trace) • (-c) :=
        (matrix_poles k K (reverse_laws k K r) X).2.2
      rw [← lie_skew, h, ← lie_skew _ (s₀ 0), vertical_comm k K, levelForm, smul_neg, neg_zero,
        zero_sub, neg_smul]
    | some Z => rw [first_bracket k K r, local_current k K, levelForm]

/-- The row identity in negative degree. -/
theorem negative_row (x y : Slot P K) (l : ℕ) (n : ℤ) (h : 0 ≤ -(l:ℤ)+n) :
    ⁅V x (-(l:ℤ)), V y n⁆ = ⁅V x 0, V y (-(l:ℤ)+n)⁆ +
      if -(l:ℤ)+n = 0 then ((-(l:ℤ)):P) • κ x y • c else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = ((l+j:ℕ):ℤ) := ⟨(-(l:ℤ)+n).toNat, by omega⟩
  rw [show -(l:ℤ) + ((l+j:ℕ):ℤ) = j by omega, current_neg k K r, current_nat, current_nat,
    current_zero, mixed_recursion k K r x y _ (first_all k K r x y), zero_identification k K r,
    Int.cast_natCast, neg_smul]
  by_cases hj : j = 0 <;> simp [hj, sub_eq_add_neg]

end W1Infinity.DoubleCurrent.LoopShift.Central
