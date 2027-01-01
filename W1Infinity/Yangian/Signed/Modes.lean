module

public import W1Infinity.Yangian.Signed.Affine
public import W1Infinity.Yangian.Chart.LoopShiftTriangle

/-!
# The signed modes of `Y`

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

local notation "Y" => Presented k K
local notation "C" => central k K
local notation "U" => copy k K false
local notation "D" => copy k K true

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

instance centralTower : IsScalarTower (P) (R) (Y) :=
  IsScalarTower.of_algebraMap_eq (fun x => (central_C k K x).symm)

/-- The mode with a signed second index obtained from the two charts. -/
def mode (s : Slot P K) (n : ℕ) : ℤ → Y
  | .ofNat m => U (M s n m)
  | .negSucc m => (-1:P)^n • D (M s n (2*n+(m+1)))

local notation "W" => mode k K
local notation "V" => current k K (copy k K)

/-- Nonnegative indices use the first chart. -/
theorem mode_nat (s : Slot P K) (n m : ℕ) : W s n m = U (M s n m) := rfl
/-- Formula for signed modes at negative indices. -/
theorem mode_neg (s : Slot P K) (n m : ℕ) :
    W s n (-((m+1:ℕ):ℤ)) = (-1:P)^n • D (M s n (2*n+(m+1))) := rfl

/-- Outside the overlap the mode is read from the opposite chart. -/
theorem mode_outside (s : Slot P K) (n m : ℕ) (e : 2*n < m) :
    D (M s n m) = (-1:P)^n • W s n (2*n-m) := by
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, m = 2*n+(l+1) := ⟨m-2*n-1, by omega⟩
  rw [show 2*(n:ℤ)-((2*n+(l+1):ℕ):ℤ) = -((l+1:ℕ):ℤ) by omega, mode_neg]
  exact (signed_twice (P) (D (M s n (2*n+(l+1)))) n).symm

variable [NeZero K]

/-- Signed modes in the vertical row. -/
theorem mode_vertical (s : Slot P K) (m : ℤ) : W s 0 m = V s m := by
  cases m with
  | ofNat j =>
    change W s 0 (j:ℤ) = V s (j:ℤ)
    rw [mode_nat, current_nat, modified_vertical (A₁)]
  | negSucc j =>
    change W s 0 (-((j+1:ℕ):ℤ)) = V s (-((j+1:ℕ):ℤ))
    rw [mode_neg, pow_zero, one_smul, mul_zero, zero_add, modified_vertical (A₁),
      current_neg k K (relations k K)]

/-- The bracket of two signed scalar modes with first index zero. -/
theorem modes_scalar (m n : ℤ) :
    ⁅W none 0 m, W none 0 n⁆ = if m = -n then (-(m:P)*K) • C else 0 := by
  simp only [mode_vertical]
  exact affine_scalar k K (relations k K) m n

/-- The bracket of a signed scalar mode and a signed matrix mode, both with first index zero. -/
theorem modes_mixed (X : Mat P K) (m n : ℤ) :
    ⁅W none 0 m, W (some X) 0 n⁆ = if m = -n then (-(m:P)*b*X.trace) • C else 0 := by
  simp only [mode_vertical]
  exact affine_mixed k K (relations k K) X m n

end W1Infinity.DoubleCurrent.LoopShift.Central
