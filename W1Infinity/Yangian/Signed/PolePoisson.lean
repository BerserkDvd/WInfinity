module

public import W1Infinity.Yangian.Signed.ReflectedPoisson

/-!
# The leading term of the bracket with `t_{0,1}` for all signed modes

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
The statements with the assumption `Fact (K = 1)` are proved only for matrices of size `K = 1`.
-/

@[expose] public section
noncomputable section
namespace W1Infinity.DoubleCurrent.LoopShift.Central
open Parameters
attribute [local instance 100] LieRing.ofAssociativeRing
variable (k : Type*) [Field k] [Algebra ℚ k] (K : ℕ)
local notation "P" => Poly k

local notation "Y" => Presented k K

open Weights

open Ordered PBW

local notation "T" => mode k K none

/-- Commuting a lowering action past a vanishing bracket. -/
theorem commuting_lower {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {S : Submodule A B} (e f x y z w : B) (r n : A) (c : ⁅⁅f, e⁆, y⁆ = 0)
    (u : ⁅e, ⁅f, y⁆ - r • x⁆ ∈ S) (v : ⁅f, ⁅e, y⁆ - (-r) • z⁆ ∈ S)
    (t : ⁅f, z⁆ - n • w ∈ S) :
    r • (⁅e, x⁆ - (-n) • w) ∈ S := by
  rw [lie_lie, sub_eq_zero] at c
  have h := S.sub_mem (S.sub_mem v u) (S.smul_mem r t)
  rw [lie_sub, lie_sub, lie_smul, lie_smul, c] at h
  convert h using 1
  module

local notation "Z" => errorPiece k K
local notation "Q" => Poisson k K
variable [NeZero K]
local notation "e₀" => T 0 1
local notation "f₀" => T 0 (-1)

/-- Commutation rule for scalar poles. -/
theorem scalar_poles_commute [Fact (K = 1)] (x : Y) : ⁅⁅f₀, e₀⁆, x⁆ = 0 := by
  have h := scalar_commutator k K True none (Or.inr trivial) 0 (-1) 0 1
  rw [← lie_skew ⁅f₀, e₀⁆ x, zero_central k K h]
  exact @neg_zero (Y) _

omit [NeZero K] in
/-- The principal bracket with the positive pole. -/
theorem pole_formula (n : ℕ) (m : ℤ) :
    Q 0 1 n m ↔ ⁅e₀, T n m⁆ - (-(n:P)) • T (n-1) m ∈ Z ((n:ℤ)-1) := by
  unfold Poisson
  simp only [Nat.cast_zero, zero_mul, Int.cast_one, one_mul, zero_sub,
    show 1+m-1=m by omega, zero_add]

/-- The principal bracket with the negative pole. -/
theorem negative_pole_formula [Fact (K = 1)] (n : ℕ) (m : ℤ) (hm : m < 0) (hn : 0 < n) :
    ⁅f₀, T n (m+2)⁆ - (n:P) • T (n-1) m ∈ Z ((n:ℤ)-1) := by
  have h := poisson_negative k K 0 (-1) n (m+2) (by omega) (by omega)
  unfold Poisson at h
  simp only [Nat.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_sub,
    neg_neg, show -1+(m+2)-1=m by omega, zero_add] at h
  exact h

/-- The determinant formula when one entry is a pole. -/
theorem poisson_pole [Fact (K = 1)] (n : ℕ) (m : ℤ) : Q 0 1 n m := by
  by_cases hm : 0 ≤ m
  · exact poisson_positive k K _ _ _ _ (by decide) hm
  by_cases hn : n = 0
  · subst n
    rw [pole_formula, show -((0:ℕ):P) = 0 by simp, zero_smul (P) (T (0-1) m),
      sub_zero ⁅e₀, T 0 m⁆]
    exact error_of_fil k K (by omega)
      (scalar_commutator k K True none (Or.inr trivial) 0 1 0 m)
  have h := (pole_formula k K (n+1) (m+2)).mp (poisson_pole (n+1) (m+2))
  have u := scalar_error_acts k K 0 1
    (negative_pole_formula k K (n+1) m (by omega) (by omega))
  have v := scalar_error_acts k K 0 (-1) h
  rw [pole_formula]
  apply unscale (B := Y) (R := P) (Z ((n:ℤ)-1)) (n := n+1) (by omega)
  exact commuting_lower (A := P) (B := Y) (e₀) (f₀) (T n m) (T (n+1) (m+2))
    (T n (m+2)) (T (n-1) m) ((n+1:ℕ):P) (n:P) (scalar_poles_commute k K _)
    (error_widen k K (by omega) u) (error_widen k K (by omega) v)
    (negative_pole_formula k K n m (by omega) (by omega))
termination_by (-m).toNat
decreasing_by omega

end W1Infinity.DoubleCurrent.LoopShift.Central
