module

public import W1Infinity.Yangian.Signed.PolePoisson

/-!
# The bracket with the scalar mode next to the overlap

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

/-- Transfer the principal symbol across a Jacobi identity. -/
theorem jacobi_transfer {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {S : Submodule A B} (u v x y z w t : B) (r l h c d e : A)
    (coef : r*e = l*c-h*d)
    (h₀ : ⁅y, ⁅u, v⁆ - r • x⁆ ∈ S)
    (h₁ : ⁅u, ⁅v, y⁆ - l • w⁆ ∈ S)
    (h₂ : ⁅v, ⁅u, y⁆ - h • z⁆ ∈ S)
    (h₃ : l • (⁅u, w⁆ - c • t) ∈ S)
    (h₄ : h • (⁅v, z⁆ - d • t) ∈ S) :
    r • (⁅x, y⁆ - e • t) ∈ S := by
  have g' := S.add_mem h₀ (S.add_mem (S.sub_mem h₁ h₂) (S.sub_mem h₃ h₄))
  rw [lie_sub, lie_sub, lie_sub, lie_smul, lie_smul, lie_smul,
    ← lie_skew y ⁅u, v⁆, ← lie_skew y x, lie_lie] at g'
  rw [smul_sub, ← mul_smul, coef]
  convert g' using 1
  module

local notation "Z" => errorPiece k K
local notation "Q" => Poisson k K
variable [NeZero K]
local notation "e₀" => T 0 1

/-- The pole formula with the entries reversed. -/
theorem reverse_pole_formula [Fact (K = 1)] (n : ℕ) (m : ℤ) (hm : 0 ≤ m) :
    ⁅T (n+1) m, e₀⁆ - ((n+1:ℕ):P) • T n m ∈ Z n := by
  have h := poisson_positive k K (n+1) m 0 1 hm (by decide)
  unfold Poisson at h
  simp only [Nat.cast_zero, Int.cast_one, mul_one, mul_zero, sub_zero, add_zero,
    Nat.add_sub_cancel, add_sub_cancel_right, Nat.cast_succ] at h ⊢
  exact h

/-- Extend the principal bracket across the overlap of the charts. -/
theorem poisson_bridge [Fact (K = 1)] (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) (hm : m = 2*n+1) :
    Q n m j q := by
  have hu := poisson_strip k K (n+1) m j q (by omega)
  have hv := (pole_formula k K j q).mp (poisson_pole k K j q)
  have hl := reverse_pole_formula k K n m (by omega)
  unfold Poisson at hu ⊢
  rw [show n+1+j-1=n+j by omega] at hu
  apply unscale (B := Y) (R := P) (Z ((n:ℤ)+j-1)) (n := n+1) (by omega)
  refine jacobi_transfer (A := P) (B := Y)
    (T (n+1) m) (e₀) (T n m) (T j q) (T (n+j) (m+q-1)) (T (j-1) q)
    (T (n+j-1) (m+q-1)) ((n+1:ℕ):P) (-(j:P)) (((n+1:ℕ):P)*q-(m:P)*j)
    (((n+1:ℕ):P)*q-(m:P)*((j:P)-1)) (-((n+j:ℕ):P)) _ ?_ ?_ ?_ ?_ ?_ ?_
  · push_cast; ring
  · exact error_widen k K (by omega) (scalar_error_acts k K j q hl)
  · exact error_widen k K (by omega) (scalar_error_acts k K (n+1) m hv)
  · exact error_widen k K (by omega) (scalar_error_acts k K 0 1 hu)
  · by_cases hj : j = 0
    · rw [hj, show -((0:ℕ):P) = 0 by simp, zero_smul (P) (_ : Y)]
      exact zero_mem _
    have h := poisson_strip k K (n+1) m (j-1) q (by omega)
    unfold Poisson at h
    rw [show n+1+(j-1)-1=n+j-1 by omega, show ((j-1:ℕ):P) = (j:P)-1 by rw [Nat.cast_sub (by omega), Nat.cast_one]] at h
    exact (Z ((n:ℤ)+j-1)).smul_mem _ (error_widen k K (by omega) h)
  exact (Z ((n:ℤ)+j-1)).smul_mem _ (error_widen k K (by omega)
    ((pole_formula k K (n+j) (m+q-1)).mp (poisson_pole k K _ _)))

end W1Infinity.DoubleCurrent.LoopShift.Central
