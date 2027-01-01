module

public import W1Infinity.Yangian.Signed.PoissonBridge

/-!
# Raising outside the overlap in the scalar leading bracket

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

local notation "Z" => errorPiece k K
local notation "Q" => Poisson k K
variable [NeZero K]

/-- Propagate the principal symbol by raising. -/
theorem poisson_raise [Fact (K = 1)] (n : ℕ) (m : ℤ) :
    ⁅T 1 2, T n m⁆ - ((m:P)-2*n) • T n (m+1) ∈ Z n := by
  have h := poisson_strip k K 1 2 n m (by decide)
  unfold Poisson at h
  rw [show 1+n-1=n by omega, show 2+m-1=m+1 by omega,
    show ((1:ℕ):P)*m-((2:ℤ):P)*n=(m:P)-2*n by push_cast; ring] at h
  exact error_widen k K (by omega) h

/-- The principal symbol along the vertical row. -/
theorem poisson_vertical [Fact (K = 1)] (m q : ℤ) : Q 0 m 0 q :=
  error_of_fil k K (by decide) (scalar_remainder k K True none (Or.inr trivial) 0 m 0 q)

/-- One step of the induction on the index. -/
theorem poisson_succ [Fact (K = 1)] (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) (hm : 2*n < m)
    (h : Q n m j q) (h' : Q n m j (q+1)) : Q n (m+1) j q := by
  by_cases hj : n+j=0
  · rw [show n=0 by omega, show j=0 by omega]
    exact poisson_vertical k K (m+1) q
  unfold Poisson at h h' ⊢
  rw [show m+(q+1)-1=m+q by omega] at h'
  rw [show m+1+q-1=m+q by omega]
  have u := poisson_raise k K (n+j-1) (m+q-1)
  rw [show m+q-1+1=m+q by omega] at u
  apply unscale (B := Y) (R := P) (Z ((n:ℤ)+j-1)) (n := (m-2*n).toNat) (by omega)
  rw [show ((m-2*n).toNat:P) = (m:P)-2*n by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast; ring]
  refine jacobi_transfer (A := P) (B := Y)
    (T 1 2) (T n m) (T n (m+1)) (T j q) (T j (q+1)) (T (n+j-1) (m+q-1))
    (T (n+j-1) (m+q)) ((m:P)-2*n) ((n:P)*q-(m:P)*j) ((q:P)-2*j)
    (((m+q-1:ℤ):P)-2*((n+j-1:ℕ):P))
    ((n:P)*((q+1:ℤ):P)-(m:P)*j) _ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [show ((n+j-1:ℕ):P) = (n:P)+j-1 by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    push_cast; ring
  · exact error_widen k K (by omega) (scalar_error_acts k K j q (poisson_raise k K n m))
  · exact error_widen k K (by omega) (scalar_error_acts k K 1 2 h)
  · exact error_widen k K (by omega) (scalar_error_acts k K n m (poisson_raise k K j q))
  · exact (Z ((n:ℤ)+j-1)).smul_mem _ (error_widen k K (by omega) u)
  exact (Z ((n:ℤ)+j-1)).smul_mem _ h'

/-- The principal bracket above the separating line. -/
theorem poisson_above [Fact (K = 1)] (n l j : ℕ) (q : ℤ) : Q n (2*n+1+l) j q := by
  induction l generalizing q with
  | zero => exact poisson_bridge k K n _ j q (by omega)
  | succ l ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact poisson_succ k K n (2*n+1+l) j q (by omega) (ih q) (ih (q+1))

/-- The formula for the leading term holds if the second index `m` of the first mode is nonnegative, for every `q`. -/
theorem poisson_nonneg [Fact (K = 1)] (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) (hm : 0 ≤ m) :
    Q n m j q := by
  by_cases h : m ≤ 2*n
  · exact poisson_strip k K n m j q ⟨hm, h⟩
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, m=2*(n:ℤ)+1+l := ⟨(m-2*n-1).toNat, by omega⟩
  exact poisson_above k K n l j q

end W1Infinity.DoubleCurrent.LoopShift.Central
