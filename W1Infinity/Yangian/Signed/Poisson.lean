module

public import W1Infinity.Yangian.Signed.PoissonRaise
public import W1Infinity.Yangian.Signed.Exhaust

/-!
# The leading term of the bracket of two signed scalar modes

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

local notation "V" => fil k K

open Ordered PBW

local notation "T" => mode k K none

/-- Reflect the two entries of the principal bracket. -/
theorem flip_bracket {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {S : Submodule A B} {x y z : B} (r : A)
    (h : ⁅x, y⁆ - r • z ∈ S) : ⁅y, x⁆ - (-r) • z ∈ S := by
  rw [← lie_skew y x, neg_smul]
  convert S.neg_mem h using 1
  abel

local notation "Q" => Poisson k K
variable [NeZero K]

omit [NeZero K] in
/-- Swap the arguments in the principal symbol formula. -/
theorem poisson_swap (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) (h : Q n m j q) :
    Q j q n m := by
  unfold Poisson
  rw [show (j:P)*m-(q:P)*n = -((n:P)*q-(m:P)*j) by ring, add_comm j n, add_comm q m,
    add_comm (j:ℤ) n]
  exact flip_bracket (A := P) (B := Y) _ h

/-- For `K = 1` the formula for the leading term of the bracket of two signed scalar modes, for all indices. -/
theorem poisson [Fact (K = 1)] (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) : Q n m j q := by
  by_cases hm : 0 ≤ m
  · exact poisson_nonneg k K n m j q hm
  by_cases hq : 0 ≤ q
  · exact poisson_swap k K _ _ _ _ (poisson_nonneg k K j q n m hq)
  exact poisson_negative k K n m j q (by omega) (by omega)

/-- The leading scalar bracket in the signed filtration. -/
theorem scalar_lead [Fact (K = 1)] (n : ℕ) (m : ℤ) (j : ℕ) (q : ℤ) (h : 0 < n+j) :
    ⁅T n m, T j q⁆ - ((n:P)*q-(m:P)*j) • T (n+j-1) (m+q-1) ∈ V True ((n:ℤ)+j-1) := by
  have e := poisson k K n m j q
  unfold Poisson errorPiece at e
  rw [max_eq_left (by omega)] at e
  exact e

end W1Infinity.DoubleCurrent.LoopShift.Central
