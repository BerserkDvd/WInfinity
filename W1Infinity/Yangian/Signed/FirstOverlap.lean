module

public import W1Infinity.Yangian.Signed.ExchangePiece

/-!
# The reflected first column in the negative copy

This file is a step in the proof of the basis theorem (`W1Infinity.Yangian.Basis.Descent`). It follows section 7 of D.
Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929. There the algebra `Y` is glued from two copies of the algebra `A`.
The statements with the assumption `Fact (K = 1)` are proved only for matrices of size `K = 1`. The assumption
`Fact all` says that all labels are allowed.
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
local notation "Y" => Presented k K
local notation "C" => central k K
local notation "U" => copy k K false
local notation "D" => copy k K true
local notation "E" => U (g (none, 0, 1))

open Weights
local notation "R" => Polynomial (P)
local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

open Ordered PBW

local notation "J" => chunk k K

/-- Submodules are closed under negation. -/
theorem neg_core {A B : Type*} [CommRing A] [Ring B] [Algebra A B]
    {S : Submodule A B} {x : B} (h : x ∈ S) : -x ∈ S := S.neg_mem h

/-- Control the adjoint action along the opposite axis. -/
theorem axis_ad [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (hn : 0 < n) :
    ⁅E, U (g (s, n, 0))⁆ ∈ J true all n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← lie_skew (E) (U (g (s, n+1, 0))), Gluing.copy_lie k K (B := Y), mode_descend (A₁),
    map_smul (U), Nat.cast_succ]
  have h := central_smul k K ((n+1:ℕ):P) (opposite_axis k K all s hs n)
  exact neg_core (B := Y) (A := R) h

omit [Algebra ℚ k] in
/-- Rewrite a difference after reversing its terms. -/
theorem reverse_difference {B : Type*} [Ring B] [Algebra (Poly k) B]
    {x y z c u v w t : B} {r : P} (h : x = -y - p • (z*(-c))) (e : c*u = u*c)
    (h₁ : ⁅x, u⁆ = -r • w) (h₂ : ⁅y, v⁆ = r • t) :
    r • (w-t) = ⁅y, u-v⁆ + p • (-(⁅z, u⁆*c)) := by
  rw [down_difference k K h (show -c*u = u*(-c) by rw [neg_mul, mul_neg, e]) h₁ h₂, mul_neg]

/-- Bound the first row after reversing the two charts. -/
theorem reverse_first [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (hn : 0 < n) :
    U (M s n 1) - (-1:P)^n • D (M s n (2*n-1)) ∈ J true all n := by
  have t := relax k K (show (n:ℤ)+(1:ℕ)-1 ≤ n by omega)
    (chunk_ad k K true 1 0 (reverse_endpoint k K all s hs n))
  have v := central_mul k K (axis_ad k K all s hs n hn)
  have h : U (g (none, 1, 2)) = -D (g (none, 1, 0)) - p • (E*(-C)) :=
    (swap_laws k K).down
  have u := reverse_difference k K (B := Y) h
    (central_commute k K (U (M s n 0))).eq
    (increase k K (B := Y) (U) s n 0 (by omega)) (decrease k K (B := Y) (D) s n 0 (by omega))
  rw [modified_axis, tsub_zero] at u
  apply central_unscale k K (n := 2*n) (by omega)
  rw [u]
  exact add_mem t (central_smul k K (p) (neg_core (B := Y) (A := R) v))

/-- The modified mode of the first copy with second index one lies in the piece of the second copy with the same cost.
-/
theorem opposite_first [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n : ℕ) (hn : 0 < n) : U (M s n 1) ∈ J true all ((n:ℤ)+1) := by
  have h := relax k K (show (n:ℤ) ≤ n+1 by omega) (reverse_first k K all s hs n hn)
  have u := central_smul k K ((-1:P)^n)
    (chunk_mem k K true (modified_degree k K all s hs n (2*n-1)))
  have e := add_mem h u
  rw [sub_add_cancel (U (M s n 1)) ((-1:P)^n • D (M s n (2*n-1)))] at e
  exact e

end W1Infinity.DoubleCurrent.LoopShift.Central
