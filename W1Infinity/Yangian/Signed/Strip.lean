module

public import W1Infinity.Yangian.Signed.Sum

/-!
# The reflected shifted filtration in the strip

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
local notation "A₀" => Universal k K

local notation "p" => (a*b*eps3 K a b)
local notation "Y" => Presented k K

local notation "U" => copy k K false
local notation "D" => copy k K true

open Weights

local notation "M" => modified (g)
local notation "A₁" => A.satisfies K a b

local notation "H" => relations k K

open Ordered PBW

local notation "J" => chunk k K
local notation "S" all:max d:max => J false all d ⊔ J true all d

/-- Rewrite the decrease in the second index. -/
theorem decrease {B : Type*} [Ring B] [Algebra (Poly k) B]
    (f : A₀ →ₐ[P] B) (s : Slot P K) (n m : ℕ) (h : m < 2*n) :
    ⁅f (g (none, 1, 0)), (-1:P)^n • f (M s n (2*n-m))⁆ =
      ((2*n-m:ℕ):P) • ((-1:P)^n • f (M s n (2*n-(m+1)))) := by
  rw [lie_smul, Gluing.copy_lie k K, show 2*n-m = 2*n-(m+1)+1 by omega,
    modified_lower (A₁) _ _ _ (by omega), map_smul, Nat.cast_succ, smul_comm]

/-- Rewrite the increase in the second index. -/
theorem increase {B : Type*} [Ring B] [Algebra (Poly k) B]
    (f : A₀ →ₐ[P] B) (s : Slot P K) (n m : ℕ) (h : m < 2*n) :
    ⁅f (g (none, 1, 2)), f (M s n m)⁆ =
      -((2*n-m:ℕ):P) • f (M s n (m+1)) := by
  rw [Gluing.copy_lie k K, modified_raise _ _ _ _ h, map_smul,
    Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, neg_sub]

/-- The reflected difference belongs to the sum of the two chart pieces throughout the strip. -/
theorem sum_strip [Fact (K = 1)] (all : Prop) [Fact all] (s : Slot P K) (hs : allowed all s)
    (n m : ℕ) (hm : m ≤ 2*n) :
    D (M s n m) - (-1:P)^n • U (M s n (2*n-m)) ∈ S all (n:ℤ) := by
  induction m with
  | zero => exact Submodule.mem_sup_left (endpoint k K all s hs n)
  | succ m ih =>
    have t := sum_ad k K (ih (by omega))
    have e := chunk_ad k K true 0 1
      (chunk_mem k K true (modified_degree k K all s hs n m))
    have u := central_smul k K (p) (central_mul k K
      (relax k K (show (n:ℤ)+1+(0:ℕ)-1 ≤ n by omega) e))
    apply central_unscale k K (n := 2*n-m) (by omega)
    rw [down_difference k K (B := Y) (H).down (central_commute k K (D (M s n m))).eq
      (increase k K (B := Y) (D) s n m hm) (decrease k K (B := Y) (U) s n m hm)]
    exact add_mem t (Submodule.mem_sup_right u)

end W1Infinity.DoubleCurrent.LoopShift.Central
