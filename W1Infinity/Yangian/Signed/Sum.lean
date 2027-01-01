module

public import W1Infinity.Yangian.Signed.Endpoint

/-!
# The bracket with the momentum on the sum of the shifted pieces of the two copies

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
local notation "Y" => Presented k K

local notation "U" => copy k K false

open Weights
local notation "R" => Polynomial (P)

local notation "H" => relations k K

open Ordered PBW

local notation "J" => chunk k K
local notation "S" all:max d:max => J false all d ⊔ J true all d
local notation "Q" => U (g (none, 1, 0))

omit [Algebra ℚ k] in
/-- Difference of the lowering operators in the two coordinates. -/
theorem down_difference {B : Type*} [Ring B] [Algebra (Poly k) B]
    {x y z c u v w t : B} {r : P} (h : x = -y - p • (z*c)) (e : c*u = u*c)
    (h₁ : ⁅x, u⁆ = -r • w) (h₂ : ⁅y, v⁆ = r • t) :
    r • (w-t) = ⁅y, u-v⁆ + p • (⁅z, u⁆*c) := by
  rw [h, sub_lie, smul_lie, charge_bracket _ _ _ e, neg_lie, neg_smul] at h₁
  rw [smul_sub, ← h₂, lie_sub]
  rw [show r • w = -(-⁅y, u⁆ - p • (⁅z, u⁆*c)) by rw [h₁, neg_neg]]
  abel

omit [Algebra ℚ k] in
/-- The lowering bracket expressed in the opposite chart. -/
theorem down_bracket {B : Type*} [Ring B] [Algebra (Poly k) B]
    {x y z c u : B} (h : x = -y - p • (z*c)) (e : c*u = u*c) :
    ⁅y, u⁆ = -⁅x, u⁆ - p • (⁅z, u⁆*c) := by
  rw [h, sub_lie, smul_lie, charge_bracket _ _ _ e, neg_lie]
  abel

/-- The opposite adjoint action preserves the indicated bound. -/
theorem opposite_ad {all : Prop} {d : ℤ} {x : Y} (h : x ∈ J true all d) :
    ⁅Q, x⁆ ∈ J true all d := by
  rw [down_bracket k K (B := Y) (H).down (central_commute k K x).eq]
  have u := relax k K (show d+(1:ℕ)-1 ≤ d by omega) (chunk_ad k K true 1 2 h)
  have v := relax k K (show d+(0:ℕ)-1 ≤ d by omega) (chunk_ad k K true 0 1 h)
  exact neg_sub_core (B := Y) (A := R) u
    (central_smul k K _ (central_mul k K v))

/-- Propagate the estimate in the sum of the two chart pieces. -/
theorem sum_ad {all : Prop} {d : ℤ} {x : Y} (h : x ∈ S all d) :
    ⁅Q, x⁆ ∈ S all d := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp h
  rw [lie_add (Q) u v]
  have l := relax k K (show d+(1:ℕ)-1 ≤ d by omega) (chunk_ad k K false 1 0 hu)
  exact Submodule.mem_sup.mpr ⟨_, l, _, opposite_ad k K hv, rfl⟩

end W1Infinity.DoubleCurrent.LoopShift.Central
