module

public import W1Infinity.Yangian.Signed.Anchor

/-!
# Adjoint actions of the raising operators on Y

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

open Weights
local notation "R" => Polynomial (P)

local notation "A₁" => A.satisfies K a b

local notation "H" => relations k K

local notation "G" => letters k K
open Ordered PBW

local notation "𝔄" all:max => VertexAlgebraTools.Weighted.Acts (G all) (R)

/-- The bracket with zero is zero. -/
theorem zero_bracket {B : Type*} [Ring B] (y : B) : ⁅(0:B), y⁆ = 0 := zero_lie y

/-- The elements of `A` whose image in the first copy acts by commutators with the shift `d`. -/
def action (all : Prop) (d : ℤ) : Submodule (P) (A₀) where
  carrier := {x | (𝔄 all) (U x) d}
  zero_mem' := by
    intro e y hy
    rw [map_zero, zero_bracket (B := Y) y]
    exact zero_mem _
  add_mem' := by
    intro x z hx hz e y hy
    rw [map_add, add_lie (U x) (U z) y]
    exact add_mem (hx hy) (hz hy)
  smul_mem' := by
    intro r x hx e y hy
    rw [map_smul, smul_lie r (U x) y]
    exact p_smul k K (hx hy) r

local notation "𝒜" => action k K

/-- The bracket of two actions has the sum of their shifts. -/
theorem action_lie {all : Prop} {x y : A₀} {d e : ℤ}
    (hx : x ∈ 𝒜 all d) (hy : y ∈ 𝒜 all e) : ⁅x, y⁆ ∈ 𝒜 all (d+e) := by
  intro i z hz
  rw [← Gluing.copy_lie k K (B := Y)]
  exact (G all).acts_lie (R) (x := U x) (y := U y) (k := d) (l := e) hx hy hz

omit [Algebra ℚ k] in
/-- If `x = -y + p zc` and `c` commutes with `u`, then `[y,u] = -[x,u] + p [z,u]c`. -/
theorem recover_up {B : Type*} [Ring B] [Algebra (Poly k) B]
    {x y z c u : B} (e : x = -y + p • (z*c)) (h : c*u = u*c) :
    ⁅y, u⁆ = -⁅x, u⁆ + p • (⁅z, u⁆*c) := by
  rw [e, add_lie, smul_lie, charge_bracket _ _ _ h, neg_lie]
  abel

variable [NeZero K]

/-- The raising operator acts with the prescribed shift. -/
theorem raise_acts [Fact (K = 1)] (all : Prop) [Fact all] : g (none, 1, 2) ∈ 𝒜 all 0 := by
  intro d x hx
  rw [recover_up k K (B := Y) (H).up (central_commute k K x).eq]
  have t := exchange_acts k K (momentum_acts k K all) hx
  rw [exchange_copy] at t
  have u := widen k K (show -1+d ≤ 0+d by omega) (positive_pole_acts k K all hx)
  exact neg_add_core (A := R) (B := Y) t (p_smul k K (c_mul k K u) _)

omit [NeZero K] in
/-- Propagate the bound up the raising tower. -/
theorem tower_acts [Fact (K = 1)] (all : Prop) [Fact all] : g (none, 2, 1) ∈ 𝒜 all 1 := by
  have h : ⁅g (none, 1, 0), g (none, 2, 2)⁆ ∈ 𝒜 all (0+1) :=
    action_lie k K (all := all) (x := g (none, 1, 0)) (y := g (none, 2, 2))
    (d := 0) (e := 1) (momentum_acts k K all) (fixed_acts k K all)
  rw [(A₁).transfer none 2 1, Nat.cast_one, one_add_one_eq_two, zero_add] at h
  apply unscale _ (n := 2) (by decide)
  rw [Nat.cast_ofNat]
  exact h

end W1Infinity.DoubleCurrent.LoopShift.Central
