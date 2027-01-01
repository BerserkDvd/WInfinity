module

public import W1Infinity.Yangian.Signed.Parameter
public import W1Infinity.Yangian.Chart.Modes

/-!
# Inversion interchanges the two glued copies and reverses the charge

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
local notation "base" => RingHom.mapMatrix (algebraMap k (P))

local notation "Y" => Presented k K
local notation "C" => central k K

local notation "H" => relations k K
local notation "A₁" => A.satisfies K a b

section
variable {B : Type*} [Ring B] [Algebra (Poly k) B]
    {f : Bool → (Universal k K →ₐ[Poly k] B)} {c : B} (r : Laws k K f c)
include r

/-- `t_{0,1}` of the first copy commutes with `T_{0,1}(X)` of the second copy if `X` has trace zero. -/
theorem other_pole (X : Mat k K) (h : X.trace = 0) :
    ⁅f false (g (none, 0, 1)), f true (g (some (base X), 0, 1))⁆ = 0 := by
  have e (i : Bool) : ⁅f i (g (some (base X), 1, 1)), f i (g (none, 0, 1))⁆ =
      f i (g (some (base X), 0, 1)) := by
    rw [Gluing.copy_lie k K, mode_descend (A₁), Nat.cast_one, one_smul]
  have z (x : A₀) :
      ⁅f false x, ⁅f true (g (none, 0, 1)), f false (g (none, 0, 1))⁆⁆ = 0 := by
    rw [r.scalarPole, lie_smul, Ring.lie_def, r.comm, sub_self, smul_zero]
  rw [← e true, r.pair X h, ← lie_skew, neg_lie, neg_lie, neg_neg, lie_lie, z, e false,
    r.matrixPole X h, sub_zero]

/-- The reversed charts obey the gluing laws with the opposite charge. -/
theorem reverse_laws : Laws k K (fun i => f (!i)) (-c) where
  comm i x := by rw [neg_mul, mul_neg, r.comm]
  origin := r.origin.symm
  down := by
    rw [Bool.not_true, Bool.not_false, r.up, mul_neg, smul_neg, neg_add_rev, neg_neg, add_comm, add_sub_cancel_right]
  up := by
    rw [Bool.not_true, Bool.not_false, r.down, mul_neg, smul_neg, neg_sub, sub_neg_eq_add,
      add_comm, neg_add_cancel_left]
  fixed := r.fixed.symm
  matrix X h := (r.matrix X h).symm
  pair X h := Gluing.negated _ _ (r.pair X h)
  scalarPole := by rw [Bool.not_true, Bool.not_false, ← lie_skew, r.scalarPole, smul_neg]
  matrixPole X h := other_pole k K r X h

end

/-- Exchange the two chart maps. -/
def swap : Bool → (A₀ →ₐ[P] Y) := fun i => copy k K (!i)

/-- The swapped chart maps satisfy the defining relations. -/
theorem swap_laws : Laws k K (swap k K) (-(C)) := reverse_laws k K (H)

/-- Algebra map interchanging the poles and negating the charge. -/
def exchange : Y →ₐ[P] Y := lift k K (swap k K) (-(C)) (swap_laws k K)

local notation "I" => exchange k K

/-- Exchange sends a chart inclusion to the other inclusion. -/
theorem exchange_copy (i : Bool) (x : A₀) : I (copy k K i x) = copy k K (!i) x :=
  lift_copy k K _ _ (swap_laws k K) i x

/-- Exchange negates the central charge. -/
theorem exchange_central : I (C) = -(C) := lift_central k K _ _ (swap_laws k K)

/-- Exchanging the charts twice fixes every element. -/
theorem exchange_involutive : Function.Involutive (I) := by
  have e : (I).comp (I) = AlgHom.id (P) (Y) := by
    apply hom_ext k K (B := Y)
    · rw [AlgHom.comp_apply, exchange_central, map_neg (I) (C), exchange_central, neg_neg (C), AlgHom.id_apply]
    intro i x
    rw [AlgHom.comp_apply, exchange_copy, exchange_copy, Bool.not_not, AlgHom.id_apply]
  exact fun x => DFunLike.congr_fun e x

/-- The involution induced by changing the coordinate on the sphere. -/
def inversion : Y ≃ₐ[P] Y := AlgEquiv.ofBijective (I) (exchange_involutive k K).bijective

end W1Infinity.DoubleCurrent.LoopShift.Central
