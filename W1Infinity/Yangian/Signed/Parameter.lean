module

public import W1Infinity.Yangian.Signed.Lift
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The glued algebra as an algebra over the polynomials in the central element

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

local notation "Y" => Presented k K
local notation "C" => central k K

/-- Evaluation of a central polynomial commutes with every element. -/
theorem aeval_commute {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (c : A) (hc : ∀ x : A, Commute c x) (q : Polynomial R) (x : A) :
    Commute (Polynomial.aeval c q) x := by
  induction q using Polynomial.induction_on' with
  | add q u hq hu => rw [map_add]; exact hq.add_left hu
  | monomial n r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C]
    exact (show Commute (algebraMap R A r) x from Algebra.commutes r x).mul_left ((hc x).pow_left n)

instance centralAlgebra : Algebra (Polynomial (P)) (Y) :=
  (Polynomial.aeval (C) : Polynomial (P) →ₐ[P] Y).toRingHom.toAlgebra'
    (fun q x => (aeval_commute (C) (central_commute k K) q x).eq)

/-- The polynomial variable acts by the central generator. -/
theorem central_X : algebraMap (Polynomial (P)) (Y) Polynomial.X = C :=
  Polynomial.aeval_X (R := P) (C)

/-- A constant polynomial acts by its coefficient. -/
theorem central_C (r : P) :
    algebraMap (Polynomial (P)) (Y) (Polynomial.C r) = algebraMap (P) (Y) r :=
  Polynomial.aeval_C (C) r

end W1Infinity.DoubleCurrent.LoopShift.Central
