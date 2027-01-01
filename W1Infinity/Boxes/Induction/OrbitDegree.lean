module

public import W1Infinity.Boxes.Induction.LegCharacter
public import W1Infinity.Yangian.VertexModules.M2Action

/-!
# The intrinsic grading of a cyclic M2 space

The difference between the image of the first diagonal and minus
half the second Cartan mode is central. Thus on a cyclic space the
relative grading is computed by a commutator in M2 alone.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexAlgebraTools.Induction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Commutation with the M2 diagonal computes half the Cartan commutator. -/
theorem diagonal_degree {s p : K} (x : M2 s p) :
    m2ToYangian s p (x * M2.t s p 1 1 - M2.t s p 1 1 * x) =
      ratInv K 2 • ⁅psi s p 2, m2ToYangian s p x⁆ := by
  rw [map_sub, map_mul, map_mul, m2ToYangian_t, ← Ring.lie_def, ← lie_skew, m2Mode_one_one,
    neg_lie, neg_neg, smul_lie, add_lie, smul_lie, smul_lie]
  have e : ⁅anti (psi s p 0) (psi s p 1), m2ToYangian s p x⁆ = 0 := by
    simp only [anti, add_lie, mul_lie_eq, psi_central (by decide : 0 ≤ 1),
      psi_central (by decide : 1 ≤ 1), mul_zero, zero_mul, add_zero]
  have he : ratInv K 4 * 2 = ratInv K 2 := by
    have h2 : 2 * ratInv K 2 = 1 := by simpa using mul_ratInv K (n := 2) (by decide)
    have h4 : 4 * ratInv K 4 = 1 := by simpa using mul_ratInv K (n := 4) (by decide)
    apply mul_left_cancel₀ (show (2 : K) ≠ 0 from left_ne_zero_of_mul_eq_one h2)
    rw [h2, ← h4]
    ring
  rw [e, smul_zero, add_zero, smul_smul, he]

variable {M : Type*} [AddCommGroup M] [Module K M]
  (a b z : K) [VertexModule K (W1Inf K a b z) M] (v : M)

local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "A" => M2 (sigma₂ a b) (sigma₃ a b)
local notation "π" => yangianAction a b z M

/-- The quotient map from M2 onto the shifted orbit. -/
def translate : (A) →ₗ[K] VertexAlgebraTools.Induction.orbit (B) (π) v :=
  (LinearMap.applyₗ v ∘ₗ (m2Action a b z M).toLinearMap).codRestrict _ fun x =>
    (mem_orbit _ _ _).mpr ⟨⟨_, range_le_shifted _ _ ⟨x, rfl⟩⟩, rfl⟩

/-- Every vector of the shifted orbit is an M2 translate. -/
theorem translate_onto : Function.Surjective (translate a b z v) := by
  intro u
  obtain ⟨y, hy⟩ := (mem_orbit _ _ _).mp u.property
  have he : π y ∈ (B).map (π) := ⟨y, y.property, rfl⟩
  rw [shiftedAction_eq_m2Action] at he
  obtain ⟨x, hx⟩ := he
  exact ⟨x, Subtype.ext ((congrArg (fun f : Module.End K M => f v) hx).trans hy)⟩

/-- Relative energy above a chosen ground weight. -/
def orbitDegree (h : K) :=
  relativeDegree (2*h) (orbitAction (B) (π) v (degreeMode _ _))

variable {a b z v}

/-- Relative energy on a cyclic vector is computed by the intrinsic diagonal commutator. -/
theorem degree_translate {h : K} (hh : modeL a b z M 0 v = h • v) (x : A) :
    orbitDegree a b z v h (translate a b z v x) =
      translate a b z v (x * M2.t _ _ 1 1 - M2.t _ _ 1 1 * x) := by
  have he : π (psi _ _ 2) v = (2*h) • v := by
    rw [yangianAction_psi, yangianPsi_two, LinearMap.smul_apply, hh, smul_smul]
  apply Subtype.ext
  change ratInv K 2 • (π (psi _ _ 2) (π (m2ToYangian _ _ x) v) - (2*h) • π (m2ToYangian _ _ x) v) =
    π (m2ToYangian _ _ (x * M2.t _ _ 1 1 - M2.t _ _ 1 1 * x)) v
  rw [diagonal_degree, Ring.lie_def, map_smul, map_sub, map_mul, map_mul, LinearMap.smul_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, he, map_smul]

end W1Infinity.Yangian.Shifted
