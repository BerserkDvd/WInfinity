module

public import W1Infinity.Yangian.ScalarExtension.WordCriterion
public import W1Infinity.Yangian.HighestWeight.QuasiFinite
import VertexAlgebraTools.Induction.StableBasis
import W1Infinity.Boxes.Legs.LegTypeMissing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Module

/-!
# A homogeneous basis for the shifted orbit

The degree operator belongs to the shifted algebra. Thus the shifted orbit
is a stable subspace, and the grading on the simple quasi-finite highest
module restricts to a grading of the orbit with finite multiplicities.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexSuperAlgebra GeneratingFunctions W1Infinity.Yangian Yangian.Shifted Yangian.AffineYangian
open VertexAlgebraTools.Induction

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M}

local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "π" => yangianAction a b z M
local notation "L" => modeL a b z M 0

/-- Restriction of the energy grading to the shifted orbit. -/
theorem IsHighestWeight.orbit_basis (hv : IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hM : VertexModule.IsIrreducible K (W1Inf K a b z) M) (hf : IsQuasiFinite a b z M)
    {h : K} (hh : L v = h • v) :
    ∃ (d : ℕ → ℕ) (u : Module.Basis (Σ j, Fin (d j)) K (Induction.orbit (B) (π) v)),
      ∀ i, ((L) - h • 1) (u i) = (i.1 : K) • (u i).val := by
  have _ : CharZero K := algebraRat.charZero K
  apply stable_basis
  · simp_rw [eigenspace_sub_smul_one]
    exact hv.iSup_eigenspace_eq_top hh (hM.generated_eq_top hv0)
  · intro x hx
    have h2 : π (psi (sigma₂ a b) (sigma₃ a b) 2) x ∈ Induction.orbit (B) (π) v :=
      (orbitAction (B) (π) v (degreeMode _ _) ⟨x, hx⟩).property
    rw [yangianAction_psi, yangianPsi_two, LinearMap.smul_apply] at h2
    have h1 := (Induction.orbit (B) (π) v).smul_mem (ratHalf K) h2
    rw [smul_smul, mul_comm, two_mul_ratHalf, one_smul] at h1
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact sub_mem h1 ((Induction.orbit (B) (π) v).smul_mem _ hx)
  · intro j
    rw [eigenspace_sub_smul_one]
    exact hf.finiteDimensional _

/-- Transfer the relative degree to the Cartan mode used in induction. -/
theorem psi_two_relative {h : K} {n : ℕ} {x : M} (hx : ((L) - h • 1) x = (n : K) • x) :
    π (psi (sigma₂ a b) (sigma₃ a b) 2) x = (2*h + 2*(n : K)) • x := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_iff_eq_add] at hx
  rw [yangianAction_psi, yangianPsi_two, LinearMap.smul_apply, hx]
  module

end W1Infinity.W1Inf
