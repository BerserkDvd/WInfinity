module

public import W1Infinity.Yangian.InducedModules.VacuumSpan
public import W1Infinity.Yangian.Cuts.LoopDegree
import W1Infinity.StressWeights
import W1Infinity.Triangular

/-!
# Injectivity of evaluation on the induced vacuum

The negative words produce states of exactly the same weights as the ordinary
monomials. Sending those monomials to the negative words gives a surjection
onto the induced quotient. Composing with evaluation gives a weight-preserving
surjective endomorphism, hence an automorphism by finiteness in every weight.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open GeneratingFunctions W1Infinity.Yangian Yangian.Shifted

attribute [local instance] VertexModule.adjoint
attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] (a b z : R)

local notation "s" => sigma₂ a b
local notation "σ" => sigma₃ a b
local notation "W" => W1Inf R a b z
local notation "Y" => AffineYangian (s) (σ)
local notation "ρ" => yangianAction a b z (W)
local notation "v" => (vac (𝕜 := R) : W)

/-- Each negative word creates a state of its prescribed weight. -/
theorem vacuumWord_weight (m : WMonomial) :
    inducedVacuumMap a b z (vacuumWord (s) (σ) z m) ∈ wt R a b z (wMonWeight m) := by
  let x := lowerWord (s) (σ) m
  change ρ x (v) ∈ _
  apply mem_wt_of_stress_one
  have h := congrArg (fun y : Y => ρ y (v)) (lowerWord_charge (s) (σ) m)
  change ρ ⁅AffineYangian.psi (s) (σ) 2, x⁆ (v) = ρ ((2 * (wMonWeight m : R)) • x) (v) at h
  rw [Ring.lie_def, map_sub, map_mul, map_mul, yangianAction_psi, yangianPsi_two, map_smul,
    LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply] at h
  have hv : modeL a b z (W) 0 (v) = 0 := prod_vac_nonneg _ _ (by omega)
  rw [hv, smul_zero, map_zero, sub_zero, mul_smul] at h
  have hi : ratInv R 2 * 2 = 1 := by
    rw [mul_comm]
    simpa using two_mul_ratInv (R := R) 0
  have he := congrArg (fun y : W => ratInv R 2 • y) h
  rw [smul_smul, hi, one_smul, smul_smul, hi, one_smul] at he
  exact he

/-- Send the ordinary monomial basis to the negative words in the induced module. -/
def vacuumWordMap : (W) →ₗ[R] InducedVacuum (s) (σ) z :=
  basis.constr R (vacuumWord (s) (σ) z)

/-- If the negative words are a right basis then vacuum evaluation is bijective. -/
theorem inducedVacuum_bijective_of_basis
    (w : Module.Basis WMonomial (shifted (s) (σ)).op (Y)) (hw : ∀ m, w m = lowerWord (s) (σ) m) :
    Function.Bijective (inducedVacuumMap a b z) := by
  have hs : Function.Surjective (vacuumWordMap a b z) := by
    rw [← LinearMap.range_eq_top, vacuumWordMap, Module.Basis.constr_range]
    exact vacuumWord_span _ _ _ w hw
  let F := (inducedVacuumMap a b z).comp (vacuumWordMap a b z)
  have hF {n : ℕ} {x : W} (hx : x ∈ wt R a b z n) : F x ∈ wt R a b z n := by
    refine wt_induction (p := fun y => F y ∈ wt R a b z n) ?_ ?_ ?_ ?_ hx
    · rw [map_zero]; exact zero_mem _
    · intro y u hy hu; rw [map_add]; exact add_mem hy hu
    · intro c y hy; rw [map_smul]; exact Submodule.smul_mem _ _ hy
    · intro m hm
      unfold F
      rw [← hm, LinearMap.comp_apply, vacuumWordMap, Module.Basis.constr_basis]
      exact vacuumWord_weight a b z m
  have hi := injective_of_preserves F hF ((inducedVacuum_surjective a b z).comp hs)
  refine ⟨?_, inducedVacuum_surjective a b z⟩
  intro x y
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  exact fun h => congrArg (vacuumWordMap a b z) (hi (show F x = F y from h))

end W1Infinity.W1Inf
