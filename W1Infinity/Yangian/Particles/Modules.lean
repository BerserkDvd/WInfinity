module

public import W1Infinity.Yangian.Modes.ModeValues
public import W1Infinity.Yangian.Particles.CurrentActions

import W1Infinity.Yangian.EnergyModes
import W1Infinity.Yangian.VertexModules.M2Action

/-!
# Modules of `W_{1+∞}` as actions with creation operators

`isCurrentAction_module`: on every module of `W_{1+∞}`, at every level `ψ`, the operator `energyOp` and the modes
`J_n` of the current are an action of the algebra of M2 branes with creation operators. So particles of any kinds can
be added (`IsCurrentAction.particle`). `isCurrentAction_zero` is the trivial action, of level zero. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Particles

open VertexAlgebraTools GeneratingFunctions Shifted
open W1Inf

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Every module of `W_{1+∞}` is an action of the algebra of M2 branes with creation operators**, with the modes of
the current and `energyOp`. -/
theorem isCurrentAction_module (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] :
    IsCurrentAction (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ (energyOp ε₁ ε₂ ψ M) (modeJ ε₁ ε₂ ψ M) := by
  have h := currentModes ε₁ ε₂ ψ M
  have hE : energyOp ε₁ ε₂ ψ M = h.energy := rfl
  refine ⟨?_, h.JJ, ?_, ?_, ?_, ?_⟩
  · have e := IsM2Action.of_hom (m2Action ε₁ ε₂ ψ M)
    simpa only [m2Action_vertical, m2Action_energy] using e
  · rw [hE]
    exact h.lie_raise_one_J
  · rw [hE]
    exact h.lie_J_energy_J
  · rw [hE]
    exact h.lie_raise_two_J
  · rw [hE]
    exact h.lie_J_raise_three

/-- The trivial action, in which all operators are zero, has level zero. -/
theorem isCurrentAction_zero (σ₂ σ₃ : R) (𝒪 : Type*) [Ring 𝒪] [Algebra R 𝒪] :
    IsCurrentAction σ₂ σ₃ 0 (0 : 𝒪) fun _ => 0 := by
  have hr : ∀ n m, raise R (0 : 𝒪) (fun _ => 0) n m = 0 := fun n m => by
    rcases n with _ | n
    · rfl
    · rw [raise, zero_lie, smul_zero]
  refine ⟨⟨⟨fun q _ n => zero_lie _, fun d => zero_lie _, by simp, fun d => by simp, fun d => by simp⟩, fun d => ?_⟩,
    fun m n => ?_, fun q k => ?_, fun j k => ?_, fun k => ?_, fun k => ?_⟩
  · simp [hr]
  · simp
  · simp
  · simp
  · simp
  · simp

end W1Infinity.Yangian.Particles
