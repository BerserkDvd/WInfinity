module

public import W1Infinity.Yangian.VertexModules.M2Action
public import W1Infinity.Yangian.VertexModules.ModuleBaseChange
public import W1Infinity.Yangian.ScalarExtension.Specialization

/-!
# Semilinear intertwiners for the M2 action

The map from M2 to the affine Yangian commutes with specialization. Hence restriction
of W modules transports all M2 operators. Conversely, to recover the W action from
M2 one also checks the single creation mode `J₋₁`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools VertexModule Yangian.Shifted

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
  (g : R →+* S) (ε₁ ε₂ ψ : R)
  {M N : Type*} [AddCommGroup M] [Module R M] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
  [AddCommGroup N] [Module S N] [VertexModule S (W1Inf S (g ε₁) (g ε₂) (g ψ)) N]

local notation "φ" => map (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) g rfl rfl rfl
local notation "hφ" => map_isVertexHom (ε₁ := ε₁) (ε₂ := ε₂) (ψ := ψ) g rfl rfl rfl
local notation "sp" => M2.specialize g (map_sigma₂ g ε₁ ε₂) (map_sigma₃ g ε₁ ε₂)

/-- The M2 action on a pulled-back module is restriction along `M2.specialize`. -/
theorem pullback_m2Action (a : M2 (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂)) (v : N) :
    letI := Module.compHom N g
    letI := pullback N hφ
    m2Action ε₁ ε₂ ψ N a v = m2Action (g ε₁) (g ε₂) (g ψ) N (sp a) v := by
  simp only [m2Action, AlgHom.comp_apply, pullback_yangianAction, specialize_m2ToYangian]

/-- A semilinear map of W modules intertwines all vertex operators precisely when it
intertwines `J₋₁` and all M2 operators along the coefficient map. -/
theorem isHomOver_iff_m2 (F : M →ₛₗ[g] N) :
    IsHomOver φ F ↔
      (∀ v, F (modeJ ε₁ ε₂ ψ M (-1) v) = modeJ (g ε₁) (g ε₂) (g ψ) N (-1) (F v)) ∧
      (∀ a v, F (m2Action ε₁ ε₂ ψ M a v) = m2Action (g ε₁) (g ε₂) (g ψ) N (sp a) (F v)) := by
  let := Module.compHom N g
  let := pullback N hφ
  rw [isHomOver_iff hφ, isHom_iff_m2]
  simp only [pullback_modeJ, pullback_m2Action]
  rfl

/-- Equivalently, one may test the shifted Yangian and the single missing mode.
Only the inclusion of the M2 image in the shifted algebra is needed in the converse. -/
theorem isHomOver_iff_shifted (F : M →ₛₗ[g] N) :
    IsHomOver φ F ↔
      (∀ v, F (modeJ ε₁ ε₂ ψ M (-1) v) = modeJ (g ε₁) (g ε₂) (g ψ) N (-1) (F v)) ∧
      (∀ a ∈ shifted (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂), ∀ v, F (yangianAction ε₁ ε₂ ψ M a v) =
        yangianAction (g ε₁) (g ε₂) (g ψ) N
          (Yangian.AffineYangian.specialize g (map_sigma₂ g ε₁ ε₂) (map_sigma₃ g ε₁ ε₂) a) (F v)) := by
  constructor
  · intro h
    exact ⟨map_modeJ_of_isHomOver g ε₁ ε₂ ψ F h (-1),
      fun a _ => (isHomOver_iff_yangian g ε₁ ε₂ ψ F).mp h a⟩
  · rintro ⟨hJ, hs⟩
    refine (isHomOver_iff_m2 g ε₁ ε₂ ψ F).mpr ⟨hJ, fun a v => ?_⟩
    have h := hs _ (range_le_shifted _ _ (AlgHom.mem_range_self (m2ToYangian _ _) a)) v
    rw [specialize_m2ToYangian] at h
    exact h

end W1Infinity.W1Inf
