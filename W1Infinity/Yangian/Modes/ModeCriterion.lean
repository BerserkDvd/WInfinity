module

public import W1Infinity.Yangian.Modes.ModeExistence

/-!
# The image on modules with a lower bound

On the vertex side require a compatible exhaustive nonnegative
filtration. On the Yangian side require the level and a bound on
lowering words for each vector. The vertex structure, when it
exists, is determined even amongst all weak structures.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools Yangian.AffineYangian

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {a b z : R}

local notation "W" => W1Inf R a b z
local notation "Y" => Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b)

/-- The action as a function of the vertex module structure. -/
def onModule (D : VertexModule R (W) M) : (Y) →ₐ[R] Module.End R M :=
  @yangianAction R _ _ a b z M _ _ D

/-- A Yangian action comes from at most one weak vertex action on a given space. -/
theorem onModule_injective :
    Function.Injective (onModule (a := a) (b := b) (z := z) (M := M)) := by
  intro D E h
  have hi := (@isHom_iff_yangian R _ _ a b z M M _ _ D _ _ E LinearMap.id).mpr
    (fun y v => LinearMap.congr_fun (DFunLike.congr_fun h y) v)
  have e : D.act = E.act := funext fun n => LinearMap.ext fun c => LinearMap.ext fun v => hi n c v
  cases D
  cases E
  congr

/-- Existence, uniqueness and the parameter and filtration tests in a single statement. -/
theorem AllBounded.criterion (h : AllBounded.{u, v} a b z) (ρ : (Y) →ₐ[R] Module.End R M) :
    (∃! D : VertexModule R (W) M, onModule D = ρ ∧
      letI := D
      ∃ F : ℤ → Submodule R M, EnergyFiltration F ∧ ModeSteps a b z F) ↔
      ρ (psi _ _ 0) = algebraMap R _ z ∧ LowerBounded ρ := by
  constructor
  · rintro ⟨D, ⟨rfl, hD⟩, _⟩
    let := D
    refine ⟨?_, (lowerBounded_iff_modeSteps a b z M).mpr hD⟩
    change yangianAction a b z M (psi _ _ 0) = _
    rw [yangianAction_psi, yangianPsi_zero, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨hz, hb⟩
    obtain ⟨D, he⟩ := h M ρ hz hb
    refine ⟨D, ⟨he, ?_⟩, fun E hE => onModule_injective (hE.1.trans he.symm)⟩
    exact (lowerBounded_iff_modeSteps a b z M).mp (by rwa [he])

end W1Infinity.W1Inf
