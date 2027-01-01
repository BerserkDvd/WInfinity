module

public import W1Infinity.Yangian.Induction.Right
public import W1Infinity.Yangian.InducedModules.VacuumBasis

/-!
# The universal vacuum is induced

For every pair of roots in a `ℚ`-algebra and every level, evaluation gives
the isomorphism from the explicit quotient by the inducing relations.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.Yangian.Shifted

variable {R : Type*} [CommRing R] [Algebra ℚ R] (a b z : R)

/-- The quotient induced from the M2 augmentation maps bijectively to the vacuum. -/
theorem inducedVacuum_bijective : Function.Bijective (W1Inf.inducedVacuumMap a b z) := by
  obtain ⟨w, hw⟩ := right_basis (sigma₂ a b) (sigma₃ a b)
  exact W1Inf.inducedVacuum_bijective_of_basis a b z w hw

/-- The induced vacuum, including at special levels and over rings with zero divisors. -/
def inducedVacuumEquiv :
    InducedVacuum (sigma₂ a b) (sigma₃ a b) z ≃ₗ[R] W1Inf R a b z :=
  LinearEquiv.ofBijective _ (inducedVacuum_bijective a b z)

/-- On the regular module the equivalence is evaluation on the vacuum. -/
@[simp] theorem inducedVacuumEquiv_mk (x : Yangian.AffineYangian (sigma₂ a b) (sigma₃ a b)) :
    inducedVacuumEquiv a b z (Submodule.Quotient.mk x) = W1Inf.vacuumEvaluation a b z x := rfl

end W1Infinity.YangianCharts
