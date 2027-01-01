module

public import W1Infinity.Yangian.Modes.Modes
public import W1Infinity.Yangian.Symmetric.SymmetricCriterion

/-!
# The module equivalence at arbitrary symmetric parameters

The construction over the splitting algebra applies to a finite
product of copies of the given module. The three invariant fields
detect the filtration and determine the entire vertex action.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian

universe u v

/-- The mode criterion without roots, with uniqueness on the given underlying module. -/
theorem symmetric_mode_criterion {R : Type u} [CommRing R] [Algebra ℚ R] (s p z : R)
    {M : Type v} [AddCommGroup M] [Module R M] (ρ : AffineYangian s p →ₐ[R] Module.End R M) :
    (∃! D : VertexModule R (W1Sym R s p z) M,
      letI := D
      W1Sym.Corresponds s p z ρ ∧
        ∃ F : ℤ → Submodule R M, EnergyFiltration F ∧ W1Sym.FieldFiltration s p z F) ↔
      ρ (psi s p 0) = algebraMap R _ z ∧ LowerBounded ρ := by
  constructor
  · rintro ⟨D, ⟨h, hF⟩, _⟩
    let := D
    exact ⟨h.psi_zero.trans (Algebra.algebraMap_eq_smul_one z).symm, h.bound_iff.mpr hF⟩
  · rintro ⟨hz, hb⟩
    obtain ⟨D, hD⟩ := W1Sym.bounded_of_roots s p z (fun _ _ _ x y c => all_modes x y c) ρ hz hb
    exact ⟨D, ⟨hD, hD.bound_iff.mp hb⟩, fun E hE => W1Sym.unique_vertex (D := E) (E := D) hE.1 hD⟩

end W1Infinity.YangianCharts
