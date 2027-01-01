module

public import W1Infinity.Yangian.Induction.Right
public import W1Infinity.Yangian.InducedModules.InductionCharacter

/-!
# Induction and its character

A module for the shifted algebra induces to a direct sum indexed by negative
words. A homogeneous basis of finite multiplicities gives the character formula
at every specialization. The MacMahon series is evaluated coefficient by
coefficient in `W1Infinity.macMahon_mul_prod`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.Shifted W1Infinity.Fock
open VertexAlgebraTools.Induction

variable {R M J : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {s p : R} (ρ : shifted s p →ₐ[R] Module.End R M)

/-- The underlying module of induction, with no freeness assumption on the inducing module. -/
theorem induction_directSum :
    ∃ e : (WMonomial →₀ M) ≃ₗ[R] Induced ρ,
      ∀ m x, e (Finsupp.single m x) = Induction.pure ρ (lowerWord s p m) x := by
  obtain ⟨w, hw⟩ := right_basis s p
  exact ⟨directSum ρ w, fun m x => by rw [directSum_single, hw]⟩

/-- On a homogeneous basis of finite multiplicities the additional character factor is MacMahon. -/
theorem induction_character [Nontrivial R] (b : Module.Basis J R M)
    (h : R) (d : J → ℕ) [∀ n, Finite {j // d j = n}]
    (hb : ∀ j, ρ (degreeMode s p) (b j) = (h + 2 * (d j : R)) • b j) :
    eigenCharacter (relativeDegree h (action ρ (AffineYangian.psi s p 2))) =
      macMahon * eigenCharacter (relativeDegree h (ρ (degreeMode s p))) := by
  obtain ⟨w, hw⟩ := right_basis s p
  exact character_of_right_basis ρ b w hw h d hb

end W1Infinity.YangianCharts
