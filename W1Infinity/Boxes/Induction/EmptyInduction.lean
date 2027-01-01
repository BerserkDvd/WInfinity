module

public import W1Infinity.Boxes.Induction.LegInduction

import W1Infinity.Boxes.Modules.PlanePartitionModules
import VertexAlgebraTools.Induction.OrbitCriterion
import W1Infinity.Yangian.InducedModules.VacuumBasis

/-!
# Induction for the empty triple of diagrams

Off the corner grid the universal vacuum is simple. The dual highest
function is again the vacuum function. Transporting the annihilator of
the vacuum therefore gives defining relations in the shifted algebra.
At a corner the strict character deficit applies even to the empty triple.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf
open VertexModule (IsIrreducible)
open W1Inf.RationalModules

attribute [local instance] VertexModule.adjoint

variable {K M : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  {a b z : K} [VertexModule K (W1Inf K a b z) M] {ω : ℕ → K} {v : M}

local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "B" => shifted (sigma₂ a b) (sigma₃ a b)
local notation "W" => W1Inf K a b z
local notation "G" => vacuumGenerators (sigma₂ a b) (sigma₃ a b) z

private theorem vacuum_kernel (hab : LinearIndependent ℚ ![a, b])
    (hz : ∀ N : Box, sigma₃ a b * z + boxWeight a b N ≠ 0)
    (hM : IsIrreducible K (W) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = vacSeq z) (y : Y) :
    yangianAction a b z M y v = 0 ↔ inducedVacuumMap a b z (Submodule.Quotient.mk y) = 0 := by
  have he : ω = 0 := highestPsi_injective a b z (hω.trans (funext (highestPsi_vac a b z)).symm)
  subst ω
  obtain ⟨⟨f, ⟨hf, hfv⟩, -⟩, hb⟩ := hv.existsUnique_isHom hv0 hM (isHighestWeight_vac a b z) vac_ne_zero
    (isSimple_of_forall_boxWeight hab z hz).isIrreducible
  change _ ↔ yangianAction a b z (W) y (vac (𝕜 := K)) = 0
  rw [← hfv, ← isHom_iff_yangian.mp hf y v]
  exact (map_eq_zero_iff f (hb f hf hfv).1).symm

private theorem conjugate_kernel (hab : LinearIndependent ℚ ![a, b])
    (hz : ∀ N : Box, sigma₃ a b * z + boxWeight a b N ≠ 0)
    (hM : IsIrreducible K (W) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z (fun _ => ⊥)) (y : Y) :
    conjugateAction a b z M y v = 0 ↔ inducedVacuumMap a b z (Submodule.Quotient.mk y) = 0 := by
  have hs := sigma₃_ne_zero_of_independent hab
  rw [legsSeq_bot hs] at hω
  have hd : HasDivisor (sigma₃ a b) (highestPsi a b z ω) {-(sigma₃ a b*z)} {0} := by
    rw [hω]
    exact (hasZerosPoles_ite (sigma₃ a b) z).hasDivisor
  obtain ⟨ω', hv', hd'⟩ := hv.exists_dualModule_hasDivisor hv0 hd
  have hi := isIrreducible_dualModule_iff.mpr hM
  let := dualModule a b z M
  refine vacuum_kernel hab hz hi hv' hv0 ?_ y
  have hp : HasZerosPoles (sigma₃ a b) (highestPsi a b z ω') [(-(sigma₃ a b*z), 0)] := by
    apply hasDivisor_coe_iff.mp
    simpa using hd'
  exact hp.unique hs (hasZerosPoles_ite (sigma₃ a b) z)

/-- For empty legs, induction gives the conjugate simple module precisely
when the scaled level avoids every negative box weight. -/
theorem empty_induction_iff (hab : LinearIndependent ℚ ![a, b])
    (hM : IsIrreducible K (W) M) (hv : W1Inf.IsHighestWeight a b z M ω v) (hv0 : v ≠ 0)
    (hω : highestPsi a b z ω = legsSeq a b z (fun _ => ⊥))
    (w : Module.Basis WMonomial (B).op (Y)) (hw : ∀ m, w m = lowerWord _ _ m) :
    Function.Bijective (legEvaluation a b z v) ↔ ∀ N : Box, sigma₃ a b * z + boxWeight a b N ≠ 0 := by
  refine ⟨fun h _ hz => legEvaluation_not_injective hab hz hM hv hv0 hω w hw h.1,
    fun hz => ⟨?_, legEvaluation_surjective hM hv0⟩⟩
  have e := conjugate_kernel hab hz hM hv hv0 hω
  refine Induction.evaluate_injective_of_relations B (conjugateAction a b z M) v (G) ?_ ?_ ?_
  · rintro y ((rfl | rfl) | ⟨d, rfl⟩)
    · exact (B).sub_mem ((shifted_le_iff.mp (le_refl _)).2.2 0) ((B).algebraMap_mem z)
    · exact range_le_shifted _ _ ⟨_, rfl⟩
    · exact range_le_shifted _ _ ⟨_, rfl⟩
  · intro y hy
    have hm : y ∈ vacuumRelations (sigma₂ a b) (sigma₃ a b) z := Submodule.subset_span ⟨1, y, hy, one_mul _⟩
    exact (e y).mpr (by rw [(Submodule.Quotient.mk_eq_zero _).mpr hm, map_zero])
  · intro y hy
    exact (Submodule.Quotient.mk_eq_zero _).mp ((inducedVacuum_bijective_of_basis a b z w hw).1
      ((e y).mp hy |>.trans (map_zero _).symm))

end W1Infinity.Yangian.Shifted
