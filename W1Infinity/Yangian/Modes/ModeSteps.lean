module

public import W1Infinity.Yangian.Modes.BoundFiltration
public import W1Infinity.Yangian.Modes.Action
import W1Infinity.Yangian.Modes.FullyFaithful
import W1Infinity.Yangian.Modes.FieldSteps

/-!
# The indices of the generating fields

The Yangian generators have their prescribed charges. Conversely the
commutator formulas reconstruct the indices of all the J, L and V modes
from the Yangian action on any vertex module.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]
  {a b z : R} [VertexModule R (W1Inf R a b z) M] {F : ℤ → Submodule R M}

/-- Compatibility with the modes of the three generating fields. -/
structure GeneratorSteps (a b z : R) {M : Type*} [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R a b z) M] (F : ℤ → Submodule R M) : Prop where
  current : ∀ n, modeJ a b z M n ∈ energyStep F n
  stress : ∀ n, modeL a b z M n ∈ energyStep F n
  third : ∀ n, modeV a b z M n ∈ energyStep F n

/-- The lowering currents shift every compatible filtration down by one. -/
theorem GeneratorSteps.lower (h : GeneratorSteps a b z F) (j : ℕ) :
    yangianF a b z M j ∈ energyStep F 1 := by
  have ht : yangianT a b z M ∈ energyStep F 0 := by
    unfold yangianT hamiltonian
    apply Submodule.smul_mem
    refine add_mem (sub_mem (add_mem (h.third 0)
      ((energyStep F 0).smul_mem _ (FieldSteps.bilocal_step (smooth_modeJ a b z M) h.current)))
      ((energyStep F 0).smul_mem _ (h.stress 0))) ((energyStep F 0).smul_mem _ ?_)
    exact energyStep_mul (h.current 0) (h.current 0)
  unfold yangianF
  induction j with
  | zero => exact neg_mem (h.current 1)
  | succ j ih =>
    rw [fMode]
    exact neg_mem (energyStep_lie ht ih)

/-- Reconstructing every generating mode preserves the canonical filtration. -/
theorem generatorSteps_canonical (a b z : R) (M : Type*) [AddCommGroup M] [Module R M]
    [VertexModule R (W1Inf R a b z) M] : GeneratorSteps a b z (boundFiltration (yangianAction a b z M)) := by
  let π := yangianAction a b z M
  let G := boundFiltration π
  have he (j) : yangianE a b z M j ∈ energyStep G (-1) := by
    rw [← yangianAction_e]
    exact (hasCharge_e _ _ _).step π
  have hf (j) : yangianF a b z M j ∈ energyStep G 1 := by
    rw [← yangianAction_f]
    simpa only [neg_neg] using (hasCharge_f _ _ j).step π
  have hp (j) : yangianPsi a b z M j ∈ energyStep G 0 := by
    rw [← yangianAction_psi]
    simpa only [neg_zero] using (hasCharge_psi _ _ j).step π
  have hL₁ := he 1
  rw [yangianE_one] at hL₁
  have hL₂ := neg_mem (hf 1)
  rw [yangianF_one, neg_neg] at hL₂
  have hJ₀ := hp 1
  rw [yangianPsi_one] at hJ₀
  have hJ₁ : modeJ a b z M 1 ∈ energyStep G 1 :=
    neg_neg (modeJ a b z M 1) ▸ neg_mem (hf 0)
  have h := currentModes a b z M
  have hJ := FieldSteps.current_steps h.LJ (he 0) hJ₁ hJ₀ hL₁ hL₂
  have hL₀ : modeL a b z M 0 ∈ energyStep G 0 :=
    energyStep_cancel (k := 2) two_ne_zero (by simpa [yangianPsi_two] using hp 2)
  have ht : yangianT a b z M ∈ energyStep G 0 := by
    refine energyStep_cancel (k := 6) (by omega) ?_
    have := sub_mem (hp 3) ((energyStep G 0).smul_mem (2 * (sigma₃ a b * z)) hL₀)
    rw [yangianPsi_three, add_sub_cancel_right] at this
    exact_mod_cast this
  have hV := FieldSteps.modeV_zero_step (V := modeV a b z M) (p := sigma₃ a b) (z := z)
    (smooth_modeJ a b z M) hJ hL₀ ht
  obtain ⟨hl, hv⟩ := FieldSteps.steps_of_current (s := sigma₂ a b) (p := sigma₃ a b) (z := z)
    (fun m => by simpa using h.JV m 0) (fun m => by simpa using h.LV m 0) hJ hL₀ hV
  exact ⟨hJ, hl, hv⟩

end W1Infinity.W1Inf
