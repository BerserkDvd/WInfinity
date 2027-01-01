module

public import W1Infinity.Yangian.ScalarExtension.ModeSpecialization
public import W1Infinity.Yangian.Shifted.Generation
public import W1Infinity.Yangian.ScalarExtension.M2Specialization

/-!
# Specialization of the M2 homomorphism and the shifted subalgebra

A ring homomorphism taking the two parameters to the new ones gives a map of the affine Yangians.
Over `ℚ`-algebras the two coefficient maps commute with `m2ToYangian`. Thus both
membership in the image and relations in the kernel specialize, even at degenerate parameters.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian

open VertexAlgebraTools

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R S : Type*} [CommRing R] [CommRing S]
  (g : R →+* S) {σ₂ σ₃ : R} {τ₂ τ₃ : S} (h₂ : g σ₂ = τ₂) (h₃ : g σ₃ = τ₃)

namespace Shifted

open AffineYangian

variable [Algebra ℚ R] [Algebra ℚ S]

/-- Each M2 mode specializes to the same mode at the new parameters. -/
@[simp] theorem specialize_m2Mode (n m : ℕ) :
    specialize g h₂ h₃ (m2Mode σ₂ σ₃ n m) = m2Mode τ₂ τ₃ n m := by
  have had (x y : AffineYangian σ₂ σ₃) (k : ℕ) :
      specialize g h₂ h₃ (adIter x k y) = adIter (specialize g h₂ h₃ x) k (specialize g h₂ h₃ y) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [adIter, Ring.lie_def, map_sub, map_mul, ih]
  unfold m2Mode
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact specialize_psi g h₂ h₃ 1
    | succ m =>
      simp only [raise_zero, vertical, vert, map_neg, specialize_smul, map_ratAlgebraMap, had, specialize_f]
  | succ n ih =>
    rw [raise, raise, specialize_smul, ratInv, ratInv, map_ratAlgebraMap]
    simp only [Ring.lie_def, map_sub, map_mul, ih]
    simp only [energy, Ring.lie_def, map_sub, map_mul, specialize_e]

/-- The square of M2 and affine Yangian coefficient maps commutes on every element. -/
theorem specialize_m2ToYangian (x : M2 σ₂ σ₃) :
    specialize g h₂ h₃ (m2ToYangian σ₂ σ₃ x) = m2ToYangian τ₂ τ₃ (M2.specialize g h₂ h₃ x) := by
  induction x using M2.induction with
  | scalar r => rw [AlgHom.commutes, specialize_scalar, M2.specialize_scalar, AlgHom.commutes]
  | mode n m => rw [m2ToYangian_t, specialize_m2Mode, M2.specialize_t, m2ToYangian_t]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, hx, hy]

/-- Any relation killed by the M2 homomorphism remains in its kernel after specialization. -/
theorem specialize_m2ToYangian_eq_zero {x : M2 σ₂ σ₃} (hx : m2ToYangian σ₂ σ₃ x = 0) :
    m2ToYangian τ₂ τ₃ (M2.specialize g h₂ h₃ x) = 0 := by
  rw [← specialize_m2ToYangian, hx, map_zero]

/-- A relation expressing an element in the M2 image specializes along any ring map. -/
theorem specialize_mem_range {x : AffineYangian σ₂ σ₃} (hx : x ∈ (m2ToYangian σ₂ σ₃).range) :
    specialize g h₂ h₃ x ∈ (m2ToYangian τ₂ τ₃).range := by
  rw [AlgHom.mem_range] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨_, (specialize_m2ToYangian g h₂ h₃ a).symm⟩

end Shifted
end W1Infinity.Yangian
