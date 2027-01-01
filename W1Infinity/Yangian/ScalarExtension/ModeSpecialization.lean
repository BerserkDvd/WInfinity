module

public import W1Infinity.Yangian.Level.Specialization
public import W1Infinity.Yangian.Shifted.Modes

/-!
# Specialization of the shifted subalgebra over commutative rings

The change of coefficients of the affine Yangian maps the shifted subalgebra into the shifted
subalgebra (`specialize_mem_shifted`). It suffices to check the three families of generators.
Since each mode goes to the mode with the same index, the omitted mode `e₀` is never needed.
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

/-- The shifted subalgebra specializes along every change of parameters, even before
assuming that the base rings are `ℚ`-algebras. -/
theorem specialize_mem_shifted {x : AffineYangian σ₂ σ₃} (hx : x ∈ shifted σ₂ σ₃) :
    specialize g h₂ h₃ x ∈ shifted τ₂ τ₃ := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨he, hf, hp⟩ := shifted_le_iff.mp (le_refl (shifted τ₂ τ₃))
    rcases hx with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [specialize_e]; exact he j
    · rw [specialize_f]; exact hf j
    · rw [specialize_psi]; exact hp j
  | algebraMap r => rw [specialize_scalar]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end Shifted
end W1Infinity.Yangian
