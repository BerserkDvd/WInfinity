module

public import VertexAlgebraTools.Algebra.BasisDescent

/-!
# Descent of a spanning assertion

If the image of a submodule spans after a faithfully flat extension,
then the original inclusion is surjective. If `W` is `S ⊗ V` itself, this is
the case `q = ⊤` of Mathlib's `Submodule.baseChange_injective`.
-/

@[expose] public section

namespace VertexAlgebraTools

open TensorProduct

variable {R S V W : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]

/-- A submodule is the whole space if its image spans after faithfully flat base change. -/
theorem eq_top_of_span_extension (e : S ⊗[R] V ≃ₗ[S] W) (A : Submodule R V)
    (h : Submodule.span S ((fun v => e (1 ⊗ₜ[R] v)) '' (A : Set V)) = ⊤) : A = ⊤ := by
  let f := A.subtype.baseChange S
  have he : LinearMap.range (e.toLinearMap.comp f) = ⊤ := by
    rw [← top_le_iff, ← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨1 ⊗ₜ[R] (⟨v, hv⟩ : A), ?_⟩
    rw [LinearMap.comp_apply, LinearMap.baseChange_tmul]
    rfl
  have hf : Function.Surjective A.subtype := by
    apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective R S A.subtype).mp
    intro t
    obtain ⟨v, hv⟩ := LinearMap.range_eq_top.mp he (e t)
    exact ⟨v, e.injective hv⟩
  rwa [← LinearMap.range_eq_top, A.range_subtype] at hf

end VertexAlgebraTools
