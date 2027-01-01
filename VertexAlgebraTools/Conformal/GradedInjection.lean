module

public import VertexAlgebraTools.Conformal.EnergyOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Detecting injectivity by a second homogeneous family

Suppose a module has a homogeneous basis of finite multiplicity. A linear map
is injective if the images of another family with the same degrees are
linearly independent. In each degree the new family then has full rank.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {K M N I : Type*} [Field K] [Algebra ℚ K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (b : Module.Basis I K M) (d : I → ℕ) [∀ n, Finite {i // d i = n}]
  (E : Module.End K M) (hb : ∀ i, E (b i) = (d i : K) • b i)
  {v : I → M} (hv : ∀ i, E (v i) = (d i : K) • v i)

include hb hv in
/-- Changing a homogeneous basis to an independent family of the same degrees gives a surjection. -/
theorem surjective_constr_of_grading (hi : LinearIndependent K v) : Function.Surjective (b.constr K v) := by
  let F := b.constr K v
  have hinj : Function.Injective F := b.injective_constr_of_linearIndependent hi
  have hc : E.comp F = F.comp E := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, F, Module.Basis.constr_basis, hv, hb, map_smul]
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let V := basisWt b d (d i)
  have : Module.Finite K V := Module.Finite.of_basis (basisWtBasis b d (d i))
  have hV : ∀ x ∈ V, F x ∈ V := by
    intro x hx
    apply (mem_basisWt_iff_eigen hb).mpr
    rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply, (mem_basisWt_iff_eigen hb).mp hx, map_smul]
  let G := F.restrict hV
  have hG : Function.Injective G := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
  have hbi : b i ∈ V := Submodule.subset_span ⟨i, rfl, rfl⟩
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hG ⟨b i, hbi⟩
  exact ⟨x, congrArg Subtype.val hx⟩

include hb hv in
/-- It suffices to check independence of the images of a family with the prescribed degrees. -/
theorem injective_of_graded_images (f : M →ₗ[K] N) (hi : LinearIndependent K (f ∘ v)) :
    Function.Injective f := by
  have hs := surjective_constr_of_grading b d E hb hv (LinearIndependent.of_comp f hi)
  have he : f.comp (b.constr K v) = b.constr K (f ∘ v) := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, Module.Basis.constr_basis, Function.comp_apply]
  have H : Function.Injective (f.comp (b.constr K v)) := by
    rw [he]; exact b.injective_constr_of_linearIndependent hi
  intro x y h
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  exact congrArg (b.constr K v) (H h)

end VertexAlgebraTools
