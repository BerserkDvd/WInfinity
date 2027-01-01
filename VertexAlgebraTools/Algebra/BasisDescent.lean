module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Descent of a specified basis

A family is a basis if its pure tensors form a basis after a faithfully flat
extension of scalars. This criterion applies to infinite families.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open TensorProduct

variable {R S M ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M]

/-- A basis after faithfully flat extension descends if its vectors have specified lifts. -/
theorem basis_of_baseChange (v : ι → M) (b : Module.Basis ι S (S ⊗[R] M))
    (h : ∀ i, b i = 1 ⊗ₜ[R] v i) : ∃ u : Module.Basis ι R M, ∀ i, u i = v i := by
  classical
  let e : Module.Basis ι R (ι →₀ R) := Finsupp.basisSingleOne
  let f := e.constr R v
  let g := (e.baseChange S).equiv b (Equiv.refl ι)
  have eq : f.baseChange S = g.toLinearMap := by
    apply (e.baseChange S).ext
    intro i
    change f.baseChange S _ = (e.baseChange S).equiv b (Equiv.refl ι) (e.baseChange S i)
    rw [Module.Basis.equiv_apply]
    simp [f, h]
  have hf : Function.Bijective f := by
    apply (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S f).mp
    change Function.Bijective (f.baseChange S)
    rw [eq]
    exact g.bijective
  exact ⟨e.map (LinearEquiv.ofBijective f hf), fun i => by simp [f]⟩

end VertexAlgebraTools
