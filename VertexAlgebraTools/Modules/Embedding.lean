module

public import VertexAlgebraTools.Modules.Pullback

/-!
# Pulling actions back to embedded subspaces

An injection with stable image transports the module structure.
Restriction of coefficients can also use any given compatible
smaller module structure.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.VertexModule

open VertexSuperAlgebra

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  {V W M N : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module S W] [VertexAlgebra S W]
  [AddCommGroup M] [Module R M] [AddCommGroup N]

/-- Restrict coefficients using the given compatible module structure. -/
theorem exists_restriction [r : Module R N] [Module S N] [VertexModule S W N]
    {φ : V →ₛₗ[σ] W} (h : IsVertexHom φ) (hc : ∀ (t : R) (x : N), t • x = σ t • x) :
    ∃ _ : VertexModule R V N, ∀ n a x, act (R := R) n a x = act (R := S) n (φ a) (x : N) := by
  have e : r = Module.compHom N σ := Module.ext' _ _ hc
  subst r
  exact ⟨pullback N h, fun _ _ _ => rfl⟩

variable [Module R N] [VertexModule R V N]

/-- The action on an embedded subspace with stable image. -/
theorem exists_of_range {f : M →ₗ[R] N} (hf : Function.Injective f)
    (hs : IsSubmodule R V (LinearMap.range f)) : ∃ _ : VertexModule R V M, IsHom R V f := by
  let e := LinearEquiv.ofInjective f hf
  let := ofSubmodule hs
  let L (n : ℤ) : V →ₗ[R] Module.End R M := {
    toFun := fun a => e.symm.toLinearMap.comp ((act (R := R) n a).comp e.toLinearMap)
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro v
      simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    map_smul' := by
      intro c a
      apply LinearMap.ext
      intro v
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, RingHom.id_apply] }
  have h (n) (a : V) (v) : f (L n a v) = act (R := R) n a (f v) := by
    change (e (e.symm (act (R := R) n a (e v)))).val = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨{ act := L
            truncation := ?_
            vac_neg_one := ?_
            vac_ne := ?_
            borcherds := ?_ }, h⟩
  · intro a v
    obtain ⟨k, hk⟩ := truncation (R := R) a (f v)
    exact ⟨k, fun n hn => hf (by rw [h, hk n hn, map_zero])⟩
  · intro v
    exact hf (by rw [h, vac_neg_one])
  · intro n v hn
    exact hf (by rw [h, vac_ne n _ hn, map_zero])
  · intro a b v m n k
    apply hf
    rw [map_finiteSum_of_injective f hf, map_finiteSum_of_injective f hf]
    simp only [map_smul, map_sub, h]
    exact borcherds a b (f v) m n k

end VertexAlgebraTools.VertexModule
