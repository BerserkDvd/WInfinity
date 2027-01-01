module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Restriction and products of algebra representations

Pull an action across a linear injection whose range is invariant.
On a product, both projections intertwine the coordinatewise action.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An action on a stable range transports across the given injection. -/
theorem action_of_range (τ : A →ₐ[R] Module.End R N) {f : M →ₗ[R] N} (hf : Function.Injective f)
    (h : ∀ y, ∀ x ∈ LinearMap.range f, τ y x ∈ LinearMap.range f) :
    ∃ ρ : A →ₐ[R] Module.End R M, ∀ y v, f (ρ y v) = τ y (f v) := by
  let e := LinearEquiv.ofInjective f hf
  let L (y : A) := e.symm.toLinearMap.comp (((τ y).restrict (h y)).comp e.toLinearMap)
  have k (y v) : f (L y v) = τ y (f v) := by
    change (e (e.symm ((τ y).restrict (h y) (e v)))).val = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨{ toFun := L
            map_zero' := ?_
            map_one' := ?_
            map_add' := ?_
            map_mul' := ?_
            commutes' := ?_ }, k⟩
  all_goals
    intros
    apply LinearMap.ext
    intro v
    apply hf
    simp only [k, map_zero, map_one, map_add, map_mul, LinearMap.zero_apply,
      LinearMap.add_apply, one_apply_eq_self, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, map_smul]

/-- The direct product of two representations on modules. This is `LinearMap.prodMapAlgHom` after `AlgHom.prod`. -/
def productAction (ρ : A →ₐ[R] Module.End R M) (τ : A →ₐ[R] Module.End R N) :
    A →ₐ[R] Module.End R (M × N) where
  toFun y := (ρ y).prodMap (τ y)
  map_zero' := by rw [map_zero, map_zero]; rfl
  map_one' := by rw [map_one, map_one]; rfl
  map_add' x y := by rw [map_add, map_add]; rfl
  map_mul' x y := by rw [map_mul, map_mul]; rfl
  commutes' r := by rw [AlgHom.commutes, AlgHom.commutes]; rfl

end VertexAlgebraTools
