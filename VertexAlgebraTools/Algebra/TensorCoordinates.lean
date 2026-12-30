module

public import VertexAlgebraTools.Algebra.TensorFamilies
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# The components of a tensor with respect to a basis of the first factor

Let `J →₀ K` be the vector space with the basis `J` over a field `K`, and let `F` be a vector space.

* `tensorCoord i : (J →₀ K) ⊗ F → F`: the component of a tensor that belongs to the basis vector `i ∈ J`. This is the
  partial evaluation `evalFst` by the coordinate `i`, so `evalFst_map` is the rule for the components of the image of a
  tensor under `f ⊗ g`. A tensor is determined by its components (`eq_of_tensorCoord`, `eq_zero_of_tensorCoord`).
* `wtOp K k`: the diagonal operator on `J →₀ K` that multiplies the basis vector `j` by an integer `k j`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open scoped TensorProduct

variable {K : Type*} [Field K] {J F : Type*} [AddCommGroup F] [Module K F]

/-- The component of a tensor in `(J →₀ K) ⊗ F` that belongs to the basis vector `i`. -/
def tensorCoord (i : J) : (J →₀ K) ⊗[K] F →ₗ[K] F := evalFst (Finsupp.lapply i)

/-- The components of a pure tensor. -/
theorem tensorCoord_tmul (i : J) (u : J →₀ K) (f : F) : tensorCoord i (u ⊗ₜ[K] f) = u i • f := rfl

/-- The operator that multiplies the basis vector `j` by the integer `k j`. -/
def wtOp (K : Type*) [Field K] (k : J → ℤ) : Module.End K (J →₀ K) :=
  Finsupp.linearCombination K fun j => Finsupp.single j (k j : K)

/-- The diagonal operator multiplies the coordinates by the integers `k j`. -/
theorem wtOp_apply (k : J → ℤ) (u : J →₀ K) (i : J) : wtOp K k u i = k i * u i := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single j c =>
    rw [wtOp, Finsupp.linearCombination_single, Finsupp.smul_apply]
    by_cases h : j = i
    · subst h; simp [mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h), smul_zero, mul_zero]

/-- Two tensors are equal if all their components are equal. -/
theorem eq_of_tensorCoord {z z' : (J →₀ K) ⊗[K] F} (h : ∀ i, tensorCoord i z = tensorCoord i z') : z = z' := by
  classical
  refine (TensorProduct.finsuppScalarLeft K F J).injective (Finsupp.ext fun i => ?_)
  rw [TensorProduct.finsuppScalarLeft_apply, TensorProduct.finsuppScalarLeft_apply]
  exact h i

/-- A tensor is zero if all its components vanish. -/
theorem eq_zero_of_tensorCoord {z : (J →₀ K) ⊗[K] F} (h : ∀ i, tensorCoord i z = 0) : z = 0 :=
  eq_of_tensorCoord fun i => (h i).trans (map_zero _).symm

end VertexAlgebraTools
