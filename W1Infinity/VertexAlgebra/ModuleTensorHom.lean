module

public import W1Infinity.VertexAlgebra.ModuleTensor
public import W1Infinity.VertexAlgebra.Submodule

/-!
# Homomorphisms between modules over a tensor product of vertex algebras

* `isHom_of_tmul_vac`: a linear map between two modules over `V ⊗ W` is a homomorphism if it commutes with the modes of
  the vectors `a ⊗ 1` and `1 ⊗ b`.
* `isHom_symm_comp`: the composition with the inverse of an isomorphism, for a linear map that is linear with respect to
  a homomorphism of vertex algebras.

The proof of the first statement uses `a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)` and the formula for the modes of a normal ordered
product.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.VertexModule

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W]
  [Module R W] [VertexAlgebra R W]

/-- **A criterion for homomorphisms of modules over `V ⊗ W`**: a linear map that commutes with the modes of the vectors
`a ⊗ 1` and `1 ⊗ b` is a homomorphism. -/
theorem isHom_of_tmul_vac {M M' : Type*} [AddCommGroup M] [Module R M] [VertexModule R (V ⊗[R] W) M] [AddCommGroup M']
    [Module R M'] [VertexModule R (V ⊗[R] W) M'] {g : M →ₗ[R] M'}
    (h₁ : ∀ (n : ℤ) (a : V) (v : M), g (act (R := R) n (a ⊗ₜ[R] vac (𝕜 := R) (V := W)) v) =
      act (R := R) n (a ⊗ₜ[R] vac (𝕜 := R) (V := W)) (g v))
    (h₂ : ∀ (n : ℤ) (b : W) (v : M), g (act (R := R) n (vac (𝕜 := R) (V := V) ⊗ₜ[R] b) v) =
      act (R := R) n (vac (𝕜 := R) (V := V) ⊗ₜ[R] b) (g v)) : IsHom R (V ⊗[R] W) g := by
  intro n u v
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a b =>
    -- `a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)`
    rw [tmul_eq_prod, normal_formula, normal_formula, map_finiteSum]
    · exact finiteSum_congr fun j => by rw [map_add, h₁, h₂, h₂, h₁]
    · obtain ⟨N₁, h₁⟩ := truncation_nat (R := R) (vac (𝕜 := R) (V := V) ⊗ₜ[R] b) v n
      obtain ⟨N₂, h₂⟩ := truncation (R := R) (a ⊗ₜ[R] vac (𝕜 := R) (V := W)) v
      exact ⟨N₁ + N₂, fun j hj => by rw [h₁ j (by omega), h₂ j (by omega), map_zero, map_zero, add_zero]⟩

/-- Let `e : M → M'` be an isomorphism of modules over `W`, and let `δ : V → W` be a homomorphism of vertex algebras.
Let `f` be a linear map from a module `U` over `V` to `M'` with `f(a₍ₙ₎u) = δ(a)₍ₙ₎f(u)`. Then the composition of `f`
with the inverse of `e` is a homomorphism of modules over `V`, where `V` acts on `M` through `δ`. -/
theorem isHom_symm_comp {U M M' : Type*} [AddCommGroup U] [Module R U] [VertexModule R V U] [AddCommGroup M]
    [Module R M] [VertexModule R W M] [AddCommGroup M'] [Module R M'] [VertexModule R W M'] {e : M ≃ₗ[R] M'}
    (he : IsHom R W (e : M →ₗ[R] M')) (δ : VertexAlgHom R V W) (f : U →ₗ[R] M')
    (hf : ∀ (n : ℤ) (a : V) (u : U), f (act (R := R) n a u) = act (R := R) n (δ a) (f u)) :
    letI : VertexModule R V M := VertexModule.comap δ
    IsHom R V ((e.symm : M' →ₗ[R] M) ∘ₗ f) := fun n a u =>
  (congrArg e.symm (hf n a u)).trans (he.symm n (δ a) (f u))

end W1Infinity.VertexModule
