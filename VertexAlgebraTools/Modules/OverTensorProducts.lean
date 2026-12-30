module

public import VertexAlgebraTools.Modules.TensorProducts
public import VertexAlgebraTools.Modules.Submodules

/-!
# Homomorphisms between modules over a tensor product of vertex algebras

* `isHom_of_tmul_vac`: a linear map between two modules over `V ⊗ W` is a homomorphism if it commutes with the modes of
  the vectors `a ⊗ 1` and `1 ⊗ b`.

The proof uses `a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)` and the formula for the modes of a normally ordered
product.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.VertexModule

open VertexSuperAlgebra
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

end VertexAlgebraTools.VertexModule
