module

public import VertexAlgebraTools.Constructions.CommutingImages

/-!
# Universal property of the tensor product of vertex superalgebras

Restricting a homomorphism out of `U ⊗ W` to the two factors gives homomorphisms `f` and `g` with commuting images, that
is `f(u)₍ₙ₎g(w) = 0` for all `n ≥ 0`. Conversely the normally ordered product of a commuting pair is the unique
homomorphism with these restrictions (`tensorHomEquiv`).

The base ring is any commutative `ℚ`-algebra, and the vertex superalgebras can have odd vectors. Neither a grading nor a
choice of currents in the two factors is required.

*Source.* M. Rosellen, *A Course in Vertex Algebra*, arXiv:math/0607270, Proposition 4.3.4.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

variable {R U W V : Type*} [CommRing R] [Algebra ℚ R]
  [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
  [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

/-- A homomorphism on the tensor product is determined by its restrictions to the factors. -/
theorem tensor_hom_ext {φ ψ : VertexAlgHom R (U ⊗[R] W) V}
    (hl : φ.comp (tensorInl R U W) = ψ.comp (tensorInl R U W))
    (hr : φ.comp (tensorInr R U W) = ψ.comp (tensorInr R U W)) : φ = ψ := by
  apply VertexAlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul u w =>
    have h₁ := DFunLike.congr_fun hl u
    have h₂ := DFunLike.congr_fun hr w
    simp only [hom_comp_apply, tensorInl_apply, tensorInr_apply] at h₁ h₂
    rw [tmul_eq_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod, h₁, h₂]

/-- The two restrictions of a tensor product homomorphism have commuting images. -/
theorem tensor_factors_commute (φ : VertexAlgHom R (U ⊗[R] W) V) (u : U) (w : W) (n : ℕ) :
    prod (𝕜 := R) n ((φ.comp (tensorInl R U W)) u) ((φ.comp (tensorInr R U W)) w) = 0 := by
  rw [hom_comp_apply, hom_comp_apply, ← VertexAlgHom.map_prod, tensorInl_apply, tensorInr_apply,
    prod_tmul_vac_left, prod_vac_nonneg _ _ (Int.natCast_nonneg n), TensorProduct.zero_tmul, map_zero]

variable (f : VertexAlgHom R U V) (g : VertexAlgHom R W V)
  (h : ∀ (u : U) (w : W) (n : ℕ), prod (𝕜 := R) n (f u) (g w) = 0)

/-- Restriction of the induced homomorphism to the left factor. -/
@[simp] theorem mulHom_comp_inl : (mulHom f g h).comp (tensorInl R U W) = f := by
  apply VertexAlgHom.ext
  intro u
  rw [hom_comp_apply, tensorInl_apply, mulHom_tmul, VertexAlgHom.map_vac, prod_neg_one_vac]

/-- Restriction of the induced homomorphism to the right factor. -/
@[simp] theorem mulHom_comp_inr : (mulHom f g h).comp (tensorInr R U W) = g := by
  apply VertexAlgHom.ext
  intro w
  rw [hom_comp_apply, tensorInr_apply, mulHom_tmul, VertexAlgHom.map_vac, vac_neg_one]

/-- A pair of homomorphisms extends uniquely precisely when its images commute. -/
theorem existsUnique_tensor_hom_iff :
    (∃! φ : VertexAlgHom R (U ⊗[R] W) V,
      φ.comp (tensorInl R U W) = f ∧ φ.comp (tensorInr R U W) = g) ↔
    ∀ (u : U) (w : W) (n : ℕ), prod (𝕜 := R) n (f u) (g w) = 0 := by
  constructor
  · rintro ⟨φ, ⟨rfl, rfl⟩, _⟩
    exact tensor_factors_commute φ
  · intro hc
    refine ⟨mulHom f g hc, ⟨mulHom_comp_inl f g hc, mulHom_comp_inr f g hc⟩, ?_⟩
    exact fun ψ hψ => tensor_hom_ext (hψ.1.trans (mulHom_comp_inl f g hc).symm)
      (hψ.2.trans (mulHom_comp_inr f g hc).symm)

variable (R U W V) in
/-- Homomorphisms out of a tensor product correspond to pairs with commuting images. -/
def tensorHomEquiv : VertexAlgHom R (U ⊗[R] W) V ≃
    {p : VertexAlgHom R U V × VertexAlgHom R W V //
      ∀ (u : U) (w : W) (n : ℕ), prod (𝕜 := R) n (p.1 u) (p.2 w) = 0} where
  toFun φ := ⟨(φ.comp (tensorInl R U W), φ.comp (tensorInr R U W)), tensor_factors_commute φ⟩
  invFun p := mulHom p.val.1 p.val.2 p.property
  left_inv _ := tensor_hom_ext (mulHom_comp_inl _ _ _) (mulHom_comp_inr _ _ _)
  right_inv _ := Subtype.ext (Prod.ext (mulHom_comp_inl _ _ _) (mulHom_comp_inr _ _ _))

end VertexAlgebraTools
