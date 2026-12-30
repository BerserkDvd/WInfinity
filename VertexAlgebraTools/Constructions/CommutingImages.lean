module

public import VertexAlgebraTools.Constructions.TensorProducts

import VertexAlgebraTools.Constructions.Commutants

/-!
# Homomorphisms with commuting images

Let `f : U → V` and `g : W → V` be homomorphisms of vertex algebras over a commutative `ℚ`-algebra, with
`f(u)₍ₙ₎g(w) = 0` for all `u ∈ U`, `w ∈ W` and all `n ≥ 0`. Then the map `u ⊗ w ↦ f(u)₍₋₁₎g(w)` is a homomorphism
`U ⊗ W → V` (`mulHom f g h`, where `h` is the proof of this condition). Every homomorphism `U ⊗ W → V` arises in this
way from exactly one pair `f`, `g` (`VertexAlgebraTools.Constructions.TensorUniversalProperty`).

*Proof.* It is enough to check the modes of the vectors `a ⊗ 1` and `1 ⊗ b` (`isVertexHom_of_tensor`). For `a ⊗ 1` one
uses the iterate formula, in which all terms but one vanish. The modes of `g(b)` commute with those of `f(u)`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Mul

variable {U W V : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U] [AddCommGroup W]
  [Module R W] [VertexAlgebra R W] [AddCommGroup V] [Module R V] [VertexAlgebra R V]

variable (f : VertexAlgHom R U V) (g : VertexAlgHom R W V)
  (h : ∀ (u : U) (w : W) (n : ℕ), prod (𝕜 := R) (n : ℤ) (f u) (g w) = 0)

/-- The linear map `u ⊗ w ↦ f(u)₍₋₁₎g(w)`. -/
def mulLinear : U ⊗[R] W →ₗ[R] V :=
  TensorProduct.lift (((prod (𝕜 := R) (V := V) (-1)).compl₂ g.toLinearMap).comp f.toLinearMap)

/-- On pure tensors the multiplication map takes the normally ordered product. -/
theorem mulLinear_tmul (u : U) (w : W) :
    mulLinear f g (u ⊗ₜ w) = prod (𝕜 := R) (-1) (f u) (g w) := rfl

include h in
/-- Multiplication respects every product when the two images commute. -/
theorem mulLinear_isVertexHom : IsVertexHom (mulLinear f g) := by
  refine isVertexHom_of_tensor ?_ (fun n a c d => ?_) fun n b d c => ?_
  · rw [mulLinear_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_vac, vac_neg_one]
  · -- `(f a ₍ₙ₎ f c)₍₋₁₎ g d = f a ₍ₙ₎ (f c ₍₋₁₎ g d)`
    rw [mulLinear_tmul, mulLinear_tmul, mulLinear_tmul, VertexAlgHom.map_vac, prod_neg_one_vac,
      VertexAlgHom.map_prod, iterate_formula]
    have hN : ∀ j : ℕ, 1 ≤ j → ((-1 : R) ^ j * genChoose (n : R) j) •
        (prod (𝕜 := R) (n - j) (f a) (prod (𝕜 := R) (-1 + j) (f c) (g d)) -
          intSign R n • prod (𝕜 := R) (-1 + n - j) (f c) (prod (𝕜 := R) j (f a) (g d))) = 0 := by
      intro j hj
      have e : (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) := by omega
      rw [e, h, h, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
    rw [finiteSum_eq_sum_range hN, Finset.sum_range_one, h, map_zero, smul_zero, sub_zero, pow_zero,
      genChoose_zero_right, mul_one, one_smul, Nat.cast_zero, sub_zero, add_zero]
  · -- the modes of `g b` commute with those of `f c`
    rw [mulLinear_tmul, mulLinear_tmul, mulLinear_tmul, VertexAlgHom.map_vac, vac_neg_one,
      VertexAlgHom.map_prod, comm_formula (g b) (f c) (g d) n (-1), finiteSum_eq_zero fun j => ?_,
      add_zero]
    rw [prod_nonneg_symm (h c b), map_zero, LinearMap.zero_apply, smul_zero]

/-- Two homomorphisms with commuting images define a homomorphism on the tensor product. -/
def mulHom : VertexAlgHom R (U ⊗[R] W) V := (mulLinear_isVertexHom f g h).toHom

/-- The value of the induced homomorphism on a pure tensor. -/
theorem mulHom_tmul (u : U) (w : W) :
    mulHom f g h (u ⊗ₜ w) = prod (𝕜 := R) (-1) (f u) (g w) := rfl

end Mul

end VertexAlgebraTools
