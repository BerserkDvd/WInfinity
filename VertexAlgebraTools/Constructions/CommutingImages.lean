module

public import VertexAlgebraTools.Constructions.TensorProducts

import VertexAlgebraTools.Basic.SuperLowPoles

/-!
# Homomorphisms with commuting images

Let `f : U → V` and `g : W → V` be homomorphisms of vertex superalgebras over a commutative `ℚ`-algebra, with
`f(u)₍ₙ₎g(w) = 0` for all `u ∈ U`, `w ∈ W` and all `n ≥ 0`. Then the map `u ⊗ w ↦ f(u)₍₋₁₎g(w)` is a homomorphism
`U ⊗ W → V` (`mulHom f g h`, where `h` is the proof of this condition). For algebras without odd vectors every
homomorphism `U ⊗ W → V` arises in this way from exactly one pair `f`, `g`
(`VertexAlgebraTools.Constructions.TensorUniversalProperty`).

*Proof.* It is enough to check the modes of the vectors `a ⊗ 1` and `1 ⊗ b` on `c ⊗ d`, where `a`, `b` and `c` are even
or odd (`isVertexHom_of_tensor_of_homogeneous`). For `a ⊗ 1` one uses the iterate formula, in which all terms but one
vanish. The modes of `g(b)` commute with those of `f(c)` up to the sign `(-1)^{|b||c|}`, which is also the sign in the
tensor product.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R]

section Mul

variable {U W V : Type*} [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U] [AddCommGroup W]
  [Module R W] [VertexSuperAlgebra R W] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]

variable (f : VertexAlgHom R U V) (g : VertexAlgHom R W V)
  (h : ∀ (u : U) (w : W) (n : ℕ), prod (𝕜 := R) (n : ℤ) (f u) (g w) = 0)

/-- The linear map `u ⊗ w ↦ f(u)₍₋₁₎g(w)`. -/
def mulLinear : U ⊗[R] W →ₗ[R] V :=
  TensorProduct.lift (((prod (𝕜 := R) (V := V) (-1)).compl₂ g.toLinearMap).comp f.toLinearMap)

/-- On pure tensors the multiplication map takes the normally ordered product. -/
theorem mulLinear_tmul (u : U) (w : W) :
    mulLinear f g (u ⊗ₜ w) = prod (𝕜 := R) (-1) (f u) (g w) := rfl

/-- The multiplication map preserves the parity. -/
theorem mulLinear_proj : ∀ (q : Parity) (x : U ⊗[R] W),
    mulLinear f g (proj (𝕜 := R) q x) = proj (𝕜 := R) q (mulLinear f g x) :=
  map_proj_of_tmul fun ha hb => by
    rw [mulLinear_tmul]
    exact isHomog_prod _ (by rw [← VertexAlgHom.map_proj, ha]) (by rw [← VertexAlgHom.map_proj, hb])

include h in
/-- Multiplication respects every product when the two images commute. -/
theorem mulLinear_isVertexHom : IsVertexHom (mulLinear f g) := by
  refine isVertexHom_of_tensor_of_homogeneous (mulLinear_proj f g) ?_ (fun n p q a c d ha hc => ?_)
    fun n p q c b d hc hb => ?_
  · rw [mulLinear_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_vac, vac_neg_one]
  · -- `(f a ₍ₙ₎ f c)₍₋₁₎ g d = f a ₍ₙ₎ (f c ₍₋₁₎ g d)`
    rw [mulLinear_tmul, mulLinear_tmul, mulLinear_tmul, VertexAlgHom.map_vac, prod_neg_one_vac, VertexAlgHom.map_prod,
      borcherds_iterate (g d) n (-1) (p := p) (q := q) (by rw [← f.map_proj, ha]) (by rw [← f.map_proj, hc]),
      finiteSum_eq_single 0 fun j hj => ?_]
    · rw [h, map_zero, smul_zero, sub_zero, pow_zero, genChoose_zero_right, mul_one, one_smul, Nat.cast_zero, sub_zero,
        add_zero]
    · rw [show (-1 : ℤ) + j = ((j - 1 : ℕ) : ℤ) by omega, h, h, map_zero, map_zero, smul_zero, sub_zero, smul_zero]
  · -- the modes of `g b` commute with those of `f c`
    rw [mulLinear_tmul, mulLinear_tmul, mulLinear_tmul, VertexAlgHom.map_vac, vac_neg_one, VertexAlgHom.map_prod,
      VertexAlgebraTools.super_modes_comm (p := p) (q := q) (by rw [← f.map_proj, hc]) (by rw [← g.map_proj, hb])
        (h c b),
      Parity.koszulSign_comm]

/-- Two homomorphisms with commuting images define a homomorphism on the tensor product. -/
def mulHom : VertexAlgHom R (U ⊗[R] W) V := (mulLinear_isVertexHom f g h).toSuperHom (mulLinear_proj f g)

/-- The value of the induced homomorphism on a pure tensor. -/
theorem mulHom_tmul (u : U) (w : W) :
    mulHom f g h (u ⊗ₜ w) = prod (𝕜 := R) (-1) (f u) (g w) := rfl

end Mul

end VertexAlgebraTools
