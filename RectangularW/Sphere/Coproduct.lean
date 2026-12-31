module

public import RectangularW.Calogero.OperatorProducts
public import RectangularW.Sphere.MiuraOperators

import Mathlib.Tactic.LinearCombination

/-!
# The coproduct of the two Miura operators

The algebra `W_{1+∞}` with matrix coefficients, at least two matrix indices and the parameters `ε₁, ε₃, c` contains the
coefficients of two Miura operators `M⁽ᵏ⁾(x) = ∑ₛ t⁽ᵏ⁾ₛ(x) (-e_k∂)^{λ_k-s}`, see `RectangularW.Sphere.MiuraOperators`.

* `MatW1Inf.coprod_miuraField`: **the coproduct maps each of them to a product of two operators**,
  `ΔM⁽ᵏ⁾(x) = M⁽ᵏ⁾(x) M⁽ᵏ⁾(x)`. The coefficients of the first factor belong to the algebra with the parameter `c₁`,
  those of the second one to the algebra with the parameter `c₂`, and the matrices are multiplied.
* `MatW1Inf.coprod_miuraSeq`: for the first kind this is the formula for the coproduct in `RectangularW.Coproduct`,
  written for the coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ`.

*Proof.* The formula for the coproduct of the generators `uₛ` is the formula for the product of two operators
(`miuraSeq_deltaOf`). The second operator is the image of a Miura operator of the first kind under the duality composed
with the conjugation. This homomorphism is compatible with the coproduct (`MatW1Inf.coprod_dualConjHom`).

*Source.* For the first kind the coproduct is Theorem 6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

/-- **The coproduct of the Miura operator of the first kind** is the product of two operators. -/
theorem coprod_miuraSeq (ε₁ ε₃ c₁ c₂ : R) (s : ℕ) (a b : I) :
    coprod ε₁ ε₃ c₁ c₂ (miuraSeq ε₁ (gen ε₁ ε₃ (c₁ + c₂)) s a b) =
      familyProduct ε₃ (ε₁ * c₁) (miuraSeq ε₁ (gen ε₁ ε₃ c₁)) (miuraSeq ε₁ (gen ε₁ ε₃ c₂)) s a b := by
  have h : (fun s a b => coprod (I := I) ε₁ ε₃ c₁ c₂ (gen ε₁ ε₃ (c₁ + c₂) s a b)) =
      deltaOf ε₁ ε₃ (ε₁ * c₁) (gen ε₁ ε₃ c₁) (gen ε₁ ε₃ c₂) :=
    funext fun s => funext fun a => funext (coprod_gen ε₁ ε₃ c₁ c₂ s a)
  exact (map_miuraSeq (isVertexHom_of_hom (coprod ε₁ ε₃ c₁ c₂)) ε₁ _ s a b).trans
    ((congrArg (fun u => miuraSeq ε₁ u s a b) h).trans (miuraSeq_deltaOf ε₁ ε₃ (ε₁ * c₁) _ _ s a b))

/-- **The coproduct maps each of the two Miura operators to a product of two**: `ΔM(x) = M(x) M(x)`, where the
coefficients of the factors belong to the two factors of the tensor product. The rows and columns are multiplied as
matrices. -/
theorem coprod_miuraField (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : (Fintype.card I : R) * ε₁ + ε₂ + ε₃ = 0) (c₁ c₂ : R) (k : Bool)
    (s : ℕ) (a b : I) : coprod ε₁ (ε₃ : R) c₁ c₂ (miuraField ε₁ ε₂ ε₃ hε (c₁ + c₂) k s a b) =
      familyProduct (kindMass ε₂ ε₃ k : R) (kindExponent ε₁ ε₂ ε₃ c₁ k) (miuraField ε₁ ε₂ ε₃ hε c₁ k)
        (miuraField ε₁ ε₂ ε₃ hε c₂ k) s a b := by
  cases k with
  | true =>
    rw [kindExponent_true]
    exact coprod_miuraSeq ε₁ (ε₃ : R) c₁ c₂ s a b
  | false =>
    let c' (c : R) : R := (ε₂⁻¹ : Rˣ) * (ε₃ * c)
    have hc (c : R) : (ε₂ : R) * c' c = ε₃ * c := Units.mul_inv_cancel_left ε₂ (ε₃ * c)
    have h12 : (ε₂ : R) * (c' c₁ + c' c₂) = ε₃ * (c₁ + c₂) := by rw [mul_add, hc, hc, mul_add]
    have hK : Fintype.card I * ε₁ + ε₃ + ε₂ = 0 := by linear_combination hε
    have hκ : ε₁ * (ε₂⁻¹ : Rˣ) * ε₂ = ε₁ := Units.inv_mul_cancel_right _ _
    rw [miuraField_false ε₁ ε₂ ε₃ hε (c₁ + c₂) hκ hK h12, coprod_dualConjHom hκ ε₂.isUnit hK (hc c₁) (hc c₂) h12,
      coprod_miuraSeq, tensorHom_familyProduct]
    rfl

end MatW1Inf

end RectangularW
