module

public import RectangularW.Calogero.FamilyProducts
public import RectangularW.Sphere.MiuraOperators

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The coproduct of the two Miura operators

The algebra `W_{1+∞}` with matrix coefficients, at least two matrix indices and the parameters `ε₁, ε₃, c` contains the
coefficients of two Miura operators `M⁽ᵏ⁾(x) = ∑ₛ t⁽ᵏ⁾ₛ(x) (-e_k∂)^{λ_k-s}`, see `RectangularW.Sphere.MiuraOperators`.

* `MatW1Inf.coprod_miuraField`: **the coproduct maps each of them to a product of two operators**,
  `ΔM⁽ᵏ⁾(x) = M⁽ᵏ⁾(x) M⁽ᵏ⁾(x)`. The coefficients of the first factor belong to the algebra with the parameter `c₁`,
  those of the second one to the algebra with the parameter `c₂`, and the matrices are multiplied.
* `familyProduct_miuraSeq`: for the first kind this is the formula for the coproduct in `RectangularW.Coproduct`,
  written for the coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ`.

*Proof.* The second operator is the image of a Miura operator of the first kind under the duality composed with the
conjugation. This homomorphism is compatible with the coproduct (`MatW1Inf.coprod_dualConjHom`).

*Source.* For the first kind the coproduct is Theorem 6 of D. Gaiotto, M. Rapčák and Y. Zhou, arXiv:2309.16929v3.
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra
open scoped TensorProduct
open Finset (range)

/-! ### The formula for the coproduct -/

section Product

variable {R V W I : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexAlgebra R W] [Fintype I] [DecidableEq I]

/-- **The formula for the coproduct** `deltaOf`, written for the coefficients `t₀ = 1`, `tₛ₊₁ = ε₁uₛ`. -/
theorem familyProduct_miuraSeq (ε₁ ε₃ x : R) (u : ℕ → I → I → V) (v : ℕ → I → I → W) (s : ℕ) (a b : I) :
    familyProduct ε₃ x (miuraSeq ε₁ u) (miuraSeq ε₁ v) (s + 1) a b = ε₁ • deltaOf ε₁ ε₃ x u v s a b := by
  have hsmul (r : ℕ) (d : R) (y : W) : (T (𝕜 := R))^[r] (d • y) = d • (T (𝕜 := R))^[r] y := by
    simp only [← pow_apply_eq_iterate, map_smul]
  -- the terms that contain the vacuum in one of the factors
  have hl (r : ℕ) (y : I → W) : ∑ f, miuraSeq ε₁ u 0 a f ⊗ₜ[R] (T (𝕜 := R))^[r] (y f) =
      vac (𝕜 := R) ⊗ₜ[R] (T (𝕜 := R))^[r] (y a) := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by
      rw [miuraSeq, dl_ne hf.symm, zero_smul, TensorProduct.zero_tmul], miuraSeq, dl_self, one_smul]
  have hr (r : ℕ) (x : I → V) : ∑ f, x f ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraSeq ε₁ v 0 f b) =
      if r = 0 then x b ⊗ₜ vac (𝕜 := R) else 0 := by
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun f _ hf => by
        rw [miuraSeq, dl_ne hf, zero_smul, Function.iterate_zero_apply, TensorProduct.tmul_zero], miuraSeq, dl_self,
        one_smul, Function.iterate_zero_apply]
    · exact Finset.sum_eq_zero fun f _ => by
        rw [miuraSeq, hsmul, iter_T_vac h, smul_zero, TensorProduct.tmul_zero]
  -- one term of the sum over `i`, without the term with the vacuum in the second factor
  have h1 (m : ℕ) (d : ℕ → R) (x : I → V) : ∑ r ∈ range (m + 2), d r • ∑ f, x f ⊗ₜ[R] (T (𝕜 := R))^[r]
      (miuraSeq ε₁ v (m + 1 - r) f b) = ε₁ • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m,
        d q.1 • ∑ f, x f ⊗ₜ[R] (T (𝕜 := R))^[q.1] (v q.2 f b) := by
    rw [Finset.sum_range_succ, Nat.sub_self, hr, ite_eq_right (Nat.succ_ne_zero m), smul_zero, add_zero,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r j => d r • ∑ f, x f ⊗ₜ[R] (T (𝕜 := R))^[r] (v j f b)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [show m + 1 - r = m - r + 1 by have := Finset.mem_range.mp hr; omega]
    simp only [miuraSeq, hsmul, TensorProduct.tmul_smul, ← Finset.smul_sum]
    exact smul_comm _ _ _
  rw [familyProduct, Finset.sum_range_succ', Finset.sum_range_succ, deltaOf, smul_add, smul_add]
  have h2 : ∑ r ∈ range (s + 1 - (s + 1) + 1), ((-ε₃) ^ r * genChoose (x - ((s + 1 : ℕ) : R)) r) •
      ∑ f, miuraSeq ε₁ u (s + 1) a f ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraSeq ε₁ v (s + 1 - (s + 1) - r) f b) =
        ε₁ • u s a b ⊗ₜ[R] vac (𝕜 := R) := by
    rw [Nat.sub_self, zero_add, Finset.sum_range_one, Nat.sub_zero, hr 0 (miuraSeq ε₁ u (s + 1) a), ite_eq_left rfl,
      pow_zero, genChoose_zero_right, one_mul, one_smul, miuraSeq, TensorProduct.smul_tmul']
  have h3 : ∑ r ∈ range (s + 1 - 0 + 1), ((-ε₃) ^ r * genChoose (x - ((0 : ℕ) : R)) r) •
      ∑ f, miuraSeq ε₁ u 0 a f ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraSeq ε₁ v (s + 1 - 0 - r) f b) =
        ε₁ • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal s, ((-ε₃) ^ q.1 * genChoose x q.1) •
          (vac (𝕜 := R) ⊗ₜ[R] ((T (𝕜 := R))^[q.1]) (v q.2 a b)) := by
    simp only [Nat.sub_zero]
    rw [h1 s (fun r => (-ε₃) ^ r * genChoose (x - ((0 : ℕ) : R)) r) (miuraSeq ε₁ u 0 a)]
    simp only [hl, Nat.cast_zero, sub_zero]
  have h4 (p : ℕ) (hp : p ∈ range s) : ∑ r ∈ range (s + 1 - (p + 1) + 1),
      ((-ε₃) ^ r * genChoose (x - ((p + 1 : ℕ) : R)) r) •
        ∑ f, miuraSeq ε₁ u (p + 1) a f ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraSeq ε₁ v (s + 1 - (p + 1) - r) f b) =
      ε₁ • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (s - (p + 1)),
        (ε₁ * ((-ε₃) ^ q.1 * genChoose (x - ((p + 1 : ℕ) : R)) q.1)) •
          ∑ e, u p a e ⊗ₜ[R] ((T (𝕜 := R))^[q.1]) (v q.2 e b) := by
    rw [show s + 1 - (p + 1) = s - (p + 1) + 1 by have := Finset.mem_range.mp hp; omega,
      h1 _ (fun r => (-ε₃) ^ r * genChoose (x - ((p + 1 : ℕ) : R)) r) (miuraSeq ε₁ u (p + 1) a)]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    simp only [miuraSeq, ← TensorProduct.smul_tmul', ← Finset.smul_sum, smul_smul]
    exact congrArg (· • _) (by ring)
  rw [h2, h3, Finset.sum_congr rfl h4, ← Finset.smul_sum]
  abel

end Product

namespace MatW1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I] [Nontrivial I]

/-- **The coproduct of the Miura operator of the first kind** is the product of two operators. -/
theorem coprod_miuraSeq (ε₁ ε₃ c₁ c₂ : R) (s : ℕ) (a b : I) :
    coprod ε₁ ε₃ c₁ c₂ (miuraSeq ε₁ (gen ε₁ ε₃ (c₁ + c₂)) s a b) =
      familyProduct ε₃ (ε₁ * c₁) (miuraSeq ε₁ (gen ε₁ ε₃ c₁)) (miuraSeq ε₁ (gen ε₁ ε₃ c₂)) s a b := by
  cases s with
  | zero =>
    rw [familyProduct, zero_add, Finset.sum_range_one, Nat.sub_zero, zero_add, Finset.sum_range_one, pow_zero,
      genChoose_zero_right, one_mul, one_smul, miuraSeq, map_smul, VertexAlgHom.map_vac,
      Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun f _ hf => by
        rw [miuraSeq, dl_ne hf.symm, zero_smul, TensorProduct.zero_tmul], Function.iterate_zero_apply, miuraSeq,
          miuraSeq,
      dl_self, one_smul, TensorProduct.tmul_smul]
    rfl
  | succ s => rw [familyProduct_miuraSeq, miuraSeq, map_smul, coprod_gen]; rfl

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
