module

public import VertexAlgebraTools.Correlators.Definition
public import VertexAlgebraTools.Constructions.TensorProducts

import Mathlib.Tactic.Ring

/-!
# Correlators in tensor products

Let `V` and `W` be vertex superalgebras with linear functionals `ε₁` and `ε₂`, and let `ε` be the functional
`v ⊗ w ↦ ε₁(v) ε₂(w)` on `V ⊗ W`. If there are no odd vectors, the correlator of the fields `bᵢ ⊗ b'ᵢ`, applied to the
vector `v ⊗ w`, is the product of the correlator of the `bᵢ`, applied to `v`, and of the correlator of the `b'ᵢ`,
applied to `w` (`cor_tensor`).

If the fields `bᵢ` and `b'ᵢ` have the parities `πᵢ` and `π'ᵢ`, vacuum correlators satisfy

`⟨⋯ (b₁ ⊗ b'₁)(x₁) (b₀ ⊗ b'₀)(x₀)⟩ = ∏_{i < j} (-1)^{πᵢ π'ⱼ} ⟨⋯ b₁(x₁) b₀(x₀)⟩ ⟨⋯ b'₁(x₁) b'₀(x₀)⟩`

(`cor_tensor_vac_of_homogeneous`), because every field `b'ⱼ` passes the fields `bᵢ` with `i < j`. In terms of the signs
of `VertexAlgebraTools.Algebra.PassingSigns` this is `∏ᵢ passSign R (π i) π' i`. If the vector `v` is odd, there is a
further sign for passing the `b'ⱼ` past `v` (`cor_tensor_of_homogeneous`).

*Proof.* By induction on the number of the fields. Up to a sign the products
`(b ⊗ b')₍ₙ₎(v ⊗ w) = ∑ᵣ b₍ᵣ₎v ⊗ b'₍ₙ₋₁₋ᵣ₎w` are the coefficients of a product of two Laurent series.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct
open Ser

universe u v w

variable {R : Type u} [CommRing R] [Algebra ℚ R] {V : Type v} [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  {W : Type w} [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] {ε₁ : V →ₗ[R] R} {ε₂ : W →ₗ[R] R}
  {ε : V ⊗[R] W →ₗ[R] R}

/-- **Correlators of even and odd fields in a tensor product factorize up to a sign.** Let `bᵢ` and `b'ᵢ` have the
parities `πᵢ` and `π'ᵢ`, and let `v` have the parity `q`. The sign `∏ᵢ passSign R (π i) π' i` is the product of
`(-1)^{πᵢ π'ⱼ}` over all `i < j`, for passing the field `b'ⱼ` past the fields `bᵢ`. The other sign arises when all
fields `b'ⱼ` pass the vector `v`. -/
theorem cor_tensor_of_homogeneous (hε : ∀ v w, ε (v ⊗ₜ w) = ε₁ v * ε₂ w) : ∀ {n : ℕ} (b : Fin n → V) (b' : Fin n → W)
    (π π' : Fin n → Parity) (_ : ∀ k, proj (𝕜 := R) (π k) (b k) = b k) (_ : ∀ k, proj (𝕜 := R) (π' k) (b' k) = b' k)
    {v : V} {q : Parity} (_ : proj (𝕜 := R) q v = v) (w : W), cor ε (fun i => b i ⊗ₜ[R] b' i) (v ⊗ₜ w) =
      const R n (Parity.koszulSign R q (∑ k, π' k) * ∏ i, passSign R (π i) π' i) * (cor ε₁ b v * cor ε₂ b' w)
  | 0, _, _, _, _, _, _, v, q, _, w => by
    rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, Parity.zero_eq_even, Parity.koszulSign_even_right,
      mul_one, map_one, one_mul]
    exact hε v w
  | n + 1, b, b', π, π', hb, hb', v, q, hv, w => ext_head fun e => by
    have ih {q : Parity} {x : V} (hx : proj (𝕜 := R) q x = x) (y : W) := cor_tensor_of_homogeneous hε (Fin.tail b)
      (Fin.tail b') (Fin.tail π) (Fin.tail π') (fun k => hb k.succ) (fun k => hb' k.succ) hx y
    -- the terms of the sums over `r` vanish outside of an interval
    obtain ⟨M, hM⟩ := truncation (𝕜 := R) (b 0) v
    obtain ⟨M', hM'⟩ := truncation (𝕜 := R) (b' 0) w
    let S : Finset ℤ := Finset.Icc (-1 - e - 1 - M') M
    have h1 : head (cor ε₁ b v * cor ε₂ b' w) e =
        ∑ i ∈ S.image fun r => -1 - r, head (cor ε₁ b v) i * head (cor ε₂ b' w) (e - i) := by
      unfold head
      rw [map_mul]
      refine Laurent.coeff_mul_sum (A := Ser R n) _ _ _ _ fun i hi => ?_
      change cor ε₁ (Fin.tail b) (prod (𝕜 := R) (-1 - i) (b 0) v) *
        cor ε₂ (Fin.tail b') (prod (𝕜 := R) (-1 - (e - i)) (b' 0) w) = 0
      have hr : -1 - i ∉ S := fun h => hi (Finset.mem_image.mpr ⟨-1 - i, h, by ring⟩)
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
      rcases hr with hr | hr
      · rw [hM' _ (by omega), map_zero, mul_zero]
      · rw [hM _ (by omega), map_zero, zero_mul]
    have h2 : Parity.koszulSign R q (∑ k, π' k) * ∏ i, passSign R (π i) π' i = Parity.koszulSign R (π' 0) q *
        (Parity.koszulSign R (π 0 + q) (∑ k, Fin.tail π' k) * ∏ i, passSign R (Fin.tail π i) (Fin.tail π') i) := by
      rw [koszulSign_sum_succ, Fin.prod_univ_succ, passSign_zero_eq_sum, passSign_zero_eq_sum,
        Parity.koszulSign_add_left, Parity.koszulSign_comm R (π' 0) q,
        Finset.prod_congr rfl fun i _ => passSign_succ (π i.succ) π' i]
      simp only [Fin.tail]
      ring
    rw [head_cor, prod_tmul_of_homogeneous (-1 - e) (b 0) w hv (hb' 0) (A := -1 - e - 1 - M') (B := M)
      (fun r hr => by rw [hM' _ (by omega), TensorProduct.tmul_zero])
      (fun r hr => by rw [hM _ (by omega), TensorProduct.zero_tmul]), cor_smul, map_sum, const_succ, head_lift_mul, h1,
      h2, Finset.sum_image fun r _ s _ h => by omega, map_mul, mul_assoc]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => congrArg (_ * ·) ((ih (isHomog_prod r (hb 0) hv) _).trans ?_)
    rw [head_cor, head_cor, show -1 - (-1 - r) = r by ring, show -1 - (e - (-1 - r)) = -1 - e - 1 - r by ring]

/-- **Vacuum correlators of even and odd fields in a tensor product factorize up to a sign**, the product of
`(-1)^{πᵢ π'ⱼ}` over all `i < j`. -/
theorem cor_tensor_vac_of_homogeneous (hε : ∀ v w, ε (v ⊗ₜ w) = ε₁ v * ε₂ w) {n : ℕ} (b : Fin n → V)
    (b' : Fin n → W) (π π' : Fin n → Parity) (hb : ∀ k, proj (𝕜 := R) (π k) (b k) = b k)
    (hb' : ∀ k, proj (𝕜 := R) (π' k) (b' k) = b' k) :
    cor ε (fun i => b i ⊗ₜ[R] b' i) (vac (𝕜 := R)) = const R n (∏ i, passSign R (π i) π' i) *
      (cor ε₁ b (vac (𝕜 := R)) * cor ε₂ b' (vac (𝕜 := R))) := by
  have h := cor_tensor_of_homogeneous hε b b' π π' hb hb' proj_vac (vac (𝕜 := R))
  rwa [Parity.koszulSign_even_left, one_mul] at h

/-- **Correlators in a tensor product factorize**, in algebras without odd vectors. -/
theorem cor_tensor [AllEven R V] [AllEven R W] (hε : ∀ v w, ε (v ⊗ₜ w) = ε₁ v * ε₂ w) {n : ℕ} (b : Fin n → V)
    (b' : Fin n → W) (v : V) (w : W) : cor ε (fun i => b i ⊗ₜ[R] b' i) (v ⊗ₜ w) = cor ε₁ b v * cor ε₂ b' w := by
  simpa only [Parity.koszulSign_even_left, passSign_even_left, Finset.prod_const_one, map_one, one_mul] using
    cor_tensor_of_homogeneous hε b b' (fun _ => .even) (fun _ => .even) (fun _ => AllEven.proj_even_eq _)
      (fun _ => AllEven.proj_even_eq _) (AllEven.proj_even_eq v) w

end VertexAlgebraTools
