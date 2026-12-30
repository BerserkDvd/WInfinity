module

public import VertexAlgebraTools.Correlators.Definition
public import VertexAlgebraTools.Constructions.TensorProducts

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Correlators in tensor products

Let `V` and `W` be vertex algebras with linear functionals `ε₁` and `ε₂`, and let `ε` be the functional
`v ⊗ w ↦ ε₁(v) ε₂(w)` on `V ⊗ W`. The correlator of the fields `bᵢ ⊗ b'ᵢ`, applied to the vector `v ⊗ w`, is the product
of the correlator of the `bᵢ`, applied to `v`, and of the correlator of the `b'ᵢ`, applied to `w` (`cor_tensor`).

*Proof.* By induction on the number of the fields. The products `(b ⊗ b')₍ₙ₎(v ⊗ w) = ∑ᵣ b₍ᵣ₎v ⊗ b'₍ₙ₋₁₋ᵣ₎w` are the
coefficients of a product of two Laurent series.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct
open Ser

universe u v w

variable {R : Type u} [CommRing R] [Algebra ℚ R]

/-! ### Tensor products -/

section Tensor

universe v'

variable {V : Type v} [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  {W : Type v'} [AddCommGroup W] [Module R W] [VertexAlgebra R W]
  {ε₁ : V →ₗ[R] R} {ε₂ : W →ₗ[R] R} {ε : V ⊗[R] W →ₗ[R] R}

/-- **Correlators in a tensor product factorize.** -/
theorem cor_tensor (hε : ∀ v w, ε (v ⊗ₜ w) = ε₁ v * ε₂ w) : ∀ {n : ℕ} (b : Fin n → V)
    (b' : Fin n → W) (v : V) (w : W),
    cor ε (fun i => b i ⊗ₜ[R] b' i) (v ⊗ₜ w) = cor ε₁ b v * cor ε₂ b' w
  | 0, _, _, v, w => hε v w
  | n + 1, b, b', v, w => ext_head fun e => by
    have ih := fun x y => cor_tensor hε (Fin.tail b) (Fin.tail b') x y
    obtain ⟨A, B, hA, hB⟩ := exists_prod_tmul_bounds (R := R) (-1 - e) (b 0) v (b' 0) w
    have h1 : head (cor ε (fun i => b i ⊗ₜ[R] b' i) (v ⊗ₜ w)) e =
        ∑ r ∈ Finset.Icc A B, cor ε₁ (Fin.tail b) (prod (𝕜 := R) r (b 0) v) *
          cor ε₂ (Fin.tail b') (prod (𝕜 := R) (-1 - e - 1 - r) (b' 0) w) := by
      rw [head_cor, prod_tmul (-1 - e) (b 0) v (b' 0) w hA hB, map_sum]
      exact Finset.sum_congr rfl fun r _ => ih _ _
    have h2 : head (cor ε₁ b v * cor ε₂ b' w) e = ∑ i ∈ (Finset.Icc A B).image fun r => -1 - r,
        head (cor ε₁ b v) i * head (cor ε₂ b' w) (e - i) := by
      unfold head
      rw [map_mul]
      refine Laurent.coeff_mul_sum (A := Ser R n) _ _ _ _ fun i hi => ?_
      change cor ε₁ (Fin.tail b) (prod (𝕜 := R) (-1 - i) (b 0) v) *
        cor ε₂ (Fin.tail b') (prod (𝕜 := R) (-1 - (e - i)) (b' 0) w) = 0
      rw [← ih]
      have e1 : -1 - (e - i) = -1 - e - 1 - (-1 - i) := by ring
      have hr : -1 - i ∉ Finset.Icc A B := fun h => hi (Finset.mem_image.mpr ⟨-1 - i, h, by ring⟩)
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
      rw [e1]
      rcases hr with hr | hr
      · rw [hA _ hr, map_zero]
      · rw [hB _ hr, map_zero]
    rw [h1, h2, Finset.sum_image fun r _ s _ h => by omega]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [head_cor, head_cor]
    congr 3
    · ring_nf
    · ring_nf

end Tensor

end VertexAlgebraTools
