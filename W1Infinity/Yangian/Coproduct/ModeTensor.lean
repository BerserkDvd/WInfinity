module

public import W1Infinity.Yangian.Coproduct.TensorAction
public import W1Infinity.Yangian.Modes.ModeValues

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The image of `t₂,₀` on a tensor product of modules

Let `M` be a module of `W_{1+∞}` at level `ψ` and `N` a module at level `χ`. Their tensor product is a module at level
`ψ + χ`, on which `W_{1+∞}` acts through its coproduct (`W1Infinity.W1Inf.tensorModule`). The current acts by
`J_n = J_n ⊗ 1 + 1 ⊗ J_n` (`W1Infinity.W1Inf.modeJ_tmul`). This file computes the action of `V₋₂` and of
`energyOp = V₋₂ + σ₃ ∑_{m ≥ 0} (m+1) J₋ₘ₋₂ Jₘ`, the image of `t₂,₀` under the map from the algebra of M2 branes to the
modes, on a pure tensor `x ⊗ y`. The vectors `x`, `y` are killed by the modes `J_m`, `m ≥ K`, so the sums are finite.

## Main statements

* `modeV_neg_two_tmul`: `V₋₂ (x ⊗ y) = V₋₂x ⊗ y + x ⊗ V₋₂y + σ₃ ∑_{m < K} (m+1) (J_m x ⊗ J₋ₘ₋₂ y - J₋ₘ₋₂ x ⊗ J_m y)`.
* `energyOp_tmul`: **the image of `t₂,₀` on a tensor product** is
  `energyOp (x ⊗ y) = energyOp x ⊗ y + x ⊗ energyOp y + 2σ₃ ∑_{m < K} (m+1) J_m x ⊗ J₋ₘ₋₂ y`.

The cross term pairs the modes `J_m`, `m ≥ 0`, of the left factor with the modes `J₋ₘ₋₂` of the right factor. It is
the term `2σ₃ ∑ (m+1) J_m ⊗ J₋ₘ₋₂` with which Gaiotto and Rapčák add one boson to their map from the algebra of M2
branes to `N` bosons (arXiv:2012.04118, §2.6).

## Proof

The mode `V₋₂` is `V₍₀₎`. By `W1Infinity.W1Inf.coprod_spin3` the coproduct sends `V` to
`V ⊗ 1 + 1 ⊗ V + (σ₃/2)(J ⊗ ∂J - ∂J ⊗ J)` plus derivatives `∂a`, and `(∂a)₍₀₎ = 0`. The mode `(0)` of
`J ⊗ ∂J - ∂J ⊗ J` is `2 ∑_{k ∈ ℤ} (k+1) J_k ⊗ J₋ₖ₋₂` (`act_zero_J_J`). The quadratic term of `energyOp` on
`J ⊗ 1 + 1 ⊗ J` contributes `σ₃ ∑_{m ≥ 0} (m+1) (J₋ₘ₋₂ ⊗ J_m + J_m ⊗ J₋ₘ₋₂)` across the two factors. The terms
`J₋ₘ₋₂ x ⊗ J_m y` cancel, and the terms `J_m x ⊗ J₋ₘ₋₂ y` add up.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ χ : R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ χ) N]

attribute [local instance] tensorModule

/-- The mode `(0)` of `J ⊗ ∂J - ∂J ⊗ J` on a tensor product, the part of `V₋₂` that is quadratic in the current:
`2 ∑_{m < K} (m+1) (J_m x ⊗ J₋ₘ₋₂ y - J₋ₘ₋₂ x ⊗ J_m y)`. The same computation for the mode `(2)`, the zero mode of
this field of weight three, is `act_two_J_J`. -/
theorem act_zero_J_J {K : ℕ} {x : M} {y : N} (hx : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M m x = 0)
    (hy : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ χ N m y = 0) :
    letI : VertexModule R (W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) (M ⊗[R] N) := VertexModule.tensor
    VertexModule.act (R := R) 0 (J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ) - T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] J ε₁ ε₂ χ)
      (x ⊗ₜ[R] y) = (2 : R) • ∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M m x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (-(m : ℤ) - 2) y -
          modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N m y) := by
  have hx' : ∀ i : ℤ, (K : ℤ) ≤ i → modeJ ε₁ ε₂ ψ M i x = 0 := fun i hi => by
    have := hx i.toNat (by omega)
    rwa [show ((i.toNat : ℕ) : ℤ) = i by omega] at this
  have hy' : ∀ i : ℤ, (K : ℤ) ≤ i → modeJ ε₁ ε₂ χ N i y = 0 := fun i hi => by
    have := hy i.toNat (by omega)
    rwa [show ((i.toNat : ℕ) : ℤ) = i by omega] at this
  have hTx : ∀ i : ℤ, VertexModule.act (R := R) i (T (𝕜 := R) (J ε₁ ε₂ ψ)) x =
      (-(i : R)) • modeJ ε₁ ε₂ ψ M (i - 1) x := fun i => VertexModule.act_T i _ x
  have hTy : ∀ i : ℤ, VertexModule.act (R := R) i (T (𝕜 := R) (J ε₁ ε₂ χ)) y =
      (-(i : R)) • modeJ ε₁ ε₂ χ N (i - 1) y := fun i => VertexModule.act_T i _ y
  -- both terms are sums of `g k = J_{k-1} x ⊗ J_{-k-1} y` over `-K ≤ k ≤ K`
  let g : ℤ → M ⊗[R] N := fun k => modeJ ε₁ ε₂ ψ M (k - 1) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (-k - 1) y
  rw [map_sub, LinearMap.sub_apply,
    VertexModule.tensor_act_tmul 0 (J ε₁ ε₂ ψ) (T (𝕜 := R) (J ε₁ ε₂ χ)) x y (A := -(K : ℤ) + -1) (B := K + -1)
      (fun i hi => by rw [hTy, hy' _ (by omega), smul_zero]) (fun i hi => hx' i (by omega)),
    VertexModule.tensor_act_tmul 0 (T (𝕜 := R) (J ε₁ ε₂ ψ)) (J ε₁ ε₂ χ) x y (A := -(K : ℤ)) (B := K)
      (fun i hi => hy' _ (by omega)) (fun i hi => by rw [hTx, hx' _ (by omega), smul_zero])]
  have e1 : ∑ i ∈ Finset.Icc (-(K : ℤ) + -1) (K + -1), VertexModule.act (R := R) i (J ε₁ ε₂ ψ) x ⊗ₜ[R]
      VertexModule.act (R := R) (0 - i - 1) (T (𝕜 := R) (J ε₁ ε₂ χ)) y =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : R) • g k := by
    rw [← Finset.image_add_right_Icc, Finset.sum_image fun i _ j _ h => by simpa using h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : 0 - (k + -1) - 1 - 1 = -k - 1 := by ring
    rw [hTy, e, TensorProduct.tmul_smul, show k + -1 = k - 1 by ring]
    change _ • g k = _
    congr 1; push_cast; ring
  have e2 : ∑ i ∈ Finset.Icc (-(K : ℤ)) K, VertexModule.act (R := R) i (T (𝕜 := R) (J ε₁ ε₂ ψ)) x ⊗ₜ[R]
      VertexModule.act (R := R) (0 - i - 1) (J ε₁ ε₂ χ) y =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (-(k : R)) • g k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hTx, ← TensorProduct.smul_tmul', show (0 : ℤ) - k - 1 = -k - 1 by ring]
    rfl
  rw [e1, e2, ← Finset.sum_sub_distrib]
  have e3 : ∀ k ∈ Finset.Icc (-(K : ℤ)) K, (k : R) • g k - (-(k : R)) • g k = (2 * (k : R)) • g k :=
    fun k _ => by module
  rw [Finset.sum_congr rfl e3, sum_Icc_neg, Int.cast_zero, mul_zero, zero_smul, zero_add, Finset.smul_sum]
  -- the terms `k = m + 1` and `k = -(m + 1)`
  refine Finset.sum_congr rfl fun m _ => ?_
  have ea : ((m : ℤ) + 1 - 1) = m := by ring
  have eb : (-((m : ℤ) + 1) - 1) = -(m : ℤ) - 2 := by ring
  simp only [g, ea, eb, show -(-((m : ℤ) + 1)) - 1 = (m : ℤ) by ring]
  push_cast
  module

/-- **`V₋₂` on a tensor product** of modules, for vectors `x`, `y` killed by the modes `J_m`, `m ≥ K`. -/
theorem modeV_neg_two_tmul {K : ℕ} {x : M} {y : N} (hx : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M m x = 0)
    (hy : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ χ N m y = 0) :
    modeV ε₁ ε₂ (ψ + χ) (M ⊗[R] N) (-2) (x ⊗ₜ y) =
      modeV ε₁ ε₂ ψ M (-2) x ⊗ₜ y + x ⊗ₜ modeV ε₁ ε₂ χ N (-2) y +
        sigma₃ ε₁ ε₂ • ∑ m ∈ range K, ((m : R) + 1) •
          (modeJ ε₁ ε₂ ψ M m x ⊗ₜ modeJ ε₁ ε₂ χ N (-(m : ℤ) - 2) y -
            modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) x ⊗ₜ modeJ ε₁ ε₂ χ N m y) := by
  -- the zero modes of derivatives vanish
  have hTx : ∀ a : W1Inf R ε₁ ε₂ ψ, VertexModule.act (R := R) 0 (T (𝕜 := R) a) x = 0 := fun a => by
    rw [VertexModule.act_T, Int.cast_zero, neg_zero, zero_smul]
  have hTy : ∀ b : W1Inf R ε₁ ε₂ χ, VertexModule.act (R := R) 0 (T (𝕜 := R) b) y = 0 := fun b => by
    rw [VertexModule.act_T, Int.cast_zero, neg_zero, zero_smul]
  let F : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ →ₗ[R] M ⊗[R] N :=
    (LinearMap.applyₗ (x ⊗ₜ[R] y)).comp
      ((VertexModule.tensor (R := R) (V := W1Inf R ε₁ ε₂ ψ) (W := W1Inf R ε₁ ε₂ χ) (M := M) (N := N)).act 0)
  have hl : ∀ a, F (a ⊗ₜ[R] vac (𝕜 := R)) = VertexModule.act (R := R) 0 a x ⊗ₜ[R] y :=
    fun a => VertexModule.tensor_act_left 0 a x y
  have hr : ∀ b, F (vac (𝕜 := R) ⊗ₜ[R] b) = x ⊗ₜ[R] VertexModule.act (R := R) 0 b y :=
    fun b => VertexModule.tensor_act_right 0 b x y
  have hF : F (J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ) - T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] J ε₁ ε₂ χ) = _ :=
    act_zero_J_J ε₁ ε₂ ψ χ hx hy
  change F (coprod ε₁ ε₂ ψ χ (spin3 ε₁ ε₂ (ψ + χ))) = _
  rw [coprod_spin3]
  generalize J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ) - T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] J ε₁ ε₂ χ = z at hF ⊢
  simp only [map_add, map_sub, map_smul, hF, hl, hr, hTx, hTy, TensorProduct.tmul_zero, TensorProduct.zero_tmul,
    smul_zero, add_zero, sub_zero, smul_smul]
  change modeV ε₁ ε₂ ψ M (-2) x ⊗ₜ y + x ⊗ₜ modeV ε₁ ε₂ χ N (-2) y + _ = _
  rw [show ratHalf R * sigma₃ ε₁ ε₂ * 2 = sigma₃ ε₁ ε₂ by linear_combination sigma₃ ε₁ ε₂ * two_mul_ratHalf (R := R)]

/-- **The image of `t₂,₀` on a tensor product**: `energyOp (x ⊗ y)` is
`energyOp x ⊗ y + x ⊗ energyOp y + 2σ₃ ∑_{m < K} (m+1) J_m x ⊗ J₋ₘ₋₂ y`, for vectors `x`, `y` killed by the modes `J_m`,
`m ≥ K`. -/
theorem energyOp_tmul {K : ℕ} {x : M} {y : N} (hx : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M m x = 0)
    (hy : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ χ N m y = 0) :
    energyOp ε₁ ε₂ (ψ + χ) (M ⊗[R] N) (x ⊗ₜ y) =
      energyOp ε₁ ε₂ ψ M x ⊗ₜ y + x ⊗ₜ energyOp ε₁ ε₂ χ N y +
        (2 * sigma₃ ε₁ ε₂) • ∑ m ∈ range K, ((m : R) + 1) •
          (modeJ ε₁ ε₂ ψ M m x ⊗ₜ modeJ ε₁ ε₂ χ N (-(m : ℤ) - 2) y) := by
  have e : ∀ m : ℕ, (-2 : ℤ) - m = -(m : ℤ) - 2 := fun m => by ring
  -- the quadratic sums are finite sums of `K` terms on `x`, `y` and `x ⊗ y`
  have hq : Yangian.quadSum (modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N)) (smooth_modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N))
      (fun m => (m : R) + 1) (-2) 0 (x ⊗ₜ y) = ∑ m ∈ range K, ((m : R) + 1) •
        modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ M m x ⊗ₜ y + x ⊗ₜ modeJ ε₁ ε₂ χ N m y) := by
    unfold Yangian.quadSum
    rw [VertexAlgebraTools.locSum_eq_sum _ _ (N := K) fun m hm => by
      rw [LinearMap.smul_apply, mul_apply_eq_comp, zero_add, modeJ_tmul, hx m hm, hy m hm,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero, smul_zero]]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, zero_add, modeJ_tmul, e]
  have hqx : Yangian.quadSum (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) (fun m => (m : R) + 1) (-2) 0 x =
      ∑ m ∈ range K, ((m : R) + 1) • modeJ ε₁ ε₂ ψ M (-(m : ℤ) - 2) (modeJ ε₁ ε₂ ψ M m x) := by
    unfold Yangian.quadSum
    rw [VertexAlgebraTools.locSum_eq_sum _ _ (N := K) fun m hm => by
      rw [LinearMap.smul_apply, mul_apply_eq_comp, zero_add, hx m hm, map_zero, smul_zero]]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, zero_add, e]
  have hqy : Yangian.quadSum (modeJ ε₁ ε₂ χ N) (smooth_modeJ ε₁ ε₂ χ N) (fun m => (m : R) + 1) (-2) 0 y =
      ∑ m ∈ range K, ((m : R) + 1) • modeJ ε₁ ε₂ χ N (-(m : ℤ) - 2) (modeJ ε₁ ε₂ χ N m y) := by
    unfold Yangian.quadSum
    rw [VertexAlgebraTools.locSum_eq_sum _ _ (N := K) fun m hm => by
      rw [LinearMap.smul_apply, mul_apply_eq_comp, zero_add, hy m hm, map_zero, smul_zero]]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, zero_add, e]
  unfold energyOp
  rw [LinearMap.add_apply, LinearMap.smul_apply, modeV_neg_two_tmul ε₁ ε₂ ψ χ hx hy, hq, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, hqx, hqy]
  simp only [map_add, modeJ_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  module

end W1Infinity.W1Inf
