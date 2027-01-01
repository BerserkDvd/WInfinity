module

public import VertexAlgebraTools.Series.GeneratingFunctions
public import VertexAlgebraTools.Modules.TensorProducts
public import W1Infinity.Yangian.Modes.Action

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The affine Yangian on tensor products of modules

Let `M` and `N` be modules of `W_{1+∞}` of levels `ψ` and `χ`. Through the coproduct `W(ψ+χ) → W(ψ) ⊗ W(χ)` the space
`M ⊗ N` is a module of level `ψ + χ` (`tensorModule`, not a global instance). The operator `t` of the affine Yangian
acts on it by (compare Schiffmann, Vasserot, arXiv:1202.2756, Theorem 7.9, and Procházka, arXiv:1512.07178, (2.42))

`t (x ⊗ y) = t x ⊗ y + x ⊗ (t - σ₃ψ L₀) y + σ₃ ∑_{m ≥ 1} m J_m x ⊗ J₋ₘ y + (terms with J₀)`

(`yangianT_tmul`). Let `v ∈ M` and `w ∈ N` be annihilated by the `J_m` with `m > 0`, and let them be eigenvectors of
`J₀`, `L₀`, `t` and all `ψ_n`, for example highest weight vectors. Then so is `v ⊗ w`, and

* `e_j (v ⊗ w) = e_j v ⊗ w + v ⊗ g_j + σ₃ ∑_{i < j} p_i v ⊗ g_{j-1-i}`, `g_j = ∑ₖ C(j,k) (-σ₃ψ)^{j-k} e_k w`
  (`yangianE_tmul`), where `p_i` is the eigenvalue of `ψ_i` on `v`;
* **the generating function `ψ(u) = 1 + σ₃ ∑ₙ ψ_n u^{-n-1}` has the eigenvalue `ψ_M(u) ψ_N(u + σ₃ψ)` on `v ⊗ w`**
  (`yangianPsi_tmul`). Products of generating functions are written with `GeneratingFunctions.mulSeq`, and the shift
  `u ↦ u - c` with `GeneratingFunctions.shiftSeq c`.

The proof: `t` minus its eigenvalue maps `e_j v ⊗ w` to `e_{j+1} v ⊗ w + σ₃ p_j v ⊗ e₀ w`, because `J₁ e_j v = p_j v`
and `J_m e_j v = 0` for `m ≥ 2` (`modeJ_yangianE`), and it maps `v ⊗ e_j w` to `v ⊗ (e_{j+1} - σ₃ψ e_j) w`. The formula
for `e_j (v ⊗ w)` solves this recursion, and `ψ_n = J₁ e_n` on a vector that `J₁` annihilates.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

section Tensor

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ χ : R) (M N : Type*) [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ χ) N]

/-- **The tensor product** of a module of level `ψ` and a module of level `χ`: a module of level `ψ + χ`, on which the
algebra acts through its coproduct. -/
@[reducible] def tensorModule : VertexModule R (W1Inf R ε₁ ε₂ (ψ + χ)) (M ⊗[R] N) :=
  letI : VertexModule R (W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) (M ⊗[R] N) := VertexModule.tensor
  VertexModule.comap (coprod ε₁ ε₂ ψ χ)

attribute [local instance] tensorModule

variable {M N} (x : M) (y : N)

/-- The modes of the current on a tensor product. -/
theorem modeJ_tmul (n : ℤ) : modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) n (x ⊗ₜ y) =
    modeJ ε₁ ε₂ ψ M n x ⊗ₜ y + x ⊗ₜ modeJ ε₁ ε₂ χ N n y := by
  change (VertexModule.tensor (R := R) (V := W1Inf R ε₁ ε₂ ψ) (W := W1Inf R ε₁ ε₂ χ)).act n
    (coprod ε₁ ε₂ ψ χ (J ε₁ ε₂ (ψ + χ))) (x ⊗ₜ y) = _
  rw [coprod_J, map_add, LinearMap.add_apply, VertexModule.tensor_act_left, VertexModule.tensor_act_right]
  rfl

/-- The modes of `∂J`. -/
theorem act_T_J (n : ℤ) : VertexModule.act (R := R) (n + 1) (T (𝕜 := R) (J ε₁ ε₂ ψ)) x =
    (-((n : R) + 1)) • modeJ ε₁ ε₂ ψ M n x := by
  rw [VertexModule.act_T, add_sub_cancel_right]; push_cast; rfl

/-- The modes of the stress tensor on a tensor product. -/
theorem modeL_tmul (n : ℤ) : modeL ε₁ ε₂ (ψ + χ) (M ⊗[R] N) n (x ⊗ₜ y) =
    modeL ε₁ ε₂ ψ M n x ⊗ₜ y + x ⊗ₜ modeL ε₁ ε₂ χ N n y -
      (ratHalf R * sigma₃ ε₁ ε₂ * ψ * (n + 1)) • (x ⊗ₜ[R] modeJ ε₁ ε₂ χ N n y) +
      (ratHalf R * sigma₃ ε₁ ε₂ * χ * (n + 1)) • (modeJ ε₁ ε₂ ψ M n x ⊗ₜ[R] y) := by
  change (VertexModule.tensor (R := R) (V := W1Inf R ε₁ ε₂ ψ) (W := W1Inf R ε₁ ε₂ χ)).act (n + 1)
    (coprod ε₁ ε₂ ψ χ (stress ε₁ ε₂ (ψ + χ))) (x ⊗ₜ y) = _
  rw [coprod_stress]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    VertexModule.tensor_act_left, VertexModule.tensor_act_right, act_T_J, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul', smul_smul]
  change modeL ε₁ ε₂ ψ M n x ⊗ₜ y + x ⊗ₜ modeL ε₁ ε₂ χ N n y + _ - _ = _
  module

/-- The modes of `∂T`. -/
theorem act_T_stress (n : ℤ) : VertexModule.act (R := R) (n + 2) (T (𝕜 := R) (stress ε₁ ε₂ ψ)) x =
    (-((n : R) + 2)) • modeL ε₁ ε₂ ψ M n x := by
  have e : n + 2 - 1 = n + 1 := by ring
  rw [VertexModule.act_T, e]; push_cast; rfl

/-- The modes of `∂²J`. -/
theorem act_T_T_J (n : ℤ) : VertexModule.act (R := R) (n + 2) (T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ))) x =
    (((n : R) + 2) * (n + 1)) • modeJ ε₁ ε₂ ψ M n x := by
  have e : n + 2 - 1 = n + 1 := by ring
  rw [VertexModule.act_T, e, act_T_J, smul_smul]; push_cast; congr 1; ring

/-- A sum over the integers `-K ≤ j ≤ K`. -/
theorem sum_Icc_neg {G : Type*} [AddCommMonoid G] (g : ℤ → G) (K : ℕ) : ∑ j ∈ Finset.Icc (-(K : ℤ)) K, g j =
    g 0 + ∑ m ∈ range K, (g ((m : ℤ) + 1) + g (-((m : ℤ) + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert ((K : ℤ) + 1) (insert (-((K : ℤ) + 1)) (Finset.Icc (-(K : ℤ)) K)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [e, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]
    abel

/-- The zero mode of `J ⊗ ∂J - ∂J ⊗ J`. -/
theorem act_two_J_J {K : ℕ} (hx : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M (m + 1) x = 0)
    (hy : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ χ N (m + 1) y = 0) :
    letI : VertexModule R (W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) (M ⊗[R] N) := VertexModule.tensor
    VertexModule.act (R := R) 2 (J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ) - T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] J ε₁ ε₂ χ)
      (x ⊗ₜ[R] y) = (2 : R) • (∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (m + 1) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (-((m : ℤ) + 1)) y) -
      ∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (m + 1) y)) := by
  have hx' : ∀ i : ℤ, (K : ℤ) < i → modeJ ε₁ ε₂ ψ M i x = 0 := fun i hi => by
    have := hx (i - 1).toNat (by omega)
    rwa [show (((i - 1).toNat : ℤ) + 1) = i by omega] at this
  have hy' : ∀ i : ℤ, (K : ℤ) < i → modeJ ε₁ ε₂ χ N i y = 0 := fun i hi => by
    have := hy (i - 1).toNat (by omega)
    rwa [show (((i - 1).toNat : ℤ) + 1) = i by omega] at this
  have hTx : ∀ i : ℤ, VertexModule.act (R := R) i (T (𝕜 := R) (J ε₁ ε₂ ψ)) x = (-(i : R)) • modeJ ε₁ ε₂ ψ M (i - 1) x :=
    fun i => VertexModule.act_T i _ x
  have hTy : ∀ i : ℤ, VertexModule.act (R := R) i (T (𝕜 := R) (J ε₁ ε₂ χ)) y = (-(i : R)) • modeJ ε₁ ε₂ χ N (i - 1) y :=
    fun i => VertexModule.act_T i _ y
  let g : ℤ → M ⊗[R] N := fun j => modeJ ε₁ ε₂ ψ M j x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (-j) y
  rw [map_sub, LinearMap.sub_apply,
    VertexModule.tensor_act_tmul 2 (J ε₁ ε₂ ψ) (T (𝕜 := R) (J ε₁ ε₂ χ)) x y (A := -(K : ℤ)) (B := K)
      (fun i hi => by rw [hTy, hy' _ (by omega), smul_zero]) (fun i hi => hx' i hi),
    VertexModule.tensor_act_tmul 2 (T (𝕜 := R) (J ε₁ ε₂ ψ)) (J ε₁ ε₂ χ) x y (A := -(K : ℤ) + 1) (B := K + 1)
      (fun i hi => hy' _ (by omega)) (fun i hi => by rw [hTx, hx' _ (by omega), smul_zero])]
  have e1 : ∑ i ∈ Finset.Icc (-(K : ℤ)) K, VertexModule.act (R := R) i (J ε₁ ε₂ ψ) x ⊗ₜ[R]
      VertexModule.act (R := R) (2 - i - 1) (T (𝕜 := R) (J ε₁ ε₂ χ)) y =
      ∑ i ∈ Finset.Icc (-(K : ℤ)) K, ((i : R) - 1) • g i := Finset.sum_congr rfl fun i _ => by
    have e : 2 - i - 1 - 1 = -i := by ring
    rw [hTy, e, TensorProduct.tmul_smul]
    change _ • g i = _
    congr 1; push_cast; ring
  have e2 : ∑ i ∈ Finset.Icc (-(K : ℤ) + 1) (K + 1), VertexModule.act (R := R) i (T (𝕜 := R) (J ε₁ ε₂ ψ)) x ⊗ₜ[R]
      VertexModule.act (R := R) (2 - i - 1) (J ε₁ ε₂ χ) y =
      ∑ i ∈ Finset.Icc (-(K : ℤ)) K, (-((i : R) + 1)) • g i := by
    rw [← Finset.image_add_right_Icc, Finset.sum_image fun i _ j _ h => by simpa using h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : 2 - (i + 1) - 1 = -i := by ring
    rw [hTx, e, add_sub_cancel_right, ← TensorProduct.smul_tmul']
    change _ • g i = _
    congr 1; push_cast; ring
  rw [e1, e2, ← Finset.sum_sub_distrib]
  have e3 : ∀ i ∈ Finset.Icc (-(K : ℤ)) K, ((i : R) - 1) • g i - (-((i : R) + 1)) • g i = (2 * (i : R)) • g i :=
    fun i _ => by module
  rw [Finset.sum_congr rfl e3, sum_Icc_neg, Int.cast_zero, mul_zero, zero_smul, zero_add, Finset.sum_add_distrib,
    smul_sub, Finset.smul_sum, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul]; push_cast; rfl
  · refine Finset.sum_congr rfl fun m _ => ?_
    have e : modeJ ε₁ ε₂ χ N (-(-((m : ℤ) + 1))) y = modeJ ε₁ ε₂ χ N (m + 1) y := by rw [neg_neg]
    change (2 * ((-((m : ℤ) + 1) : ℤ) : R)) • (_ ⊗ₜ[R] modeJ ε₁ ε₂ χ N (-(-((m : ℤ) + 1))) y) = _
    rw [e, smul_smul, ← neg_smul]; push_cast; congr 1; ring

/-- The zero mode of the field of spin three on a tensor product. -/
theorem modeV_zero_tmul {K : ℕ} (hx : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M (m + 1) x = 0)
    (hy : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ χ N (m + 1) y = 0) :
    modeV ε₁ ε₂ (ψ + χ) (M ⊗[R] N) 0 (x ⊗ₜ y) =
      modeV ε₁ ε₂ ψ M 0 x ⊗ₜ y + x ⊗ₜ modeV ε₁ ε₂ χ N 0 y +
      sigma₃ ε₁ ε₂ • (∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (m + 1) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (-((m : ℤ) + 1)) y) -
      ∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (m + 1) y)) -
      (sigma₃ ε₁ ε₂ * ψ) • (x ⊗ₜ[R] modeL ε₁ ε₂ χ N 0 y) + (sigma₃ ε₁ ε₂ * χ) • (modeL ε₁ ε₂ ψ M 0 x ⊗ₜ[R] y) +
      (ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (χ * (χ - ψ))) • (modeJ ε₁ ε₂ ψ M 0 x ⊗ₜ[R] y) +
      (ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (ψ * (ψ - χ))) • (x ⊗ₜ[R] modeJ ε₁ ε₂ χ N 0 y) := by
  have hTx := act_T_stress ε₁ ε₂ ψ x 0
  have hTy := act_T_stress ε₁ ε₂ χ y 0
  have hJx := act_T_T_J ε₁ ε₂ ψ x 0
  have hJy := act_T_T_J ε₁ ε₂ χ y 0
  rw [zero_add, Int.cast_zero, zero_add] at hTx hTy hJx hJy
  let F : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ →ₗ[R] M ⊗[R] N :=
    (LinearMap.applyₗ (x ⊗ₜ[R] y)).comp
      ((VertexModule.tensor (R := R) (V := W1Inf R ε₁ ε₂ ψ) (W := W1Inf R ε₁ ε₂ χ) (M := M) (N := N)).act 2)
  have hl : ∀ a, F (a ⊗ₜ[R] vac (𝕜 := R)) = VertexModule.act (R := R) 2 a x ⊗ₜ[R] y :=
    fun a => VertexModule.tensor_act_left 2 a x y
  have hr : ∀ b, F (vac (𝕜 := R) ⊗ₜ[R] b) = x ⊗ₜ[R] VertexModule.act (R := R) 2 b y :=
    fun b => VertexModule.tensor_act_right 2 b x y
  have hF : F (J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ) - T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] J ε₁ ε₂ χ) = _ :=
    act_two_J_J ε₁ ε₂ ψ χ x y hx hy
  change F (coprod ε₁ ε₂ ψ χ (spin3 ε₁ ε₂ (ψ + χ))) = _
  rw [coprod_spin3]
  generalize J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ) - T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] J ε₁ ε₂ χ = z at hF ⊢
  simp only [map_add, map_sub, map_smul, hF, hl, hr, hTx, hTy, hJx, hJy, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  change modeV ε₁ ε₂ ψ M 0 x ⊗ₜ y + x ⊗ₜ modeV ε₁ ε₂ χ N 0 y + _ + _ - _ + _ + _ = _
  have h2 := two_mul_ratHalf (R := R)
  match_scalars
  all_goals first
    | ring1
    | linear_combination (sigma₃ ε₁ ε₂) * h2
    | linear_combination (-sigma₃ ε₁ ε₂) * h2
    | linear_combination (sigma₃ ε₁ ε₂ * χ) * h2
    | linear_combination (-(sigma₃ ε₁ ε₂ * ψ)) * h2
    | linear_combination (ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (χ * (χ - ψ))) * h2
    | linear_combination (ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (ψ * (ψ - χ))) * h2

/-- The operator `∑_{m ≥ 1} m J₋ₘJₘ` on a tensor product. -/
theorem bilocal_tmul {K : ℕ} (hx : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M (m + 1) x = 0)
    (hy : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ χ N (m + 1) y = 0) :
    Yangian.bilocal (modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N)) (smooth_modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N)) (x ⊗ₜ y) =
      Yangian.bilocal (modeJ ε₁ ε₂ ψ M) (smooth_modeJ ε₁ ε₂ ψ M) x ⊗ₜ y +
      x ⊗ₜ Yangian.bilocal (modeJ ε₁ ε₂ χ N) (smooth_modeJ ε₁ ε₂ χ N) y +
      (∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (m + 1) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (-((m : ℤ) + 1)) y) +
      ∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (-((m : ℤ) + 1)) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (m + 1) y)) := by
  unfold Yangian.bilocal
  rw [VertexAlgebraTools.locSum_eq_sum _ _ (N := K) fun m hm => by
      rw [LinearMap.smul_apply, mul_apply_eq_comp, modeJ_tmul, hx m hm, hy m hm, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, add_zero, map_zero, smul_zero],
    VertexAlgebraTools.locSum_eq_sum _ _ (N := K) fun m hm => by
      rw [LinearMap.smul_apply, mul_apply_eq_comp, hx m hm, map_zero, smul_zero],
    VertexAlgebraTools.locSum_eq_sum _ _ (N := K) fun m hm => by
      rw [LinearMap.smul_apply, mul_apply_eq_comp, hy m hm, map_zero, smul_zero],
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [LinearMap.smul_apply, mul_apply_eq_comp, modeJ_tmul, map_add, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  module

/-- **The operator `t` on a tensor product**:
`t (x ⊗ y) = t x ⊗ y + x ⊗ (t - σ₃ψ L₀) y + σ₃ ∑_{m ≥ 1} m J_m x ⊗ J₋ₘ y + (terms with J₀)`. Here `K` is a bound for the
sum. -/
theorem yangianT_tmul {K : ℕ} (hx : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ ψ M (m + 1) x = 0)
    (hy : ∀ m : ℕ, K ≤ m → modeJ ε₁ ε₂ χ N (m + 1) y = 0) :
    yangianT ε₁ ε₂ (ψ + χ) (M ⊗[R] N) (x ⊗ₜ y) =
      yangianT ε₁ ε₂ ψ M x ⊗ₜ y + x ⊗ₜ yangianT ε₁ ε₂ χ N y - (sigma₃ ε₁ ε₂ * ψ) • (x ⊗ₜ[R] modeL ε₁ ε₂ χ N 0 y) +
      sigma₃ ε₁ ε₂ • ∑ m ∈ range K, ((m : R) + 1) •
        (modeJ ε₁ ε₂ ψ M (m + 1) x ⊗ₜ[R] modeJ ε₁ ε₂ χ N (-((m : ℤ) + 1)) y) +
      (ratInv R 6 * sigma₃ ε₁ ε₂) • (modeJ ε₁ ε₂ ψ M 0 x ⊗ₜ[R] modeJ ε₁ ε₂ χ N 0 y) +
      (ratInv R 6 * sigma₃ ε₁ ε₂ ^ 2 * ψ * (2 * ψ + χ)) • (x ⊗ₜ[R] modeJ ε₁ ε₂ χ N 0 y) -
      (ratInv R 6 * sigma₃ ε₁ ε₂ ^ 2 * χ * (2 * ψ + χ)) • (modeJ ε₁ ε₂ ψ M 0 x ⊗ₜ[R] y) := by
  unfold yangianT Yangian.hamiltonian
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_add,
    modeV_zero_tmul ε₁ ε₂ ψ χ x y hx hy, bilocal_tmul ε₁ ε₂ ψ χ x y hx hy, modeL_tmul, modeJ_tmul,
    TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', Int.cast_zero, zero_add]
  have h2 := two_mul_ratHalf (R := R)
  have h3 := three_mul_ratThird (R := R)
  have h6 : ratInv R 6 = ratHalf R * ratThird R := by unfold ratInv ratHalf ratThird; rw [← map_mul]; norm_num
  match_scalars
  all_goals first
    | ring1
    | linear_combination (sigma₃ ε₁ ε₂) * h2
    | linear_combination (-(sigma₃ ε₁ ε₂ * ψ)) * h2
    | linear_combination (ratInv R 6 * sigma₃ ε₁ ε₂) * h2
    | linear_combination (ratHalf R ^ 2 * sigma₃ ε₁ ε₂ ^ 2 * χ * (ψ + χ)) * h3 +
        (sigma₃ ε₁ ε₂ ^ 2 * χ * (2 * ψ + χ)) * h6 -
        (ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * χ * (2 * ψ + χ)) * h2
    | linear_combination (ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * ψ * (2 * ψ + χ)) * h2 -
        (ratHalf R ^ 2 * sigma₃ ε₁ ε₂ ^ 2 * ψ * (ψ + χ)) * h3 - (sigma₃ ε₁ ε₂ ^ 2 * ψ * (2 * ψ + χ)) * h6

end Tensor

/-! ### Level one of a highest weight vector -/

section LevelOne

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {M : Type*} [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] {v : M} {τ q h : R} {p : ℕ → R}

/-- `e_{j+1} v = (t - τ) e_j v`. -/
theorem yangianE_succ_apply (ht : yangianT ε₁ ε₂ ψ M v = τ • v) (j : ℕ) :
    yangianE ε₁ ε₂ ψ M (j + 1) v =
      yangianT ε₁ ε₂ ψ M (yangianE ε₁ ε₂ ψ M j v) - τ • yangianE ε₁ ε₂ ψ M j v := by
  change ⁅yangianT ε₁ ε₂ ψ M, yangianE ε₁ ε₂ ψ M j⁆ v = _
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, ht, map_smul]

/-- `ψ_j v = J₁ e_j v`. -/
theorem yangianPsi_apply_eq (h1 : modeJ ε₁ ε₂ ψ M 1 v = 0) (j : ℕ) :
    yangianPsi ε₁ ε₂ ψ M j v = modeJ ε₁ ε₂ ψ M 1 (yangianE ε₁ ε₂ ψ M j v) := by
  change ⁅yangianE ε₁ ε₂ ψ M j, -modeJ ε₁ ε₂ ψ M 1⁆ v = _
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.neg_apply,
    LinearMap.neg_apply, h1, neg_zero, map_zero, zero_sub, neg_neg]

/-- `J_m e_j v = 0` for `m ≥ 2`. -/
theorem modeJ_yangianE (hJ : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (m + 1) v = 0) (ht : yangianT ε₁ ε₂ ψ M v = τ • v)
    (hp : ∀ n, yangianPsi ε₁ ε₂ ψ M n v = p n • v) (m j : ℕ) :
    modeJ ε₁ ε₂ ψ M (m + 2) (yangianE ε₁ ε₂ ψ M j v) = 0 := by
  have h1 : modeJ ε₁ ε₂ ψ M 1 v = 0 := by simpa using hJ 0
  have hE : ∀ j, modeJ ε₁ ε₂ ψ M 1 (yangianE ε₁ ε₂ ψ M j v) = p j • v := fun j => by
    rw [← yangianPsi_apply_eq h1, hp]
  -- `L₁ = J₁t - tJ₁`
  have hL : ∀ x : M, modeL ε₁ ε₂ ψ M 1 x =
      modeJ ε₁ ε₂ ψ M 1 (yangianT ε₁ ε₂ ψ M x) - yangianT ε₁ ε₂ ψ M (modeJ ε₁ ε₂ ψ M 1 x) := fun x => by
    have e := LinearMap.congr_fun (yangianF_one ε₁ ε₂ ψ M) x
    change (-⁅yangianT ε₁ ε₂ ψ M, -modeJ ε₁ ε₂ ψ M 1⁆) x = _ at e
    rw [lie_neg, neg_neg, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      LinearMap.neg_apply] at e
    rw [← neg_eq_iff_eq_neg.mpr e, neg_sub]
  have hLv : modeL ε₁ ε₂ ψ M 1 v = 0 := by rw [hL, ht, map_smul, h1, map_zero, smul_zero, sub_zero]
  have hLE : ∀ j, modeL ε₁ ε₂ ψ M 1 (yangianE ε₁ ε₂ ψ M j v) = p (j + 1) • v := fun j => by
    have e : yangianT ε₁ ε₂ ψ M (yangianE ε₁ ε₂ ψ M j v) = yangianE ε₁ ε₂ ψ M (j + 1) v +
        τ • yangianE ε₁ ε₂ ψ M j v := by rw [yangianE_succ_apply ht, sub_add_cancel]
    rw [hL, e, map_add, map_smul, hE, hE, map_smul, ht, smul_comm τ, add_sub_cancel_right]
  have hc : ∀ (m : ℕ) (x : M), (-((m : R) + 1)) • modeJ ε₁ ε₂ ψ M (m + 2) x =
      modeL ε₁ ε₂ ψ M 1 (modeJ ε₁ ε₂ ψ M (m + 1) x) - modeJ ε₁ ε₂ ψ M (m + 1) (modeL ε₁ ε₂ ψ M 1 x) := fun m x => by
    have e := LinearMap.congr_fun ((currentModes ε₁ ε₂ ψ M).LJ 1 (m + 1)) x
    have e' : (1 : ℤ) + (m + 1) = m + 2 := by ring
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, e', LinearMap.smul_apply] at e
    rw [e]; push_cast; rfl
  have hu : ∀ (m : ℕ) (x : M), (-((m : R) + 1)) • x = 0 → x = 0 := fun m x hx =>
    eq_zero_of_natCast_smul (R := R) m.succ_ne_zero (by rwa [neg_smul, neg_eq_zero, ← Nat.cast_succ] at hx)
  refine hu m _ ?_
  induction m with
  | zero =>
    rw [hc, hLE, map_smul, hJ, smul_zero, sub_zero]
    simp only [Nat.cast_zero, zero_add]
    rw [hE, map_smul, hLv, smul_zero]
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℤ) + 1 = m + 2 := by push_cast; ring
    rw [hc, hLE, map_smul, hJ, smul_zero, sub_zero, e, hu m _ ih, map_zero]

/-- `J₀ e_j v = q e_j v` if `J₀ v = q v`. -/
theorem modeJ_zero_yangianE (h0 : modeJ ε₁ ε₂ ψ M 0 v = q • v) (ht : yangianT ε₁ ε₂ ψ M v = τ • v) (j : ℕ) :
    modeJ ε₁ ε₂ ψ M 0 (yangianE ε₁ ε₂ ψ M j v) = q • yangianE ε₁ ε₂ ψ M j v := by
  have hc := currentModes ε₁ ε₂ ψ M
  have h1 : ∀ x : M, yangianT ε₁ ε₂ ψ M (modeJ ε₁ ε₂ ψ M 0 x) = modeJ ε₁ ε₂ ψ M 0 (yangianT ε₁ ε₂ ψ M x) :=
    fun x => by
      have e := LinearMap.congr_fun (hc.hamiltonian_lie_J 0) x
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at e
      refine sub_eq_zero.mp (e.trans ?_)
      simp
  induction j with
  | zero =>
    have e := LinearMap.congr_fun (hc.JJ 0 (-1)) v
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_smul,
      ite_eq_right (by norm_num), LinearMap.zero_apply, sub_eq_zero] at e
    exact e
  | succ j ih => rw [yangianE_succ_apply ht, map_sub, map_smul, ← h1, ih, map_smul, smul_sub, smul_comm τ q]

/-- `L₀ e_j v = (h + 1) e_j v` if `L₀ v = h v`. -/
theorem modeL_zero_yangianE (hL : modeL ε₁ ε₂ ψ M 0 v = h • v) (ht : yangianT ε₁ ε₂ ψ M v = τ • v) (j : ℕ) :
    modeL ε₁ ε₂ ψ M 0 (yangianE ε₁ ε₂ ψ M j v) = (h + 1) • yangianE ε₁ ε₂ ψ M j v := by
  have hc := currentModes ε₁ ε₂ ψ M
  have h1 : ∀ x : M, yangianT ε₁ ε₂ ψ M (modeL ε₁ ε₂ ψ M 0 x) = modeL ε₁ ε₂ ψ M 0 (yangianT ε₁ ε₂ ψ M x) :=
    fun x => by
      have e := LinearMap.congr_fun hc.hamiltonian_lie_L_zero x
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at e
      exact sub_eq_zero.mp e
  induction j with
  | zero =>
    have e := LinearMap.congr_fun (hc.LJ 0 (-1)) v
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hL, map_smul, zero_add,
      LinearMap.smul_apply, Int.cast_neg, Int.cast_one, neg_neg, one_smul] at e
    change modeL ε₁ ε₂ ψ M 0 (modeJ ε₁ ε₂ ψ M (-1) v) = (h + 1) • modeJ ε₁ ε₂ ψ M (-1) v
    rw [sub_eq_iff_eq_add.mp e, add_smul, one_smul, add_comm]
  | succ j ih => rw [yangianE_succ_apply ht, map_sub, map_smul, ← h1, ih, map_smul, smul_sub, smul_comm τ]

end LevelOne

section TensorHighest

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M] [VertexModule R (W1Inf R ε₁ ε₂ χ) N]
  {v : M} {w : N} {τ τ' q q' h' : R} {p p' : ℕ → R}

attribute [local instance] tensorModule

/-- The eigenvalue of `t` on `v ⊗ w`. -/
def tensorEigenvalue (ε₁ ε₂ ψ χ τ τ' q q' h' : R) : R :=
  τ + τ' - sigma₃ ε₁ ε₂ * ψ * h' + ratInv R 6 * sigma₃ ε₁ ε₂ * (q * q') +
    ratInv R 6 * sigma₃ ε₁ ε₂ ^ 2 * ψ * (2 * ψ + χ) * q' - ratInv R 6 * sigma₃ ε₁ ε₂ ^ 2 * χ * (2 * ψ + χ) * q

variable (hJ : ∀ m : ℕ, modeJ ε₁ ε₂ ψ M (m + 1) v = 0) (h0 : modeJ ε₁ ε₂ ψ M 0 v = q • v)
  (ht : yangianT ε₁ ε₂ ψ M v = τ • v) (hp : ∀ n, yangianPsi ε₁ ε₂ ψ M n v = p n • v)
  (hJ' : ∀ m : ℕ, modeJ ε₁ ε₂ χ N (m + 1) w = 0) (h0' : modeJ ε₁ ε₂ χ N 0 w = q' • w)
  (ht' : yangianT ε₁ ε₂ χ N w = τ' • w) (hL' : modeL ε₁ ε₂ χ N 0 w = h' • w)
  (hp' : ∀ n, yangianPsi ε₁ ε₂ χ N n w = p' n • w)

include hJ h0 ht hJ' h0' ht' hL' in
/-- `v ⊗ w` is an eigenvector of `t`. -/
theorem yangianT_tmul_highest : yangianT ε₁ ε₂ (ψ + χ) (M ⊗[R] N) (v ⊗ₜ w) =
    tensorEigenvalue ε₁ ε₂ ψ χ τ τ' q q' h' • (v ⊗ₜ[R] w) := by
  rw [yangianT_tmul ε₁ ε₂ ψ χ v w (K := 0) (fun m _ => hJ m) (fun m _ => hJ' m), ht, ht', hL', h0, h0',
    Finset.range_zero, Finset.sum_empty, tensorEigenvalue]
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  module

include hJ h0 ht hp hJ' h0' ht' hL' in
/-- `(t - θ)(e_j v ⊗ w) = e_{j+1} v ⊗ w + σ₃ p_j v ⊗ e₀ w`, where `θ` is the eigenvalue of `t` on `v ⊗ w`. -/
theorem yangianT_tmul_left (j : ℕ) : yangianT ε₁ ε₂ (ψ + χ) (M ⊗[R] N) (yangianE ε₁ ε₂ ψ M j v ⊗ₜ w) =
    tensorEigenvalue ε₁ ε₂ ψ χ τ τ' q q' h' • (yangianE ε₁ ε₂ ψ M j v ⊗ₜ[R] w) +
      yangianE ε₁ ε₂ ψ M (j + 1) v ⊗ₜ[R] w + (sigma₃ ε₁ ε₂ * p j) • (v ⊗ₜ[R] yangianE ε₁ ε₂ χ N 0 w) := by
  have h1 : modeJ ε₁ ε₂ ψ M 1 v = 0 := by simpa using hJ 0
  have e1 : modeJ ε₁ ε₂ ψ M (((0 : ℕ) : ℤ) + 1) (yangianE ε₁ ε₂ ψ M j v) = p j • v := by
    rw [← hp, yangianPsi_apply_eq h1, Nat.cast_zero, zero_add]
  have e2 : modeJ ε₁ ε₂ χ N (-(((0 : ℕ) : ℤ) + 1)) w = yangianE ε₁ ε₂ χ N 0 w := by
    rw [Nat.cast_zero, zero_add]; rfl
  have e3 : yangianT ε₁ ε₂ ψ M (yangianE ε₁ ε₂ ψ M j v) = yangianE ε₁ ε₂ ψ M (j + 1) v +
      τ • yangianE ε₁ ε₂ ψ M j v := by rw [yangianE_succ_apply ht, sub_add_cancel]
  rw [yangianT_tmul ε₁ ε₂ ψ χ _ w (K := 1) (fun m hm => ?_) (fun m _ => hJ' m), ht', hL', modeJ_zero_yangianE h0 ht,
    h0', Finset.sum_range_one, e1, e2, e3, tensorEigenvalue]
  · simp only [TensorProduct.add_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', Nat.cast_zero, zero_add,
      one_smul]
    module
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have e : ((k + 1 : ℕ) : ℤ) + 1 = k + 2 := by push_cast; ring
    rw [e, modeJ_yangianE hJ ht hp]

include hJ h0 ht hJ' h0' ht' hL' hp' in
/-- `(t - θ)(v ⊗ e_j w) = v ⊗ (e_{j+1} w - σ₃ψ e_j w)`, where `θ` is the eigenvalue of `t` on `v ⊗ w`. -/
theorem yangianT_tmul_right (j : ℕ) : yangianT ε₁ ε₂ (ψ + χ) (M ⊗[R] N) (v ⊗ₜ yangianE ε₁ ε₂ χ N j w) =
    tensorEigenvalue ε₁ ε₂ ψ χ τ τ' q q' h' • (v ⊗ₜ[R] yangianE ε₁ ε₂ χ N j w) +
      v ⊗ₜ[R] yangianE ε₁ ε₂ χ N (j + 1) w - (sigma₃ ε₁ ε₂ * ψ) • (v ⊗ₜ[R] yangianE ε₁ ε₂ χ N j w) := by
  have e1 : modeJ ε₁ ε₂ ψ M (((0 : ℕ) : ℤ) + 1) v = 0 := hJ 0
  have e3 : yangianT ε₁ ε₂ χ N (yangianE ε₁ ε₂ χ N j w) = yangianE ε₁ ε₂ χ N (j + 1) w +
      τ' • yangianE ε₁ ε₂ χ N j w := by rw [yangianE_succ_apply ht', sub_add_cancel]
  rw [yangianT_tmul ε₁ ε₂ ψ χ v _ (K := 1) (fun m _ => hJ m) (fun m hm => ?_), ht, modeL_zero_yangianE hL' ht',
    modeJ_zero_yangianE h0' ht', h0, Finset.sum_range_one, e1, e3, tensorEigenvalue]
  · simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.zero_tmul,
      smul_zero]
    module
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have e : ((k + 1 : ℕ) : ℤ) + 1 = k + 2 := by push_cast; ring
    rw [e, modeJ_yangianE hJ' ht' hp']

include hJ h0 ht hJ' h0' ht' hL' hp' in
/-- `(t - θ)(v ⊗ g_j) = v ⊗ g_{j+1}` for the binomial transform `g` of `e_j w`, where `t (v ⊗ w) = θ (v ⊗ w)`. -/
theorem yangianT_tmul_shift (j : ℕ) : yangianT ε₁ ε₂ (ψ + χ) (M ⊗[R] N)
      (v ⊗ₜ GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (fun k => yangianE ε₁ ε₂ χ N k w) j) =
    tensorEigenvalue ε₁ ε₂ ψ χ τ τ' q q' h' •
        (v ⊗ₜ[R] GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (fun k => yangianE ε₁ ε₂ χ N k w) j) +
      v ⊗ₜ[R] GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (fun k => yangianE ε₁ ε₂ χ N k w) (j + 1) := by
  rw [GeneratingFunctions.shiftSeq_succ]
  unfold GeneratingFunctions.shiftSeq
  simp only [TensorProduct.tmul_add, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_sum, map_smul,
    yangianT_tmul_right hJ h0 ht hJ' h0' ht' hL' hp', Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by module

include hJ h0 ht hp hJ' h0' ht' hL' hp' in
/-- **The vectors `e_j (v ⊗ w)`** of the tensor product of two highest weight vectors:
`e_j v ⊗ w + v ⊗ g_j + σ₃ ∑_{i < j} p_i v ⊗ g_{j-1-i}`, where `g_j = ∑ₖ C(j,k) (-σ₃ψ)^{j-k} e_k w`. -/
theorem yangianE_tmul (j : ℕ) : yangianE ε₁ ε₂ (ψ + χ) (M ⊗[R] N) j (v ⊗ₜ w) =
    yangianE ε₁ ε₂ ψ M j v ⊗ₜ w +
      v ⊗ₜ GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (fun k => yangianE ε₁ ε₂ χ N k w) j +
      sigma₃ ε₁ ε₂ • ∑ i ∈ range j, p i •
        (v ⊗ₜ[R] GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (fun k => yangianE ε₁ ε₂ χ N k w) (j - 1 - i)) := by
  have hT := yangianT_tmul_highest hJ h0 ht hJ' h0' ht' hL'
  refine GeneratingFunctions.eq_of_recursion (T := yangianT ε₁ ε₂ (ψ + χ) (M ⊗[R] N))
    (θ := tensorEigenvalue ε₁ ε₂ ψ χ τ τ' q q' h')
    (A := fun j => yangianE ε₁ ε₂ ψ M j v ⊗ₜ[R] w)
    (G := fun j => v ⊗ₜ[R] GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (fun k => yangianE ε₁ ε₂ χ N k w) j)
    (E := fun j => yangianE ε₁ ε₂ (ψ + χ) (M ⊗[R] N) j (v ⊗ₜ[R] w)) (fun j => ?_)
    (yangianT_tmul_shift hJ h0 ht hJ' h0' ht' hL' hp') ?_ (yangianE_succ_apply hT) j
  · simp only [GeneratingFunctions.shiftSeq_zero]
    exact yangianT_tmul_left hJ h0 ht hp hJ' h0' ht' hL' j
  · simp only [GeneratingFunctions.shiftSeq_zero]
    exact modeJ_tmul ε₁ ε₂ ψ χ v w (-1)

include hJ h0 ht hp hJ' h0' ht' hL' hp' in
/-- **The eigenvalues of `ψ_n` on the tensor product of two highest weight vectors.** -/
theorem yangianPsi_tmul (n : ℕ) : yangianPsi ε₁ ε₂ (ψ + χ) (M ⊗[R] N) n (v ⊗ₜ w) =
    GeneratingFunctions.mulSeq (sigma₃ ε₁ ε₂) p (GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) p') n •
      (v ⊗ₜ[R] w) := by
  have h1 : modeJ ε₁ ε₂ ψ M 1 v = 0 := by simpa using hJ 0
  have h1' : modeJ ε₁ ε₂ χ N 1 w = 0 := by simpa using hJ' 0
  have h2 : modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) 1 (v ⊗ₜ w) = 0 := by
    rw [modeJ_tmul, h1, h1', TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have hg : ∀ j, modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) 1
      (v ⊗ₜ GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) (fun k => yangianE ε₁ ε₂ χ N k w) j) =
      GeneratingFunctions.shiftSeq (-(sigma₃ ε₁ ε₂ * ψ)) p' j • (v ⊗ₜ[R] w) := fun j => by
    rw [modeJ_tmul, h1, TensorProduct.zero_tmul, zero_add]
    unfold GeneratingFunctions.shiftSeq
    simp only [map_sum, map_smul, ← yangianPsi_apply_eq h1', hp', TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      Finset.sum_smul, smul_smul, smul_eq_mul]
  rw [yangianPsi_apply_eq h2, yangianE_tmul hJ h0 ht hp hJ' h0' ht' hL' hp', map_add, map_add, map_smul, map_sum, hg,
    modeJ_tmul, h1', TensorProduct.tmul_zero, add_zero, ← yangianPsi_apply_eq h1, hp, ← TensorProduct.smul_tmul']
  simp only [map_smul, hg, smul_smul]
  rw [← Finset.sum_smul, smul_smul, ← add_smul, ← add_smul, GeneratingFunctions.mulSeq]

end TensorHighest

end W1Infinity.W1Inf
