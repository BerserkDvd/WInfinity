module

public import W1Infinity.Boxes.LevelChange
public import W1Infinity.Yangian.TensorAction

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The tensor product with a vacuum module of variable level

Let `K` be a field that contains `ℚ`, and let `M` be a module of `W_{1+∞}` of level `ψ` on which the zero mode `J₀`
acts by a number. For every `χ` let `W(χ)` be the algebra `W_{1+∞}` of level `χ`, as a module over itself, with the
vacuum `|0⟩`. The module `M ⊗ W(χ)` has the level `ψ + χ`.

* `exists_tensor_levelIso`: **the action of the operators `e_j` on `M ⊗ W(χ)` does not depend on `χ`.** For all levels
  `χ` and `χ'` there is a linear isomorphism `M ⊗ W(χ) ≅ M ⊗ W(χ')` that commutes with all `e_j` and maps `x ⊗ |0⟩` to
  `x ⊗ |0⟩`, for all `x ∈ M`. The operators `f_j` are not the same.
* `lTensor_yangianE`: more generally, let `N` and `N'` be modules of the levels `χ` and `χ'` on which `J₀` is zero,
  and let `θ : N → N'` be a linear map that commutes with `t`, `L₀` and `J₋₁, J₋₂, …`. Then `1 ⊗ θ` commutes with all
  `e_j`.

*Proof.* The operator `t` on a tensor product is given by an explicit formula (`yangianT_tmul`). The operators on the
second factor that occur there are `t`, `L₀`, `J₀`, which is zero, and the `J₋ₘ` with `m ≥ 1`. So `1 ⊗ θ` commutes
with `t` up to a number. It commutes with `e₀ = J₋₁`, and `e_{j+1} = [t, e_j]`. This proves the second statement. For
the first one let `θ` be the isomorphism `W(χ) ≅ W(χ')` that commutes with `t` and the `e_j` (`exists_levelIso`). It
preserves the conformal weight, so it commutes with `L₀`. It commutes with `J₋₁ = e₀`, and with the other `J₋ₘ`
because `[e₁, J₋ₘ] = m J₋ₘ₋₁`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Two modules in the second factor -/

section LTensor

attribute [local instance] tensorModule

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ χ χ' : R} {M N N' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]
  [VertexModule R (W1Inf R ε₁ ε₂ χ) N] [VertexModule R (W1Inf R ε₁ ε₂ χ') N'] {q : R}
  (h0 : modeJ ε₁ ε₂ ψ M 0 = q • 1) (hJ0 : modeJ ε₁ ε₂ χ N 0 = 0) (hJ0' : modeJ ε₁ ε₂ χ' N' 0 = 0) {θ : N →ₗ[R] N'}
  (hT : ∀ z, θ (yangianT ε₁ ε₂ χ N z) = yangianT ε₁ ε₂ χ' N' (θ z))
  (hL : ∀ z, θ (modeL ε₁ ε₂ χ N 0 z) = modeL ε₁ ε₂ χ' N' 0 (θ z))
  (hJ : ∀ (m : ℕ) z, θ (modeJ ε₁ ε₂ χ N (-((m : ℤ) + 1)) z) = modeJ ε₁ ε₂ χ' N' (-((m : ℤ) + 1)) (θ z))

include h0 hJ0 hJ0' hT hL hJ

/-- Let `N` and `N'` be modules of the levels `χ` and `χ'` on which `J₀` is zero, and let `θ : N → N'` commute with `t`,
`L₀` and the `J₋ₘ`, `m ≥ 1`. If `J₀` acts on `M` by a number, then `1 ⊗ θ : M ⊗ N → M ⊗ N'` commutes with `t` up to a
number. -/
theorem lTensor_yangianT : ∃ s : R, ∀ u : M ⊗[R] N, θ.lTensor M (yangianT ε₁ ε₂ (ψ + χ) (M ⊗[R] N) u) =
    yangianT ε₁ ε₂ (ψ + χ') (M ⊗[R] N') (θ.lTensor M u) + s • θ.lTensor M u := by
  refine ⟨ratInv R 6 * sigma₃ ε₁ ε₂ ^ 2 * χ' * (2 * ψ + χ') * q - ratInv R 6 * sigma₃ ε₁ ε₂ ^ 2 * χ * (2 * ψ + χ) * q,
    fun u => ?_⟩
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => simp only [map_add, hu, hu']; module
  | tmul x z =>
    obtain ⟨a, ha⟩ := smooth_modeJ ε₁ ε₂ ψ M x
    obtain ⟨b, hb⟩ := smooth_modeJ ε₁ ε₂ χ N z
    obtain ⟨b', hb'⟩ := smooth_modeJ ε₁ ε₂ χ' N' (θ z)
    rw [yangianT_tmul ε₁ ε₂ ψ χ x z (K := max a (max b b')) (fun m hm => ha _ (by omega)) (fun m hm => hb _ (by omega)),
      LinearMap.lTensor_tmul, yangianT_tmul ε₁ ε₂ ψ χ' x (θ z) (K := max a (max b b')) (fun m hm => ha _ (by omega))
        (fun m hm => hb' _ (by omega)), h0, hJ0, hJ0']
    simp only [map_add, map_sub, map_smul, map_sum, LinearMap.lTensor_tmul, hT, hL, hJ, LinearMap.zero_apply, map_zero,
      TensorProduct.tmul_zero, smul_zero, LinearMap.smul_apply, one_apply_eq_self, ← TensorProduct.smul_tmul']
    module

/-- **The operators `e_j` on `M ⊗ N`.** Let `N` and `N'` be modules of the levels `χ` and `χ'` on which `J₀` is zero,
and let `θ : N → N'` commute with `t`, `L₀` and the `J₋ₘ`, `m ≥ 1`. If `J₀` acts on `M` by a number, then
`1 ⊗ θ : M ⊗ N → M ⊗ N'` commutes with all `e_j`. -/
theorem lTensor_yangianE (j : ℕ) (u : M ⊗[R] N) : θ.lTensor M (yangianE ε₁ ε₂ (ψ + χ) (M ⊗[R] N) j u) =
    yangianE ε₁ ε₂ (ψ + χ') (M ⊗[R] N') j (θ.lTensor M u) := by
  obtain ⟨s, hs⟩ := lTensor_yangianT h0 hJ0 hJ0' hT hL hJ
  induction j generalizing u with
  | zero =>
    induction u using TensorProduct.inductionOn with
    | add u u' hu hu' => simp only [map_add, hu, hu']
    | tmul x z =>
      change θ.lTensor M (modeJ ε₁ ε₂ (ψ + χ) (M ⊗[R] N) (-1) (x ⊗ₜ z)) = modeJ ε₁ ε₂ (ψ + χ') (M ⊗[R] N') (-1) _
      have h := hJ 0 z
      rw [Nat.cast_zero, zero_add] at h
      rw [modeJ_tmul, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, modeJ_tmul, h]
  | succ j ih =>
    -- `e_{j+1} = [t, e_j]`
    change θ.lTensor M (⁅yangianT ε₁ ε₂ (ψ + χ) (M ⊗[R] N), yangianE ε₁ ε₂ (ψ + χ) (M ⊗[R] N) j⁆ u) =
      ⁅yangianT ε₁ ε₂ (ψ + χ') (M ⊗[R] N'), yangianE ε₁ ε₂ (ψ + χ') (M ⊗[R] N') j⁆ (θ.lTensor M u)
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hs, ih, map_add, map_smul]
    abel

end LTensor

/-! ### The vacuum modules -/

attribute [local instance] VertexModule.adjoint tensorModule

variable {K : Type*} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ : K} {M : Type*} [AddCommGroup M] [Module K M]
  [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] {q : K}

/-- **The tensor products with vacuum modules of different levels.** Let `M` be a module of level `ψ` on which `J₀`
acts by a number. For all levels `χ` and `χ'` there is a linear isomorphism `M ⊗ W(χ) ≅ M ⊗ W(χ')` that commutes with
the `e_j` and maps `x ⊗ |0⟩` to `x ⊗ |0⟩` for all `x ∈ M`. -/
theorem exists_tensor_levelIso (h0 : modeJ ε₁ ε₂ ψ M 0 = q • 1) (χ χ' : K) :
    ∃ g : M ⊗[K] W1Inf K ε₁ ε₂ χ ≃ₗ[K] M ⊗[K] W1Inf K ε₁ ε₂ χ',
      (∀ x : M, g (x ⊗ₜ vac (𝕜 := K)) = x ⊗ₜ vac (𝕜 := K)) ∧
      ∀ j u, g (yangianE ε₁ ε₂ (ψ + χ) _ j u) = yangianE ε₁ ε₂ (ψ + χ') _ j (g u) := by
  have _ : CharZero K := algebraRat.charZero K
  obtain ⟨θ, hθ, hT, hE, hw⟩ := exists_levelIso ε₁ ε₂ χ χ'
  -- the isomorphism `θ` preserves the conformal weight
  have hL : ∀ z, θ (modeL ε₁ ε₂ χ _ 0 z) = modeL ε₁ ε₂ χ' _ 0 (θ z) := fun z => by
    induction z using homogeneous_induction with
    | h0 => rw [map_zero, map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | hhom d x hx =>
      have h1 : modeL ε₁ ε₂ χ _ 0 x = (d : K) • x := stress_one ε₁ ε₂ χ hx
      have h2 : modeL ε₁ ε₂ χ' _ 0 (θ x) = (d : K) • θ x := stress_one ε₁ ε₂ χ' ((hw d x).mp hx)
      rw [h1, h2, map_smul]
  have hJ : ∀ (m : ℕ) z, θ (modeJ ε₁ ε₂ χ _ (-((m : ℤ) + 1)) z) = modeJ ε₁ ε₂ χ' _ (-((m : ℤ) + 1)) (θ z) := fun m => by
    induction m with
    | zero =>
      intro z
      rw [Nat.cast_zero, zero_add]
      exact hE 0 z
    | succ m ih =>
      intro z
      -- `(m + 1) J₋ₘ₋₂ = [e₁, J₋ₘ₋₁]`
      have key : ∀ (κ : K) (y : W1Inf K ε₁ ε₂ κ), ((m : K) + 1) • modeJ ε₁ ε₂ κ _ (-(((m + 1 : ℕ) : ℤ) + 1)) y =
          yangianE ε₁ ε₂ κ _ 1 (modeJ ε₁ ε₂ κ _ (-((m : ℤ) + 1)) y) -
            modeJ ε₁ ε₂ κ _ (-((m : ℤ) + 1)) (yangianE ε₁ ε₂ κ _ 1 y) := fun κ y => by
        have h := LinearMap.congr_fun ((currentModes ε₁ ε₂ κ (W1Inf K ε₁ ε₂ κ)).LJ (-1) (-((m : ℤ) + 1))) y
        rw [← yangianE_one, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          LinearMap.smul_apply, show (-1 : ℤ) + -((m : ℤ) + 1) = -(((m + 1 : ℕ) : ℤ) + 1) by push_cast; ring] at h
        rw [h]
        congr 1
        push_cast
        ring
      refine smul_right_injective _ (Nat.cast_add_one_ne_zero m : (m : K) + 1 ≠ 0) ?_
      beta_reduce
      rw [← map_smul, key, key, map_sub, hE, ih, ih, hE]
  have hJ0 : ∀ κ : K, modeJ ε₁ ε₂ κ (W1Inf K ε₁ ε₂ κ) 0 = 0 := fun κ => LinearMap.ext fun z => current_zero ε₁ ε₂ κ z
  refine ⟨TensorProduct.congr (LinearEquiv.refl K M) θ, fun x => ?_, fun j u => ?_⟩
  · rw [TensorProduct.congr_tmul, hθ, LinearEquiv.refl_apply]
  · exact lTensor_yangianE h0 (hJ0 χ) (hJ0 χ') (θ := θ.toLinearMap) hT hL hJ j u

end W1Infinity.W1Inf
