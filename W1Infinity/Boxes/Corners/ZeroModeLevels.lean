module

public import W1Infinity.Boxes.Corners.VacuumBasis
public import W1Infinity.Yangian.HighestWeight.RationalModules
public import W1Infinity.Yangian.Level.ZeroModes

import Mathlib.Tactic.LinearCombination
import W1Infinity.Yangian.HighestWeight.Existence

/-!
# Zero modes of box states at different levels

Let `v` be a highest weight vector of level `ψ` in a module `M`, and let `ψ_v(u)` be its function. Let `W(χ)` be the
vacuum module of level `χ`, that is the algebra `W_{1+∞}` of this level as a module over itself. In the tensor product
`M ⊗ W(χ)` the vector `v ⊗ |0⟩` is a highest weight vector of level `ψ + χ`. For `y ∈ W(χ)` let `⟨y⟩` be the coefficient
of the vacuum in `y` (`vacCoeff`). For `x ∈ W(ψ + χ)` let `Δx = ∑ a ⊗ b ∈ W(ψ) ⊗ W(χ)` be the coproduct, and let
`levelChange x = ∑ ⟨b⟩a`.

* `zeroMode_tensor_vacuum`: the zero mode of a state `x` of level `ψ + χ` acts on `v ⊗ |0⟩` by the same number as the
  zero mode of the state `levelChange x` of level `ψ` acts on `v`.
* `psi_tensor_vacuum`: the function of `v ⊗ |0⟩` is `ψ_v(u) (u + σ₃(ψ + χ))/(u + σ₃ψ)`.
* `zeroMode_boxState_eq`: **the level does not matter.** Let `ε₁`, `ε₂` be linearly independent over `ℚ`. The number by
  which the zero mode of the state of a plane partition `π` acts on `v` depends only on `π` and on the function
  `ψ_v(u)/(u + σ₃ψ)`.

*Proof.* The algebra acts on `M ⊗ W(χ)` through `Δ`. So the zero mode of a state `x` of weight `d` maps `v ⊗ |0⟩` to the
sum of the vectors `a₍ₘ₎v ⊗ b₍ₙ₎|0⟩` with `m + n = d - 2`. Apply the map `w ⊗ y ↦ ⟨y⟩w` from `M ⊗ W(χ)` to `M`
(`projectModule`). The vector `b₍ₙ₎|0⟩` is equal to `b` for `n = -1`, and for `n ≠ -1` its coefficient of the vacuum is
zero. What remains is `∑ ⟨b⟩a₍d₋₁₎v`, and this is the zero mode of `levelChange x` applied to `v`
(`projectModule_tensor_act`).

The second statement follows from the function `(u + σ₃χ)/u` of the vacuum and from the formula
`ψ_{M ⊗ N}(u) = ψ_M(u) ψ_N(u + σ₃ψ)` for a module `M` of level `ψ`.

Now let `v` and `v'` have the levels `ψ` and `ψ'`, and let `ψ_v(u)/(u + σ₃ψ) = ψ_{v'}(u)/(u + σ₃ψ')`. Put `χ = ψ - ψ'`.
By the second statement `v' ⊗ |0⟩` has the function of `v`, and therefore the same weights. The change of the level maps
the state of `π` to the state of `π` (`map_boxState`). So the third statement follows from the first one.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools GeneratingFunctions VertexSuperAlgebra
open PowerSeries (C X)
open scoped TensorProduct

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {ε₁ ε₂ ψ χ : K}

section Project

/-- The map from `M ⊗ W(χ)` to `M` that sends `x ⊗ y` to `⟨y⟩x`, where `⟨y⟩` is the coefficient of the vacuum in `y`.
For `M = W(ψ)` it is `projectLeft`. -/
def projectModule (ε₁ ε₂ χ : K) (M : Type u) [AddCommGroup M] [Module K M] : M ⊗[K] W1Inf K ε₁ ε₂ χ →ₗ[K] M :=
  (TensorProduct.rid K _).toLinearMap ∘ₗ LinearMap.lTensor _ (vacCoeff K ε₁ ε₂ χ)

variable {M : Type u} [AddCommGroup M] [Module K M]

/-- The value of `projectModule` on `x ⊗ y` is `⟨y⟩x`. -/
theorem projectModule_tmul (x : M) (y : W1Inf K ε₁ ε₂ χ) :
    projectModule ε₁ ε₂ χ M (x ⊗ₜ y) = vacCoeff K ε₁ ε₂ χ y • x := rfl

attribute [local instance] VertexModule.adjoint

/-- For `z = ∑ a ⊗ b` in `W(ψ) ⊗ W(χ)` the image of `z₍ₙ₎(x ⊗ |0⟩)` under `projectModule` is `∑ ⟨b⟩a₍ₙ₎x`. -/
theorem projectModule_tensor_act [VertexModule K (W1Inf K ε₁ ε₂ ψ) M] (n : ℤ)
    (z : W1Inf K ε₁ ε₂ ψ ⊗[K] W1Inf K ε₁ ε₂ χ) (x : M) :
    projectModule ε₁ ε₂ χ M ((VertexModule.tensor : VertexModule K (W1Inf K ε₁ ε₂ ψ ⊗[K] W1Inf K ε₁ ε₂ χ)
      (M ⊗[K] W1Inf K ε₁ ε₂ χ)).act n z (x ⊗ₜ vac (𝕜 := K))) =
      VertexModule.act (R := K) n (projectLeft ε₁ ε₂ ψ χ z) x := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, LinearMap.add_apply, map_add, hz, hz', map_add, map_add, LinearMap.add_apply]
  | tmul a b =>
    obtain ⟨N, hN⟩ := VertexModule.truncation (R := K) a x
    -- only the term with `b₍₋₁₎|0⟩ = b` contributes
    have h0 : ∀ j : ℤ, j ≠ -1 → vacCoeff K ε₁ ε₂ χ (prod (𝕜 := K) j b (vac (𝕜 := K))) = 0 := fun j hj => by
      rcases lt_or_ge j 0 with h | h
      · induction b using homogeneous_induction with
        | h0 => simp
        | hadd b b' hb hb' => rw [map_add, LinearMap.add_apply, map_add, hb, hb', add_zero]
        | hhom d b hb => exact vacCoeff_of_wt (by omega) (prod_mem_wt hb vac_mem_wt j)
      · rw [prod_vac_nonneg _ _ h, map_zero]
    rw [VertexModule.tensor_act_tmul (A := n) (B := max N n) n a b x _
      (fun i hi => prod_vac_nonneg _ _ (by omega)) (fun i hi => hN i (by omega)), map_sum,
      Finset.sum_eq_single n (fun i _ hi => ?_) fun h => absurd (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩) h]
    · rw [projectModule_tmul, projectLeft_tmul, map_smul, LinearMap.smul_apply, sub_self, zero_sub]
      congr 2
      exact prod_vac_neg_one b
    · exact (congrArg (· • _) (h0 _ (by omega))).trans (zero_smul K _)

/-- **Zero modes at different levels.** Let `v` be a highest weight vector of level `ψ`. The eigenvalue of the zero mode
of a state `x` of level `ψ + χ` on the highest weight vector `v ⊗ |0⟩` is the eigenvalue of the zero mode of the state
`levelChange x` of level `ψ` on `v`. -/
theorem zeroMode_tensor_vacuum (P : PointedModule ε₁ ε₂ ψ) (χ : K) (x : W1Inf K ε₁ ε₂ (ψ + χ)) :
    zeroMode ε₁ ε₂ (ψ + χ) (P.tensor (PointedModule.vacuum ε₁ ε₂ χ)).weights x =
      zeroMode ε₁ ε₂ ψ P.weights (levelChange ε₁ ε₂ ψ χ x) := by
  induction x using homogeneous_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hhom d x hx =>
    have hx' : levelChange ε₁ ε₂ ψ χ x ∈ wt K ε₁ ε₂ ψ d := by
      rw [← raised_vac, ← levelChange_vac ε₁ ε₂ ψ χ, ← Yangian.map_raised (levelChange_yangianE ε₁ ε₂ ψ χ), raised_vac]
      exact Submodule.mem_map_of_mem hx
    -- apply the projection to the equation `x₀(v ⊗ |0⟩) = c (v ⊗ |0⟩)`
    have h := congrArg (projectModule ε₁ ε₂ χ P.carrier)
      ((P.tensor (PointedModule.vacuum ε₁ ε₂ χ)).isHighestWeight.act_eq_zeroMode_smul hx)
    refine (zeroMode_eq_of_act P.isHighestWeight P.vector_ne_zero hx' ?_).symm
    refine (projectModule_tensor_act (d - 1) (coprod ε₁ ε₂ ψ χ x) P.vector).symm.trans (h.trans ?_)
    refine (map_smul (projectModule ε₁ ε₂ χ P.carrier) _ (P.vector ⊗ₜ vac (𝕜 := K))).trans ?_
    rw [projectModule_tmul, vacCoeff_vac, one_smul]

end Project

/-- **The function of `P ⊗ W(χ)`** is `ψ_P(u) (u + σ₃(ψ + χ))/(u + σ₃ψ)`, where `ψ` is the level of `P`. The equation is
multiplied by the denominator and written for power series in `u⁻¹`. -/
theorem psi_tensor_vacuum (P : PointedModule ε₁ ε₂ ψ) (χ : K) : (1 + C (sigma₃ ε₁ ε₂ * ψ) * X) *
      psiSeries (sigma₃ ε₁ ε₂) (P.tensor (PointedModule.vacuum ε₁ ε₂ χ)).psi =
    (1 + C (sigma₃ ε₁ ε₂ * (ψ + χ)) * X) * psiSeries (sigma₃ ε₁ ε₂) P.psi := by
  -- the function of the vacuum module of level `χ`, with the argument `u + σ₃ψ`
  have h := (RationalModules.hasZerosPoles_ite (sigma₃ ε₁ ε₂) χ).shiftSeq (-(sigma₃ ε₁ ε₂ * ψ))
  simp only [RationalModules.HasZerosPoles, List.map_singleton, List.prod_singleton, zero_add, map_add, map_neg] at h
  rw [PointedModule.psi_tensor, GeneratingFunctions.series_mulSeq, funext (PointedModule.psi_vacuum (χ := χ)), mul_add,
    map_add]
  linear_combination psiSeries (sigma₃ ε₁ ε₂) P.psi * h

/-- **The values of zero modes on box states do not depend on the level.** Consider highest weight vectors of the levels
`ψ` and `ψ'` with the sequences of weights `ω` and `ω'`. Suppose that their functions become equal when they are divided
by `u + σ₃ψ` and `u + σ₃ψ'`. The hypothesis is this equation, multiplied by the denominators and written for power
series in `u⁻¹`. Then the zero modes of the state of a plane partition `π` at the two levels act on the two vectors by
the same number. -/
theorem zeroMode_boxState_eq (hε : LinearIndependent ℚ ![ε₁, ε₂]) {ψ ψ' : K} {ω ω' : ℕ → K}
    (h : (1 + C (sigma₃ ε₁ ε₂ * ψ') * X) * psiSeries (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ ω) =
      (1 + C (sigma₃ ε₁ ε₂ * ψ) * X) * psiSeries (sigma₃ ε₁ ε₂) (highestPsi ε₁ ε₂ ψ' ω')) (π : PlanePartition) :
    zeroMode ε₁ ε₂ ψ ω (boxState hε ψ π) = zeroMode ε₁ ε₂ ψ' ω' (boxState hε ψ' π) := by
  obtain ⟨χ, rfl⟩ : ∃ χ, ψ = ψ' + χ := ⟨ψ - ψ', (add_sub_cancel ψ' ψ).symm⟩
  obtain ⟨M, _, _, _, v, hv0, hv⟩ := exists_isHighestWeight_of_weights ε₁ ε₂ ψ' ω'
  let P : PointedModule ε₁ ε₂ ψ' := ⟨M, v, ω', hv0, hv⟩
  have h0 : (1 + C (sigma₃ ε₁ ε₂ * ψ') * X : PowerSeries K) ≠ 0 := fun h0 => by
    simpa using congrArg PowerSeries.constantCoeff h0
  -- the vector `v ⊗ |0⟩` has the weights `ω`
  obtain rfl : (P.tensor (PointedModule.vacuum ε₁ ε₂ χ)).weights = ω :=
    highestPsi_injective ε₁ ε₂ (ψ' + χ) (GeneratingFunctions.psiSeries_injective (sigma₃_ne_zero_of_independent hε)
      (mul_left_cancel₀ h0 ((psi_tensor_vacuum P χ).trans h.symm)))
  rw [zeroMode_tensor_vacuum, map_boxState hε (levelChange_vac ε₁ ε₂ ψ' χ) (levelChange_yangianE ε₁ ε₂ ψ' χ)]

end W1Infinity.W1Inf
