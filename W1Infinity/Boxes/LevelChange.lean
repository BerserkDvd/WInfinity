module

public import W1Infinity.Yangian.Levels
public import W1Infinity.Yangian.TensorAction

import Mathlib.Tactic.Ring

/-!
# The vacuum modules of different levels

The algebra `W_{1+∞}` of level `ψ`, here written `W(ψ)`, is a module of itself, the vacuum module. The affine Yangian
of `gl₁` acts on it by the operators `e_j`, `f_j`, `ψ_j`, with `e₀ = J₋₁` and `e_{j+1} = [t, e_j]`.

* `raised_vac`: the vectors `e_{j₁} ⋯ e_{jₙ} |0⟩` span the space of conformal weight `n`.
* `exists_levelIso`: for any two levels `ψ`, `ψ'` there is a linear isomorphism `W(ψ) ≅ W(ψ')` that commutes with `t`
  and all `e_j`, and preserves the vacuum and the conformal weight. So only the action of the `f_j` and `ψ_j` on the
  vacuum module depends on the level. There is no condition on the base ring or on the parameters.

The isomorphism is the change of the level `W(ψ + χ) → W(ψ)` (`levelChange`): the coproduct
`W(ψ + χ) → W(ψ) ⊗ W(χ)`, followed by the vacuum functional `ω` on the second factor. The coproduct is a homomorphism
of modules from the vacuum module of level `ψ + χ` to the tensor product of the vacuum modules of the levels `ψ` and
`χ` (`isHom_coprod`), and on this tensor product

`t (x ⊗ y) = t x ⊗ y + x ⊗ (t - σ₃ψ L₀) y + σ₃ ∑_{m ≥ 1} m J_m x ⊗ J₋ₘ y`

(`yangianT_tmul`, where `J₀ = 0`). The operators `t` and `L₀` preserve the conformal weight and annihilate the vacuum,
and `J₋ₘ` raises the weight. Hence `ω(t y) = ω(L₀ y) = ω(J₋ₘ y) = 0`, and the change of the level commutes with `t`. In
the same way it commutes with `J₋₁`, and therefore with all `e_j`.

By `raised_vac` a linear map on the vacuum module that commutes with the `e_j` is determined by the image of the vacuum
(`eq_of_yangianE`). The change of the level by `-χ` is a map `W(ψ) → W(ψ + χ)`. So its compositions with the change of
the level by `χ` are the identity, and both maps are bijective (`levelChange_bijective`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

attribute [local instance] VertexModule.adjoint

/-! ### The conformal weight and the operators of the affine Yangian -/

section Weight

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} {d : ℕ} {x : W1Inf R ε₁ ε₂ ψ}

/-- The operator `L₀ = T₍₁₎` multiplies the coefficient of a basis monomial by its weight. -/
theorem stress_one_coeff (x : W1Inf R ε₁ ε₂ ψ) (m : WMonomial) :
    (prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) x).coeff m = (wMonWeight m : R) * x.coeff m := by
  induction x using homogeneous_induction with
  | h0 => rw [map_zero]; exact (mul_zero _).symm
  | hadd x y hx hy => rw [map_add]; exact (congrArg₂ (· + ·) hx hy).trans (mul_add _ _ _).symm
  | hhom d x hx =>
    rw [stress_one ε₁ ε₂ ψ hx]
    change (d : R) * x.coeff m = _
    by_cases h : x.coeff m = 0
    · rw [h, mul_zero, mul_zero]
    · rw [Nat.cast_injective (R := ℤ) (hx m h)]

/-- A vector has the conformal weight `d` if and only if it is an eigenvector of `L₀` with the eigenvalue `d`. -/
theorem mem_wt_iff_stress_one : x ∈ wt R ε₁ ε₂ ψ d ↔ prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) x = (d : R) • x := by
  refine ⟨stress_one ε₁ ε₂ ψ, fun h m hm => ?_⟩
  have h1 : (wMonWeight m : R) * x.coeff m = d * x.coeff m :=
    (stress_one_coeff x m).symm.trans (congrArg (fun y => y.coeff m) h)
  have h2 : ((wMonWeight m : ℚ) - d) • x.coeff m = 0 := by
    rw [Algebra.smul_def, map_sub, map_natCast, map_natCast, sub_mul, h1, sub_self]
  exact_mod_cast sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hm)

/-- `J_n` lowers the conformal weight by `n`. -/
theorem modeJ_mem_wt (hx : x ∈ wt R ε₁ ε₂ ψ d) (n : ℤ) :
    modeJ ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) n x ∈ wt R ε₁ ε₂ ψ (d - n) := by
  have h := prod_mem_wt J_mem_wt hx n
  rwa [show 1 + d - n - 1 = d - n by ring] at h

/-- `t` preserves the conformal weight, because it commutes with `L₀`. -/
theorem yangianT_mem_wt (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    yangianT ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) x ∈ wt R ε₁ ε₂ ψ d := by
  have hL : modeL ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) 0 x = (d : R) • x := stress_one ε₁ ε₂ ψ hx
  have h := LinearMap.congr_fun (currentModes ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ)).hamiltonian_lie_L_zero x
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hL, map_smul] at h
  exact mem_wt_iff_stress_one.mpr (sub_eq_zero.mp h).symm

/-- `t` annihilates the vacuum. -/
theorem yangianT_vac : yangianT ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) (vac (𝕜 := R)) = 0 := by
  -- `6t = ψ₃ - 2σ₃ψ L₀`, and `ψ₃` and `L₀` annihilate the vacuum
  have h := (isHighestWeight_vac ε₁ ε₂ ψ).yangianPsi_apply 3
  have hL : modeL ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) 0 (vac (𝕜 := R)) = 0 := prod_vac_nonneg _ _ (by omega)
  rw [highestPsi_vac, ite_eq_right (by omega), zero_smul, yangianPsi_three, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, hL, smul_zero, add_zero] at h
  exact eq_zero_of_natCast_smul (R := R) (n := 6) (by omega) h

/-- The vacuum functional vanishes on the image of an operator that preserves the conformal weight and annihilates the
vacuum. -/
theorem vacCoeff_apply_eq_zero {A : Module.End R (W1Inf R ε₁ ε₂ ψ)}
    (hA : ∀ (d : ℕ), ∀ y ∈ wt R ε₁ ε₂ ψ d, A y ∈ wt R ε₁ ε₂ ψ d) (h0 : A (vac (𝕜 := R)) = 0) (y : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (A y) = 0 := by
  induction y using homogeneous_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hhom d y hy =>
    by_cases hd : d = 0
    · subst hd
      rw [eq_smul_vac hy, map_smul, h0, smul_zero, map_zero]
    · exact vacCoeff_of_wt (Nat.cast_ne_zero.mpr hd) (hA d y hy)

/-- `ω(t y) = 0` for the vacuum functional `ω`. -/
theorem vacCoeff_yangianT (y : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (yangianT ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) y) = 0 :=
  vacCoeff_apply_eq_zero (fun _ _ => yangianT_mem_wt) yangianT_vac y

/-- `ω(L₀ y) = 0` for the vacuum functional `ω`. -/
theorem vacCoeff_modeL_zero (y : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (modeL ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) 0 y) = 0 :=
  vacCoeff_apply_eq_zero (A := modeL ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) 0)
    (fun _ _ hy => (stress_one ε₁ ε₂ ψ hy).symm ▸ Submodule.smul_mem _ _ hy) (prod_vac_nonneg _ _ (by omega)) y

/-- `ω(J₋ₘ y) = 0` for the vacuum functional `ω` and `m ≥ 1`. -/
theorem vacCoeff_modeJ_neg (m : ℕ) (y : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (modeJ ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) (-((m : ℤ) + 1)) y) = 0 := by
  induction y using homogeneous_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hhom d y hy => exact vacCoeff_of_wt (by omega) (modeJ_mem_wt hy _)

end Weight

/-! ### The levels of the vacuum module -/

section Vacuum

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The vectors `e_{j₁} ⋯ e_{jₙ} |0⟩` span the vacuum module. -/
theorem iSup_raised_vac (ε₁ ε₂ ψ : R) :
    ⨆ n, Yangian.raised (yangianE ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ)) (vac (𝕜 := R)) n = ⊤ := by
  rw [← (isHighestWeight_vac ε₁ ε₂ ψ).generated_eq_iSup_raised]
  exact eq_top_iff.mpr fun x _ => Submodule.subset_span ⟨-1, x, prod_vac_neg_one x⟩

/-- The vectors of level `n` of the vacuum are the states of conformal weight `n`. -/
theorem raised_vac (ε₁ ε₂ ψ : R) (n : ℕ) :
    Yangian.raised (yangianE ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ)) (vac (𝕜 := R)) n = wt R ε₁ ε₂ ψ n := by
  have hL : modeL ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) 0 (vac (𝕜 := R)) = (0 : R) • vac (𝕜 := R) :=
    (prod_vac_nonneg _ _ (by omega)).trans (zero_smul _ _).symm
  have hle : ∀ n : ℕ, Yangian.raised (yangianE ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ)) (vac (𝕜 := R)) n ≤ wt R ε₁ ε₂ ψ n :=
    fun n x hx => mem_wt_iff_stress_one.mpr ((modeL_zero_of_mem_raised hL n x hx).trans (by rw [zero_add]))
  refine le_antisymm (hle n) fun x hx => ?_
  -- the projection to the weight `n` annihilates the other levels
  have hp : (⨆ m, Yangian.raised (yangianE ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ)) (vac (𝕜 := R)) m) ≤
      (Yangian.raised (yangianE ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ)) (vac (𝕜 := R)) n).comap (wtProj n) :=
    iSup_le fun m w hw => by
      rw [Submodule.mem_comap]
      by_cases hmn : m = n
      · subst hmn
        rwa [wtProj_of_mem (hle _ hw)]
      · rw [wtProj_of_mem_ne (by exact_mod_cast Ne.symm hmn) (hle _ hw)]
        exact zero_mem _
  have h := hp (iSup_raised_vac ε₁ ε₂ ψ ▸ Submodule.mem_top : x ∈ _)
  rwa [Submodule.mem_comap, wtProj_of_mem hx] at h

/-- A linear map on the vacuum module that commutes with the operators `e_j` is determined by the image of the
vacuum. -/
theorem eq_of_yangianE {ε₁ ε₂ ψ : R} {M : Type*} [AddCommGroup M] [Module R M] {E : ℕ → Module.End R M}
    {f g : W1Inf R ε₁ ε₂ ψ →ₗ[R] M} (h : f (vac (𝕜 := R)) = g (vac (𝕜 := R)))
    (hf : ∀ j x, f (yangianE ε₁ ε₂ ψ _ j x) = E j (f x)) (hg : ∀ j x, g (yangianE ε₁ ε₂ ψ _ j x) = E j (g x)) :
    f = g := by
  have key : ∀ n, Yangian.raised (yangianE ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ)) (vac (𝕜 := R)) n ≤ LinearMap.eqLocus f g :=
    fun n => by
      induction n with
      | zero => exact (Submodule.span_singleton_le_iff_mem _ _).mpr h
      | succ n ih => exact Yangian.raised_succ_le fun j w hw =>
          (hf j w).trans ((congrArg (E j) (ih hw)).trans (hg j w).symm)
  exact LinearMap.eqLocus_eq_top.mp (top_le_iff.mp (iSup_raised_vac ε₁ ε₂ ψ ▸ iSup_le key))

end Vacuum

/-! ### The change of the level -/

section Projection

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ χ : R)

/-- The projection of `W(ψ) ⊗ W(χ)` to `W(ψ)` that applies the vacuum functional to the second factor. -/
def projectLeft : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ →ₗ[R] W1Inf R ε₁ ε₂ ψ :=
  (TensorProduct.rid R _).toLinearMap ∘ₗ LinearMap.lTensor _ (vacCoeff R ε₁ ε₂ χ)

/-- The projection maps `x ⊗ y` to `ω(y) x`, where `ω` is the vacuum functional. -/
theorem projectLeft_tmul (x : W1Inf R ε₁ ε₂ ψ) (y : W1Inf R ε₁ ε₂ χ) :
    projectLeft ε₁ ε₂ ψ χ (x ⊗ₜ y) = vacCoeff R ε₁ ε₂ χ y • x := rfl

section Tensor

attribute [local instance] tensorModule

/-- The coproduct is a homomorphism of modules from the vacuum module of level `ψ + χ` to the tensor product of the
vacuum modules of the levels `ψ` and `χ`. -/
theorem isHom_coprod : VertexModule.IsHom R (W1Inf R ε₁ ε₂ (ψ + χ)) (coprod ε₁ ε₂ ψ χ).toLinearMap := fun n a x =>
  ((coprod ε₁ ε₂ ψ χ).map_prod n a x).trans (VertexModule.tensor_adjoint_act n _ _).symm

/-- The projection to the first factor commutes with `J₋₁`. -/
theorem projectLeft_modeJ (z : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) :
    projectLeft ε₁ ε₂ ψ χ (modeJ ε₁ ε₂ (ψ + χ) (W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) (-1) z) =
      modeJ ε₁ ε₂ ψ _ (-1) (projectLeft ε₁ ε₂ ψ χ z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul x y =>
    have h := vacCoeff_modeJ_neg 0 y
    rw [Nat.cast_zero, zero_add] at h
    rw [modeJ_tmul, map_add, projectLeft_tmul, projectLeft_tmul, projectLeft_tmul, h, zero_smul, add_zero, map_smul]

/-- The projection to the first factor commutes with `t`. In the formula for `t` on a tensor product the terms
`J_m ⊗ J₋ₘ`, `m ≥ 1`, and all terms that contain operators of the second factor vanish under the vacuum functional. -/
theorem projectLeft_yangianT (z : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) :
    projectLeft ε₁ ε₂ ψ χ (yangianT ε₁ ε₂ (ψ + χ) (W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) z) =
      yangianT ε₁ ε₂ ψ _ (projectLeft ε₁ ε₂ ψ χ z) := by
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => rw [map_add, map_add, hz, hz', map_add, map_add]
  | tmul x y =>
    obtain ⟨N, hN⟩ := smooth_modeJ ε₁ ε₂ ψ (W1Inf R ε₁ ε₂ ψ) x
    obtain ⟨N', hN'⟩ := smooth_modeJ ε₁ ε₂ χ (W1Inf R ε₁ ε₂ χ) y
    have hJ : ∀ (ψ' : R) (w : W1Inf R ε₁ ε₂ ψ'), modeJ ε₁ ε₂ ψ' (W1Inf R ε₁ ε₂ ψ') 0 w = 0 := current_zero ε₁ ε₂
    rw [yangianT_tmul ε₁ ε₂ ψ χ x y (K := N + N') (fun m hm => hN _ (by omega)) (fun m hm => hN' _ (by omega))]
    simp only [map_add, map_sub, map_smul, map_sum, projectLeft_tmul, vacCoeff_yangianT, vacCoeff_modeL_zero, hJ,
      vacCoeff_modeJ_neg, map_zero, zero_smul, smul_zero, Finset.sum_const_zero, add_zero, sub_zero]

end Tensor

/-- **The change of the level**: the coproduct `W(ψ + χ) → W(ψ) ⊗ W(χ)`, followed by the vacuum functional on the second
factor. For `χ ≠ 0` it is not a homomorphism of vertex algebras. -/
def levelChange : W1Inf R ε₁ ε₂ (ψ + χ) →ₗ[R] W1Inf R ε₁ ε₂ ψ :=
  projectLeft ε₁ ε₂ ψ χ ∘ₗ (coprod ε₁ ε₂ ψ χ).toLinearMap

/-- The change of the level preserves the vacuum. -/
theorem levelChange_vac : levelChange ε₁ ε₂ ψ χ (vac (𝕜 := R)) = vac (𝕜 := R) := by
  change projectLeft ε₁ ε₂ ψ χ (coprod ε₁ ε₂ ψ χ (vac (𝕜 := R))) = _
  rw [VertexAlgHom.map_vac, vac_tensor, projectLeft_tmul, vacCoeff_vac, one_smul]

/-- The change of the level commutes with `J₋₁`. -/
theorem levelChange_modeJ (x : W1Inf R ε₁ ε₂ (ψ + χ)) :
    levelChange ε₁ ε₂ ψ χ (modeJ ε₁ ε₂ (ψ + χ) _ (-1) x) = modeJ ε₁ ε₂ ψ _ (-1) (levelChange ε₁ ε₂ ψ χ x) := by
  let := tensorModule ε₁ ε₂ ψ χ (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁ ε₂ χ)
  exact (congrArg (projectLeft ε₁ ε₂ ψ χ) (isHom_coprod ε₁ ε₂ ψ χ (-1) (J ε₁ ε₂ (ψ + χ)) x)).trans
    (projectLeft_modeJ ε₁ ε₂ ψ χ _)

/-- **The change of the level commutes with `t`.** -/
theorem levelChange_yangianT (x : W1Inf R ε₁ ε₂ (ψ + χ)) :
    levelChange ε₁ ε₂ ψ χ (yangianT ε₁ ε₂ (ψ + χ) _ x) = yangianT ε₁ ε₂ ψ _ (levelChange ε₁ ε₂ ψ χ x) := by
  let := tensorModule ε₁ ε₂ ψ χ (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁ ε₂ χ)
  exact (congrArg (projectLeft ε₁ ε₂ ψ χ) (FullyFaithful.map_yangianT (isHom_coprod ε₁ ε₂ ψ χ) x)).trans
    (projectLeft_yangianT ε₁ ε₂ ψ χ _)

/-- The change of the level commutes with all operators `e_j`. -/
theorem levelChange_yangianE (j : ℕ) (x : W1Inf R ε₁ ε₂ (ψ + χ)) :
    levelChange ε₁ ε₂ ψ χ (yangianE ε₁ ε₂ (ψ + χ) _ j x) = yangianE ε₁ ε₂ ψ _ j (levelChange ε₁ ε₂ ψ χ x) := by
  induction j generalizing x with
  | zero => exact levelChange_modeJ ε₁ ε₂ ψ χ x
  | succ j ih =>
    have h : ∀ (ψ' : R) (y : W1Inf R ε₁ ε₂ ψ'), yangianE ε₁ ε₂ ψ' _ (j + 1) y =
        yangianT ε₁ ε₂ ψ' _ (yangianE ε₁ ε₂ ψ' _ j y) - yangianE ε₁ ε₂ ψ' _ j (yangianT ε₁ ε₂ ψ' _ y) := fun _ _ => rfl
    rw [h, h, map_sub, levelChange_yangianT, ih, ih, levelChange_yangianT]

/-- **The change of the level is bijective.** The inverse is the change of the level `W(ψ) → W(ψ + χ)` by `-χ`, because
the compositions of the two maps commute with the `e_j` and preserve the vacuum. -/
theorem levelChange_bijective : Function.Bijective (levelChange ε₁ ε₂ ψ χ) := by
  have key : ∀ ψ' : R, ∃ g : W1Inf R ε₁ ε₂ ψ' →ₗ[R] W1Inf R ε₁ ε₂ (ψ + χ), g (vac (𝕜 := R)) = vac (𝕜 := R) ∧
      ∀ j x, g (yangianE ε₁ ε₂ ψ' _ j x) = yangianE ε₁ ε₂ (ψ + χ) _ j (g x) := fun ψ' => by
    obtain ⟨χ', rfl⟩ : ∃ χ', ψ' = ψ + χ + χ' := ⟨ψ' - (ψ + χ), (add_sub_cancel _ _).symm⟩
    exact ⟨levelChange ε₁ ε₂ (ψ + χ) χ', levelChange_vac ε₁ ε₂ _ χ', levelChange_yangianE ε₁ ε₂ _ χ'⟩
  obtain ⟨g, h0, hE⟩ := key ψ
  have h1 : g ∘ₗ levelChange ε₁ ε₂ ψ χ = LinearMap.id := eq_of_yangianE (E := yangianE ε₁ ε₂ (ψ + χ) _)
    (by rw [LinearMap.comp_apply, levelChange_vac, h0, LinearMap.id_apply])
    (fun j x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, levelChange_yangianE, hE]) fun _ _ => rfl
  have h2 : levelChange ε₁ ε₂ ψ χ ∘ₗ g = LinearMap.id := eq_of_yangianE (E := yangianE ε₁ ε₂ ψ _)
    (by rw [LinearMap.comp_apply, h0, levelChange_vac, LinearMap.id_apply])
    (fun j x => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hE, levelChange_yangianE]) fun _ _ => rfl
  exact Function.bijective_iff_has_inverse.mpr ⟨g, LinearMap.congr_fun h1, LinearMap.congr_fun h2⟩

end Projection

/-- **The vacuum module as a module over the operators `t` and `e_j` does not depend on the level**: for all levels `ψ`
and `ψ'` there is a linear isomorphism `W(ψ) ≅ W(ψ')` that commutes with `t` and the `e_j`, preserves the vacuum and the
conformal weight. It is the change of the level, for `ψ = ψ' + (ψ - ψ')`. -/
theorem exists_levelIso {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ ψ' : R) :
    ∃ θ : W1Inf R ε₁ ε₂ ψ ≃ₗ[R] W1Inf R ε₁ ε₂ ψ', θ (vac (𝕜 := R)) = vac (𝕜 := R) ∧
      (∀ x, θ (yangianT ε₁ ε₂ ψ _ x) = yangianT ε₁ ε₂ ψ' _ (θ x)) ∧
      (∀ j x, θ (yangianE ε₁ ε₂ ψ _ j x) = yangianE ε₁ ε₂ ψ' _ j (θ x)) ∧
      ∀ (d : ℤ) (x : W1Inf R ε₁ ε₂ ψ), x ∈ wt R ε₁ ε₂ ψ d ↔ θ x ∈ wt R ε₁ ε₂ ψ' d := by
  obtain ⟨χ, rfl⟩ : ∃ χ, ψ = ψ' + χ := ⟨ψ - ψ', (add_sub_cancel ψ' ψ).symm⟩
  have hb := levelChange_bijective ε₁ ε₂ ψ' χ
  refine ⟨LinearEquiv.ofBijective _ hb, levelChange_vac ε₁ ε₂ ψ' χ, levelChange_yangianT ε₁ ε₂ ψ' χ,
    levelChange_yangianE ε₁ ε₂ ψ' χ, fun d x => ?_⟩
  change _ ↔ levelChange ε₁ ε₂ ψ' χ x ∈ _
  rcases lt_or_ge d 0 with hd | hd
  · -- there are no vectors `≠ 0` of negative weight
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [eq_zero_of_wt_neg hd h, map_zero]
      exact zero_mem _
    · rw [hb.1 ((eq_zero_of_wt_neg hd h).trans (map_zero _).symm)]
      exact zero_mem _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [← raised_vac, ← raised_vac, ← levelChange_vac ε₁ ε₂ ψ' χ,
      ← Yangian.map_raised (levelChange_yangianE ε₁ ε₂ ψ' χ)]
    exact hb.1.mem_set_image.symm

end W1Infinity.W1Inf
