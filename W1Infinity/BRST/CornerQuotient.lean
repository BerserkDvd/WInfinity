module

public import W1Infinity.Boxes.Corners.CornerTriality

import W1Infinity.Scaling
import W1Infinity.SymmetricForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Corner algebras from quotients of `W_{1+∞}(1, -Ψ)`

The BRST definition of the corner algebras uses the parameter `Ψ = -ε₂/ε₁`, and the algebras
`YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃` of this library depend on `ε₁, ε₂, ε₃` with the sum zero. This file contains the
translation, for irrational `Ψ`. Let `C` be a vertex algebra.

* `exists_YAlgebra_equiv_of_hom`: a surjective homomorphism from `W_{1+∞}(1, -Ψ)` to `C`, whose kernel is the ideal of
  the box `(N₁, N₂, N₃)`, gives an isomorphism from `Y_{N₁N₂N₃}` to `C` that maps `ε₁J`, `T`, `V/ε₁` to the images of
  `J`, `T`, `V`.
* `exists_YAlgebra_equiv_of_hom'`: a surjective homomorphism from `W_{1+∞}(1, -(1 - Ψ))` to `C` with the ideal of the
  box `(N₁, N₂, N₃)` as kernel gives an isomorphism from `Y_{N₁N₃N₂}` to `C`.

There are also some elementary lemmas on elements `Ψ` of a field that are not rational numbers.

*Proof.* Rescaling the parameters by `ε₁` gives an isomorphism between the algebras `W_{1+∞}` for the parameters
`(1, -Ψ, Ψ - 1)` and `(ε₁, ε₂, ε₃)` (`scaling`). The corner algebra is the quotient of `W_{1+∞}(ε₁, ε₂)` by the ideal
of its box (`exists_hom_corner`). For the second statement one uses that `W_{1+∞}` depends only on the symmetric
functions of the parameters: `(1, -(1-Ψ), -Ψ)` is a permutation of `(1, -Ψ, Ψ - 1)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K]

/-! ### Irrational levels -/

/-- For irrational `Ψ` the parameters `1` and `-Ψ` are linearly independent over `ℚ`. -/
theorem linearIndependent_of_irrational {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) :
    LinearIndependent ℚ ![(1 : K), -Ψ] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  have hb : b = 0 := by
    by_contra hb
    have hb' : algebraMap ℚ K b ≠ 0 := (map_ne_zero _).mpr hb
    exact hΨ (a / b) (by rw [map_div₀, h, mul_div_cancel_left₀ _ hb'])
  subst hb
  rw [map_zero, zero_mul] at h
  exact ⟨(map_eq_zero _).mp h, rfl⟩

/-- An irrational level is not zero. -/
theorem ne_zero_of_irrational {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) : Ψ ≠ 0 :=
  fun h => hΨ 0 (by rw [map_zero, h])

/-- An irrational level is not one. -/
theorem ne_one_of_irrational {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) : Ψ ≠ 1 := fun h => hΨ 1 (by rw [map_one, h])

/-- If `Ψ` is irrational, then so is `1 - Ψ`. -/
theorem one_sub_irrational {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (q : ℚ) : algebraMap ℚ K q ≠ 1 - Ψ := fun hq =>
  hΨ (1 - q) (by rw [map_sub, map_one, hq, sub_sub_cancel])

/-- If `Ψ` is irrational, then so is `1/Ψ`. -/
theorem inv_irrational {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (q : ℚ) : algebraMap ℚ K q ≠ Ψ⁻¹ := fun hq =>
  hΨ q⁻¹ (by rw [map_inv₀, hq, inv_inv])

/-- If `Ψ` is irrational, then so is `Ψ/(Ψ - 1)`. -/
theorem div_sub_one_irrational {Ψ : K} (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) (q : ℚ) :
    algebraMap ℚ K q ≠ Ψ / (Ψ - 1) := fun hq => by
  -- `Ψ/(Ψ - 1) = 1 - 1/(1 - Ψ)`
  refine one_sub_irrational (inv_irrational (one_sub_irrational hΨ)) q (hq.trans ?_)
  have h1 := sub_ne_zero.mpr (ne_one_of_irrational hΨ)
  have h2 := sub_ne_zero.mpr (ne_one_of_irrational hΨ).symm
  field_simp
  ring

/-! ### Change of the parameters -/

section Corner

variable {Ψ : K} {ε₁ ε₂ ε₃ : Kˣ} (h : (ε₁ : K) + ε₂ + ε₃ = 0)

/-- Let `Ψ` be irrational. A homomorphism from `W_{1+∞}(1, -Ψ)` onto a vertex algebra `C` whose kernel is the ideal of a
box gives an isomorphism of a corner algebra with `C`, for all parameters with `-ε₂/ε₁ = Ψ`. -/
theorem exists_YAlgebra_equiv_of_hom (e : Ψ = -ε₂ / ε₁) (hε : LinearIndependent ℚ ![(1 : K), -Ψ]) {C : Type*}
    [AddCommGroup C] [Module K C] [VertexAlgebra K C] {ψ : K} {N₁ N₂ N₃ : ℕ} (φ : VertexAlgHom K (W1Inf K 1 (-Ψ) ψ) C)
    (hφ : Function.Surjective φ) (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε ψ ![N₁, N₂, N₃]) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) C,
      f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _)) = (ε₁ : K)⁻¹ • φ (J 1 (-Ψ) ψ) ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) = φ (stress 1 (-Ψ) ψ) ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _)) = (ε₁ : K) • φ (spin3 1 (-Ψ) ψ) := by
  have h1 : (ε₁ : K) ≠ 0 := ε₁.ne_zero
  have e₁ : (ε₁ : K) = ε₁ * 1 := (mul_one _).symm
  have e₂ : (ε₂ : K) = ε₁ * -Ψ := by rw [e]; field_simp
  have hε' : LinearIndependent ℚ ![(ε₁ : K), ε₂] := by
    rw [LinearIndependent.pair_iff] at hε ⊢
    intro a b hab
    refine hε a b (mul_left_cancel₀ h1 ?_)
    rw [mul_zero, mul_add, mul_smul_comm, mul_smul_comm, ← e₁, ← e₂, hab]
  have hc := (isIdeal_boxIdeal_iff hε).mp (hk ▸ isIdeal_ker φ)
  -- the level for the parameters `ε₁`, `ε₂`
  obtain ⟨χ, rfl⟩ : ∃ χ, ψ = (ε₁ : K) ^ 2 * χ := ⟨ψ / (ε₁ : K) ^ 2, by field_simp⟩
  have hc' : sigma₃ (ε₁ : K) ε₂ * χ + boxWeight (ε₁ : K) ε₂ ![N₁, N₂, N₃] = 0 := by
    have e3 : sigma₃ (ε₁ : K) ε₂ * χ + boxWeight (ε₁ : K) ε₂ ![N₁, N₂, N₃] =
        ε₁ * (sigma₃ (1 : K) (-Ψ) * ((ε₁ : K) ^ 2 * χ) + boxWeight (1 : K) (-Ψ) ![N₁, N₂, N₃]) := by
      rw [e₂]
      simp only [sigma₃, eps₃, boxWeight, Matrix.cons_val]
      ring
    rw [e3, hc, mul_zero]
  have key : ∀ (a b : K) (ha : a = ε₁ * 1) (hb : b = ε₁ * -Ψ) (hab : LinearIndependent ℚ ![a, b])
      (hc' : sigma₃ a b * χ + boxWeight a b ![N₁, N₂, N₃] = 0)
      (φ' : VertexAlgHom K (W1Inf K a b χ) (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃)), Function.Surjective φ' →
      LinearMap.ker φ'.toLinearMap = boxIdeal hab χ ![N₁, N₂, N₃] →
      ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₂ N₃) C, f (φ' (J a b χ)) = (ε₁ : K)⁻¹ • φ (J 1 (-Ψ) _) ∧
        f (φ' (stress a b χ)) = φ (stress 1 (-Ψ) _) ∧ f (φ' (spin3 a b χ)) = (ε₁ : K) • φ (spin3 1 (-Ψ) _) := by
    rintro _ _ rfl rfl hab hc' φ' hs hk'
    have hI := comap_boxIdeal_of_stress hε hab (scaling_stress (1 : K) (-Ψ) χ ε₁) hc hc' rfl
    obtain ⟨f, hf⟩ := exists_equiv_of_ker_eq hs (χ := φ.comp (scaling (1 : K) (-Ψ) χ ε₁).hom)
      (hφ.comp (scaling (1 : K) (-Ψ) χ ε₁).toLinearEquiv.surjective)
      (hk'.trans (hI.symm.trans (congrArg _ hk.symm)))
    refine ⟨f, (hf _).trans ?_, (hf _).trans ?_, (hf _).trans ?_⟩
    · rw [← Units.val_inv_eq_inv_val]
      exact (congrArg φ (scaling_J (1 : K) (-Ψ) χ ε₁)).trans (map_smul φ _ _)
    · exact congrArg φ (scaling_stress (1 : K) (-Ψ) χ ε₁)
    · exact (congrArg φ (scaling_spin3 (1 : K) (-Ψ) χ ε₁)).trans (map_smul φ _ _)
  obtain ⟨φ', hs, -, hlow, hk'⟩ := exists_hom_corner h hε' hc'
  obtain ⟨f, fJ, fT, fV⟩ := key _ _ e₁ e₂ hε' hc' φ' hs hk'
  exact ⟨f, (congrArg f (hlow 0)).symm.trans fJ, (congrArg f (hlow 1)).symm.trans fT,
    (congrArg f (hlow 2)).symm.trans fV⟩

/-- **The exchange of `ε₂` and `ε₃`.** Let `Ψ` be irrational. A homomorphism from `W_{1+∞}(1, -(1 - Ψ))` onto a vertex
algebra `C` whose kernel is the ideal of the box `(N₁, N₂, N₃)` gives an isomorphism of `Y_{N₁N₃N₂}` with `C`, for all
parameters with `-ε₂/ε₁ = Ψ`. -/
theorem exists_YAlgebra_equiv_of_hom' (e : Ψ = -ε₂ / ε₁) (hε : LinearIndependent ℚ ![(1 : K), -Ψ])
    (hε' : LinearIndependent ℚ ![(1 : K), -(1 - Ψ)]) {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
    {ψ : K} {N₁ N₂ N₃ : ℕ} (φ : VertexAlgHom K (W1Inf K 1 (-(1 - Ψ)) ψ) C)
    (hφ : Function.Surjective φ) (hk : LinearMap.ker φ.toLinearMap = boxIdeal hε' ψ ![N₁, N₂, N₃]) :
    ∃ f : VertexAlgEquiv K (YAlgebra ε₁ ε₂ ε₃ h N₁ N₃ N₂) C,
      f (toY ε₁ ε₂ ε₃ h _ _ _ (J (ε₁ : K) ε₂ _)) = (ε₁ : K)⁻¹ • φ (J 1 (-(1 - Ψ)) ψ) ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (stress (ε₁ : K) ε₂ _)) = φ (stress 1 (-(1 - Ψ)) ψ) ∧
      f (toY ε₁ ε₂ ε₃ h _ _ _ (spin3 (ε₁ : K) ε₂ _)) = (ε₁ : K) • φ (spin3 1 (-(1 - Ψ)) ψ) := by
  -- the parameters `(1, -Ψ)` and `(1, Ψ - 1)` have the same symmetric functions
  have h₂ : sigma₂ (1 : K) (-Ψ) = sigma₂ 1 (-(1 - Ψ)) := by unfold sigma₂ eps₃; ring
  have h₃ : sigma₃ (1 : K) (-Ψ) = sigma₃ 1 (-(1 - Ψ)) := by unfold sigma₃ eps₃; ring
  let τ := equivOfSigma ψ h₂ h₃
  have hτ : ∀ i, τ (W1Inf.lowSpin _ _ _ i) = W1Inf.lowSpin _ _ _ i := equivOfSigma_lowSpin _ h₂ h₃
  have hc := (isIdeal_boxIdeal_iff hε').mp (hk ▸ isIdeal_ker φ)
  have hk' := comap_boxIdeal_of_stress (b' := ![N₁, N₃, N₂]) hε' hε (hτ 1) hc (by
    rw [h₃, ← hc]
    simp only [boxWeight, eps₃, Matrix.cons_val]
    ring) (by simp only [Matrix.cons_val]; ring)
  obtain ⟨f, fJ, fT, fV⟩ := exists_YAlgebra_equiv_of_hom h e hε (φ.comp τ.hom) (hφ.comp τ.toLinearEquiv.surjective)
    ((congrArg (Submodule.comap τ.hom.toLinearMap) hk).trans hk')
  exact ⟨f, fJ.trans (congrArg (fun x => (ε₁ : K)⁻¹ • φ x) (hτ 0)), fT.trans (congrArg φ (hτ 1)),
    fV.trans (congrArg (fun x => (ε₁ : K) • φ x) (hτ 2))⟩

end Corner

end W1Infinity.BRST
