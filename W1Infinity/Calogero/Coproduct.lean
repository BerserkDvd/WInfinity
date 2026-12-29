module

public import W1Infinity.Calogero.MiuraProduct
public import W1Infinity.Calogero.SphereCorrelators
public import W1Infinity.CoproductLowSpin

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The coproduct is the composition of the correlators

The coproduct `Δ : W_{1+∞}(ψ+χ) → W_{1+∞}(ψ) ⊗ W_{1+∞}(χ)` maps each of the three Miura operators to the product of two,

`Δ M⁽ᵏ⁾(x) = M⁽ᵏ⁾(x) M⁽ᵏ⁾(x)`

(`coprod_miuraField`, and `coprod_miuraCoeff` for the operators that begin with a power of `∂`, if `εₖ` is invertible).
The left factor has the level `ψ` and the right factor the level `χ`. This is the definition of `Δ` for the last
direction; it holds for all three because the coproduct commutes with triality (`triality_coprod`). The
composition of pseudo-differential Miura operators and the coproduct that it defines are in Gaiotto and Rapčák,
arXiv:2012.04118, §3.4, where the invariance under the permutations of `ε₁, ε₂, ε₃` is stated as well.

`miuraCorrelator_add`: **the correlator of Miura operators at the level `ψ + χ` is the composition of the correlators at
the levels `ψ` and `χ`**,

`⟨M⁽ᵏ¹⁾(x₁) ⋯ M⁽ᵏⁿ⁾(xₙ)⟩_{ψ+χ} = ⟨M⁽ᵏ¹⁾(x₁) ⋯ M⁽ᵏⁿ⁾(xₙ)⟩_ψ ∘ ⟨M⁽ᵏ¹⁾(x₁) ⋯ M⁽ᵏⁿ⁾(xₙ)⟩_χ`,

for any directions `k₁, …, kₙ` with invertible `ε_{kᵢ}`. For equal directions this is the group law of the powers,
`F^λ F^μ = F^(λ+μ)`.

The identity has a second proof (`miuraCorrelator_add'`). The Hamiltonian does not depend on the level, so the
composition of two operators that commute with it commutes with it, and there is only one normalized operator with the
exponents `λ + μ` that does. At the level `0` the correlators are trivial (`miuraCorrelator_level_zero`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra W1Infinity.Configuration
open W1Infinity.Algebra hiding invFact
open W1Inf PsiDS
open scoped TensorProduct
open Finset (range)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-! ### The coproduct of the Miura operators -/

/-- The derivatives of the vacuum are zero. -/
theorem iter_T_vac {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {r : ℕ} (hr : r ≠ 0) :
    (T (𝕜 := R))^[r] (vac (𝕜 := R) : V) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have h (m : ℕ) : (T (𝕜 := R))^[m] (0 : V) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [Function.iterate_succ_apply, T_vac, h]

/-- The coproduct of the coefficients `tgen s` of the Miura operator `M = ∑ₛ tgen s (-ε₃ ∂)^(λ-s)`:
`Δ M(x) = M(x) M(x)`. -/
theorem coprod_tgen (ε₁ ε₂ ψ χ : R) (s : ℕ) : coprod ε₁ ε₂ ψ χ (tgen ε₁ ε₂ (ψ + χ) s) =
    ∑ a ∈ range (s + 1), ∑ r ∈ range (s - a + 1), ((-eps₃ ε₁ ε₂) ^ r * genChoose (lamOf ε₁ ε₂ ψ - a) r) •
      (tgen ε₁ ε₂ ψ a ⊗ₜ[R] (T (𝕜 := R))^[r] (tgen ε₁ ε₂ χ (s - a - r))) := by
  rcases s with _ | s
  · rw [zero_add, Finset.sum_range_one, Nat.sub_zero, zero_add, Finset.sum_range_one, pow_zero, genChoose_zero_right,
      mul_one, one_smul]
    exact VertexAlgHom.map_vac _
  -- the terms with the vacuum in the second factor
  have hv (m : ℕ) (c : ℕ → R) (x : W1Inf R ε₁ ε₂ ψ) : ∑ r ∈ range (m + 1), c r •
      (x ⊗ₜ[R] (T (𝕜 := R))^[r] (tgen ε₁ ε₂ χ (m - r))) = c m • (x ⊗ₜ[R] (T (𝕜 := R))^[m] (vac (𝕜 := R))) +
        (ε₁ * ε₂) • ∑ r ∈ range m, c r • (x ⊗ₜ[R] (T (𝕜 := R))^[r] (gen ε₁ ε₂ χ (m - 1 - r))) := by
    rw [Finset.sum_range_succ, Nat.sub_self, add_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have hT : ∀ (k : ℕ) (c : R) (y : W1Inf R ε₁ ε₂ χ), (T (𝕜 := R))^[k] (c • y) = c • (T (𝕜 := R))^[k] y := by
      intro k c y
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
    rw [show m - r = (m - 1 - r) + 1 by omega]
    change c r • (x ⊗ₜ[R] (T (𝕜 := R))^[r] ((ε₁ * ε₂) • gen ε₁ ε₂ χ (m - 1 - r))) = _
    rw [hT, TensorProduct.tmul_smul, smul_comm]
  change coprod ε₁ ε₂ ψ χ ((ε₁ * ε₂) • gen ε₁ ε₂ (ψ + χ) s) = _
  rw [map_smul, coprod_gen, deltaGen]
  refine Eq.trans ?_ (Finset.sum_range_succ' _ (s + 1)).symm
  rw [Nat.sub_zero, hv, iter_T_vac (Nat.succ_ne_zero s), TensorProduct.tmul_zero, smul_zero, zero_add,
    Nat.add_sub_cancel]
  have h1 : ∑ a ∈ range (s + 1), ∑ r ∈ range (s + 1 - (a + 1) + 1),
      ((-eps₃ ε₁ ε₂) ^ r * genChoose (lamOf ε₁ ε₂ ψ - ((a + 1 : ℕ) : R)) r) •
        (tgen ε₁ ε₂ ψ (a + 1) ⊗ₜ[R] (T (𝕜 := R))^[r] (tgen ε₁ ε₂ χ (s + 1 - (a + 1) - r))) =
      (ε₁ * ε₂) • (gen ε₁ ε₂ ψ s ⊗ₜ vac (𝕜 := R) + ∑ a ∈ range s, ∑ r ∈ range (s - a),
        ((ε₁ * ε₂) * ((-eps₃ ε₁ ε₂) ^ r * genChoose (lamOf ε₁ ε₂ ψ - (a + 1)) r)) •
          (gen ε₁ ε₂ ψ a ⊗ₜ[R] ((T (𝕜 := R))^[r]) (gen ε₁ ε₂ χ (s - 1 - a - r)))) := by
    simp only [Nat.add_sub_add_right, hv]
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_zero, smul_zero, add_zero, smul_add, add_comm]
    congr 1
    · rw [pow_zero, genChoose_zero_right, mul_one, one_smul]
      exact (TensorProduct.smul_tmul' _ _ _).symm
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      rw [iter_T_vac (by omega), TensorProduct.tmul_zero, smul_zero, zero_add, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show s - a - 1 - r = s - 1 - a - r by omega]
      change _ • _ • (((ε₁ * ε₂) • gen ε₁ ε₂ ψ a) ⊗ₜ[R] _) = _
      rw [← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
  rw [h1, ← smul_add]
  congr 1
  rw [Nat.cast_zero, sub_zero, show (tgen ε₁ ε₂ ψ 0 : W1Inf R ε₁ ε₂ ψ) = vac (𝕜 := R) from rfl]
  abel

section Triality

variable (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ χ : R)

/-- **The coproduct commutes with triality.** The isomorphisms between the algebras with permuted parameters are
compatible with the coproducts, because on `J`, `T`, `V` the coproduct depends on `ε₁, ε₂, ε₃` only through
`σ₃ = ε₁ε₂ε₃`. -/
theorem triality_coprod (π : Equiv.Perm (Fin 3)) :
    (tensorHom (triality ε hε π ψ).hom (triality ε hε π χ).hom).comp (coprod (ε (π 0)) (ε (π 1)) ψ χ) =
      (coprod (ε 0) (ε 1) ψ χ).comp (triality ε hε π (ψ + χ)).hom := by
  have hJ (ψ : R) : (triality ε hε π ψ).hom (J (ε (π 0)) (ε (π 1)) ψ) = J (ε 0) (ε 1) ψ :=
    triality_lowSpin ε hε π ψ 0
  have hT (ψ : R) : (triality ε hε π ψ).hom (stress (ε (π 0)) (ε (π 1)) ψ) = stress (ε 0) (ε 1) ψ :=
    triality_lowSpin ε hε π ψ 1
  have hV (ψ : R) : (triality ε hε π ψ).hom (spin3 (ε (π 0)) (ε (π 1)) ψ) = spin3 (ε 0) (ε 1) ψ :=
    triality_lowSpin ε hε π ψ 2
  refine hom_ext_JTV ?_ ?_ ?_
  · rw [hom_comp_apply, hom_comp_apply, coprod_J, hJ, coprod_J, map_add, tensorHom_tmul, tensorHom_tmul, hJ, hJ,
      VertexAlgHom.map_vac, VertexAlgHom.map_vac]
  · rw [hom_comp_apply, hom_comp_apply, coprod_stress, hT, coprod_stress]
    simp only [map_add, map_sub, map_smul, tensorHom_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_T, hJ, hT,
      sigma₃_perm ε hε π]
  · rw [hom_comp_apply, hom_comp_apply, coprod_spin3, hV, coprod_spin3]
    simp only [map_add, map_sub, map_smul, tensorHom_tmul, VertexAlgHom.map_vac, VertexAlgHom.map_T, hJ, hT, hV,
      sigma₃_perm ε hε π]

/-- The coproduct of the coefficients `t⁽ᵏ⁾ₛ` of the Miura operator `M⁽ᵏ⁾ = ∑ₛ t⁽ᵏ⁾ₛ (-εₖ ∂)^(λₖ-s)` of the direction
`k`: `Δ M⁽ᵏ⁾(x) = M⁽ᵏ⁾(x) M⁽ᵏ⁾(x)`. -/
theorem coprod_miuraField (k : Fin 3) (s : ℕ) : coprod (ε 0) (ε 1) ψ χ (miuraField ε hε (ψ + χ) k s) =
    ∑ a ∈ range (s + 1), ∑ r ∈ range (s - a + 1), ((-ε k) ^ r * genChoose (exponent ε ψ k - a) r) •
      (miuraField ε hε ψ k a ⊗ₜ[R] (T (𝕜 := R))^[r] (miuraField ε hε χ k (s - a - r))) := by
  have h := DFunLike.congr_fun (triality_coprod ε hε ψ χ (rot k)) (tgen (ε (rot k 0)) (ε (rot k 1)) (ψ + χ) s)
  rw [hom_comp_apply, hom_comp_apply, coprod_tgen] at h
  have hl : lamOf (ε (rot k 0)) (ε (rot k 1)) ψ = exponent ε ψ k := by unfold lamOf exponent; ring
  refine h.symm.trans ?_
  simp only [map_sum, map_smul, tensorHom_tmul, hom_iter_T, eps₃_rot ε hε, hl]
  rfl

/-- **The coproduct maps every Miura operator to a product of two**: `Δ M⁽ᵏ⁾(x) = M⁽ᵏ⁾(x) M⁽ᵏ⁾(x)`, where the factors
have the levels `ψ` and `χ`. This holds for every direction `k` with `εₖ` invertible. -/
theorem coprod_miuraCoeff {k : Fin 3} (hk : IsUnit (ε k)) (s : ℕ) :
    coprod (ε 0) (ε 1) ψ χ (miuraCoeff ε hε (ψ + χ) k s) =
      miuraProduct (exponent ε ψ k) (miuraCoeff ε hε ψ k) (miuraCoeff ε hε χ k) s := by
  have hT (r : ℕ) (c : R) (y : W1Inf R (ε 0) (ε 1) χ) : (T (𝕜 := R))^[r] (c • y) = c • (T (𝕜 := R))^[r] y := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
  have h1 : Ring.inverse (-ε k) * -ε k = 1 := Ring.inverse_mul_cancel _ hk.neg
  unfold miuraCoeff miuraProduct
  rw [map_smul, coprod_miuraField, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at ha hr
  rw [hT, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, smul_smul, smul_smul]
  congr 1
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show a + r ≤ s by omega)
  have h2 : Ring.inverse (-ε k) ^ r * (-ε k) ^ r = 1 := by rw [← mul_pow, h1, one_pow]
  rw [hb, show a + r + b - a - r = b by omega, pow_add, pow_add]
  linear_combination (Ring.inverse (-ε k) ^ a * Ring.inverse (-ε k) ^ b * genChoose (exponent ε ψ k - a) r) * h2

end Triality

/-! ### The vacuum functional -/

/-- The product `ω ⊗ ω'` of the vacuum functionals. -/
def vacCoeffTensor (ε₁ ε₂ ψ χ : R) : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (vacCoeff R ε₁ ε₂ ψ) (vacCoeff R ε₁ ε₂ χ)

/-- The value of `ω ⊗ ω'` on a pure tensor. -/
theorem vacCoeffTensor_tmul (ε₁ ε₂ ψ χ : R) (x : W1Inf R ε₁ ε₂ ψ) (y : W1Inf R ε₁ ε₂ χ) :
    vacCoeffTensor ε₁ ε₂ ψ χ (x ⊗ₜ y) = vacCoeff R ε₁ ε₂ ψ x * vacCoeff R ε₁ ε₂ χ y := rfl

/-- The vacuum functional vanishes on the image of `L₀`. -/
theorem vacCoeff_stress_one (ε₁ ε₂ ψ : R) (x : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) x) = 0 := by
  induction x using homogeneous_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hhom d x hx =>
    rw [stress_one ε₁ ε₂ ψ hx, map_smul]
    by_cases hd : d = 0
    · rw [hd, Nat.cast_zero, zero_smul]
    · rw [vacCoeff_of_wt (by exact_mod_cast hd) hx, smul_zero]

/-- **The coproduct preserves the vacuum functional.** -/
theorem vacCoeffTensor_coprod (ε₁ ε₂ ψ χ : R) (x : W1Inf R ε₁ ε₂ (ψ + χ)) :
    vacCoeffTensor ε₁ ε₂ ψ χ (coprod ε₁ ε₂ ψ χ x) = vacCoeff R ε₁ ε₂ (ψ + χ) x := by
  -- the functional vanishes on the image of `L₀` of the tensor product
  have hTJ (ψ : R) (y : W1Inf R ε₁ ε₂ ψ) : prod (𝕜 := R) 1 (T (𝕜 := R) (J ε₁ ε₂ ψ)) y = 0 := by
    rw [prod_T_left, sub_self, current_zero, smul_zero]
  have h (z : W1Inf R ε₁ ε₂ ψ ⊗[R] W1Inf R ε₁ ε₂ χ) :
      vacCoeffTensor ε₁ ε₂ ψ χ (prod (𝕜 := R) 1 (coprod ε₁ ε₂ ψ χ (stress ε₁ ε₂ (ψ + χ))) z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul x y =>
      rw [coprod_stress]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, prod_left,
        prod_right, hTJ, TensorProduct.tmul_zero, TensorProduct.zero_tmul, smul_zero, add_zero, sub_zero,
        vacCoeffTensor_tmul, vacCoeff_stress_one, zero_mul, mul_zero]
  induction x using homogeneous_induction with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | hhom d x hx =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [eq_smul_vac hx, map_smul, map_smul, map_smul, VertexAlgHom.map_vac, vac_tensor, vacCoeffTensor_tmul,
        vacCoeff_vac, vacCoeff_vac, vacCoeff_vac, mul_one]
    · have h1 := h (coprod ε₁ ε₂ ψ χ x)
      rw [← VertexAlgHom.map_prod, stress_one ε₁ ε₂ _ hx, map_smul, map_smul, smul_eq_mul] at h1
      rw [(isUnit_natCast_of_pos (R := R) hd).mul_right_eq_zero.mp h1, vacCoeff_of_wt (by exact_mod_cast hd.ne') hx]

/-! ### The composition of the correlators -/

variable (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ χ : R) {n : ℕ}

/-- **The coproduct is the composition of the correlators.** The correlator of Miura operators at the level `ψ + χ` is
the composition of the correlators at the levels `ψ` and `χ`,

`⟨M⁽ᵏ¹⁾(x₁) ⋯ M⁽ᵏⁿ⁾(xₙ)⟩_{ψ+χ} = ⟨M⁽ᵏ¹⁾(x₁) ⋯ M⁽ᵏⁿ⁾(xₙ)⟩_ψ ∘ ⟨M⁽ᵏ¹⁾(x₁) ⋯ M⁽ᵏⁿ⁾(xₙ)⟩_χ`.

This is the coproduct `Δ M⁽ᵏ⁾(x) = M⁽ᵏ⁾(x) M⁽ᵏ⁾(x)`, applied to every field in the correlator. Here `εₖ` is invertible
for the directions `k` that occur. -/
theorem miuraCorrelator_add {kind : Fin n → Fin 3} (hk : ∀ i, IsUnit (ε (kind i))) :
    miuraCorrelator ε hε (ψ + χ) kind =
      miuraCorrelator ε hε ψ kind * tauVec (fun i => exponent ε ψ (kind i)) (miuraCorrelator ε hε χ kind) := by
  have hA := (isNormalized_miuraCorrelator ε hε ψ kind).nonPos
  have hB := (isNormalized_miuraCorrelator ε hε χ kind).nonPos
  refine (isNormalized_miuraCorrelator ε hε (ψ + χ) kind).nonPos.ext (NonPos.mul hA (NonPos.tauVec hB _))
    fun s => expand_injective ?_
  rw [cor_miuraProduct (vacCoeffTensor_tmul (ε 0) (ε 1) ψ χ) hA hB (expand_miuraCorrelator ε hε ψ kind)
    (expand_miuraCorrelator ε hε χ kind), expand_miuraCorrelator,
    ← cor_hom (coprod (ε 0) (ε 1) ψ χ) (vacCoeffTensor_coprod (ε 0) (ε 1) ψ χ), VertexAlgHom.map_vac]
  simp only [coprod_miuraCoeff ε hε ψ χ (hk _)]

/-- The composition of the correlators, from the Calogero Hamiltonian: the composition of two normalized operators that
commute with `H` is a normalized operator that commutes with `H`, and there is only one with the given exponents. -/
theorem miuraCorrelator_add' {kind : Fin n → Fin 3} (hk : ∀ i, IsUnit (ε (kind i))) :
    miuraCorrelator ε hε ψ kind * tauVec (fun i => exponent ε ψ (kind i)) (miuraCorrelator ε hε χ kind) =
      miuraCorrelator ε hε (ψ + χ) kind := by
  refine (eq_miuraCorrelator_iff ε hε (ψ + χ) hk).mpr ⟨(isNormalized_miuraCorrelator ε hε ψ kind).comp
    (isNormalized_miuraCorrelator ε hε χ kind) _, ?_⟩
  have h := (commutesWith_miuraCorrelator ε hε ψ hk).comp (commutesWith_miuraCorrelator ε hε χ hk)
  have h1 : (fun i => exponent ε ψ (kind i)) + (fun i => exponent ε χ (kind i)) =
      fun i => exponent ε (ψ + χ) (kind i) := funext fun i => (exponent_add ε ψ χ (kind i)).symm
  rwa [h1] at h

/-- At the level `0` all correlators are trivial, if `εₖ` is invertible for the directions `k` that occur: the counit
maps every Miura operator to the power `∂^0 = 1`. -/
theorem miuraCorrelator_level_zero {kind : Fin n → Fin 3} (hk : ∀ i, IsUnit (ε (kind i))) :
    miuraCorrelator ε hε 0 kind = 1 := by
  refine ((eq_miuraCorrelator_iff ε hε 0 hk).mpr ⟨isNormalized_one, ?_⟩).symm
  have h : (fun i => exponent ε 0 (kind i)) = 0 := funext fun i => by simp [exponent]
  rw [h]
  exact commutesWith_one _

end W1Infinity.Calogero
