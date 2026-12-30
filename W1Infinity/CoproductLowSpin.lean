module

public import W1Infinity.Coproduct
public import W1Infinity.Generation

import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The coproduct on the fields of low spin

On `J`, `T`, `V` the coproduct depends on `ε₁, ε₂, ε₃` only through `σ₃ = ε₁ε₂ε₃`:

* `Δ J = J ⊗ 1 + 1 ⊗ J`;
* `Δ T = T ⊗ 1 + 1 ⊗ T + (σ₃/2)(ψ 1 ⊗ ∂J - χ ∂J ⊗ 1)`;
* `Δ V = V ⊗ 1 + 1 ⊗ V + (σ₃/2)(J ⊗ ∂J - ∂J ⊗ J) + (σ₃/2)(ψ 1 ⊗ ∂T - χ ∂T ⊗ 1)`
  `+ (σ₃²/12)(χ(χ-ψ) ∂²J ⊗ 1 + ψ(ψ-χ) 1 ⊗ ∂²J)`.

Since these fields generate the algebra, the formulas determine the coproduct. Coassociativity
(`coprod_coassoc`) follows by comparing the two sides on `J`, `T`, `V`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open scoped TensorProduct

namespace W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ χ : R)

theorem coprod_J : coprod ε₁ ε₂ ψ χ (J ε₁ ε₂ (ψ + χ)) =
    J ε₁ ε₂ ψ ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ J ε₁ ε₂ χ := by
  rw [coprod_gen, deltaGen]
  simp

theorem coprod_gen_one : coprod ε₁ ε₂ ψ χ (gen ε₁ ε₂ (ψ + χ) 1) =
    gen ε₁ ε₂ ψ 1 ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ gen ε₁ ε₂ χ 1 +
      (sigma₃ ε₁ ε₂ * ψ) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ)) +
      (ε₁ * ε₂) • (J ε₁ ε₂ ψ ⊗ₜ[R] J ε₁ ε₂ χ) := by
  rw [coprod_gen, deltaGen, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
    Nat.sub_zero, Finset.sum_range_one]
  have e : (-eps₃ ε₁ ε₂) ^ 1 * genChoose (lamOf ε₁ ε₂ ψ) 1 = sigma₃ ε₁ ε₂ * ψ := by
    rw [genChoose_one_right]; unfold sigma₃ lamOf; ring
  rw [e]
  simp only [pow_zero, genChoose_zero_right, mul_one, one_smul, Function.iterate_zero_apply,
    Function.iterate_one, Nat.sub_self]
  abel

theorem coprod_gen_two : coprod ε₁ ε₂ ψ χ (gen ε₁ ε₂ (ψ + χ) 2) =
    gen ε₁ ε₂ ψ 2 ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ gen ε₁ ε₂ χ 2 +
      (sigma₃ ε₁ ε₂ * ψ) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (gen ε₁ ε₂ χ 1)) +
      (ratHalf R * (sigma₃ ε₁ ε₂ * ψ * (sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂))) •
        (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ χ))) +
      (ε₁ * ε₂) • (J ε₁ ε₂ ψ ⊗ₜ[R] gen ε₁ ε₂ χ 1) +
      (ε₁ * ε₂) • (gen ε₁ ε₂ ψ 1 ⊗ₜ[R] J ε₁ ε₂ χ) +
      (ε₁ * ε₂ * (sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂)) •
        (J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ)) := by
  rw [coprod_gen, deltaGen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_one]
  have e1 : (-eps₃ ε₁ ε₂) ^ 1 * genChoose (lamOf ε₁ ε₂ ψ) 1 = sigma₃ ε₁ ε₂ * ψ := by
    rw [genChoose_one_right]; unfold sigma₃ lamOf; ring
  have e2 : (-eps₃ ε₁ ε₂) ^ 2 * genChoose (lamOf ε₁ ε₂ ψ) 2 =
      ratHalf R * (sigma₃ ε₁ ε₂ * ψ * (sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂)) := by
    rw [genChoose_two]; unfold sigma₃ lamOf; ring
  have e3 : (-eps₃ ε₁ ε₂) ^ 1 * genChoose (lamOf ε₁ ε₂ ψ - (((0 : ℕ) : R) + 1)) 1 =
      sigma₃ ε₁ ε₂ * ψ + eps₃ ε₁ ε₂ := by
    rw [genChoose_one_right]; unfold sigma₃ lamOf; push_cast; ring
  rw [e1, e2, e3]
  simp only [pow_zero, genChoose_zero_right, mul_one, one_smul, Function.iterate_zero_apply,
    Nat.sub_zero, Nat.sub_self, Function.iterate_succ_apply']
  abel

/-- The coproduct of the stress tensor. -/
theorem coprod_stress : coprod ε₁ ε₂ ψ χ (stress ε₁ ε₂ (ψ + χ)) =
    stress ε₁ ε₂ ψ ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ stress ε₁ ε₂ χ +
      (ratHalf R * sigma₃ ε₁ ε₂ * ψ) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ)) -
      (ratHalf R * sigma₃ ε₁ ε₂ * χ) • (T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] vac (𝕜 := R)) := by
  unfold stress
  rw [map_sub, map_sub, map_smul, map_smul, VertexAlgHom.map_prod, VertexAlgHom.map_T,
    coprod_J, coprod_gen_one]
  simp only [map_add, LinearMap.add_apply, prod_tmul_vac_left, prod_vac_tmul_right, T_tmul, T_vac, prod_neg_one_vac,
    TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  match_scalars <;> simp only [ratHalf] <;> algebra

/-- The coproduct of the field of spin three. -/
theorem coprod_spin3 : coprod ε₁ ε₂ ψ χ (spin3 ε₁ ε₂ (ψ + χ)) =
    spin3 ε₁ ε₂ ψ ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ spin3 ε₁ ε₂ χ +
      (ratHalf R * sigma₃ ε₁ ε₂) • (J ε₁ ε₂ ψ ⊗ₜ[R] T (𝕜 := R) (J ε₁ ε₂ χ) -
        T (𝕜 := R) (J ε₁ ε₂ ψ) ⊗ₜ[R] J ε₁ ε₂ χ) +
      (ratHalf R * sigma₃ ε₁ ε₂ * ψ) • (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (stress ε₁ ε₂ χ)) -
      (ratHalf R * sigma₃ ε₁ ε₂ * χ) • (T (𝕜 := R) (stress ε₁ ε₂ ψ) ⊗ₜ[R] vac (𝕜 := R)) +
      (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (χ * (χ - ψ))) •
        (T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ ψ)) ⊗ₜ[R] vac (𝕜 := R)) +
      (ratHalf R * ratHalf R * ratThird R * sigma₃ ε₁ ε₂ ^ 2 * (ψ * (ψ - χ))) •
        (vac (𝕜 := R) ⊗ₜ[R] T (𝕜 := R) (T (𝕜 := R) (J ε₁ ε₂ χ))) := by
  unfold spin3
  rw [map_sub, map_sub, map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, map_smul,
    VertexAlgHom.map_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod, VertexAlgHom.map_prod,
    VertexAlgHom.map_T, VertexAlgHom.map_T, VertexAlgHom.map_T, VertexAlgHom.map_T, coprod_stress,
    coprod_J, coprod_gen_one, coprod_gen_two]
  have hs := (isCurrent_J ε₁ ε₂ ψ).T_sq
  have hs' := (isCurrent_J ε₁ ε₂ χ).T_sq
  unfold stress
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, prod_tmul_vac_left, prod_vac_tmul_right, T_tmul, T_vac,
    prod_neg_one_vac, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', hs, hs']
  match_scalars <;> (try simp only [ratHalf, ratThird, sigma₃]) <;> algebra

/-! ### Coassociativity -/

/-- Change of the level along an equality. -/
def castLevel {ψ ψ' : R} (h : ψ = ψ') : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) (W1Inf R ε₁ ε₂ ψ') :=
  (map_isVertexHom (RingHom.id R) (rfl : RingHom.id R ε₁ = ε₁) (rfl : RingHom.id R ε₂ = ε₂)
    (h : RingHom.id R ψ = ψ')).toHom

@[simp] theorem castLevel_gen {ψ ψ' : R} (h : ψ = ψ') (s : ℕ) :
    castLevel ε₁ ε₂ h (gen ε₁ ε₂ ψ s) = gen ε₁ ε₂ ψ' s := map_gen (RingHom.id R) rfl rfl h s

@[simp] theorem castLevel_stress {ψ ψ' : R} (h : ψ = ψ') :
    castLevel ε₁ ε₂ h (stress ε₁ ε₂ ψ) = stress ε₁ ε₂ ψ' := map_stress (RingHom.id R) rfl rfl h

@[simp] theorem castLevel_spin3 {ψ ψ' : R} (h : ψ = ψ') :
    castLevel ε₁ ε₂ h (spin3 ε₁ ε₂ ψ) = spin3 ε₁ ε₂ ψ' := map_spin3 (RingHom.id R) rfl rfl h

/-- Two linear homomorphisms that agree on `J`, `T`, `V` are equal. -/
theorem hom_ext_JTV {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] {ε₁ ε₂ ψ : R}
    {f g : VertexAlgHom R (W1Inf R ε₁ ε₂ ψ) V} (hJ : f (J ε₁ ε₂ ψ) = g (J ε₁ ε₂ ψ))
    (hT : f (stress ε₁ ε₂ ψ) = g (stress ε₁ ε₂ ψ))
    (hV : f (spin3 ε₁ ε₂ ψ) = g (spin3 ε₁ ε₂ ψ)) : f = g :=
  VertexAlgHom.ext fun x =>
    LinearMap.congr_fun (hom_ext_of_low_spin (isVertexHom_of_hom f) (isVertexHom_of_hom g) hJ hT hV) x

/-- **Coassociativity** of the coproduct. -/
theorem coprod_coassoc (ψ₁ ψ₂ ψ₃ : R) :
    (tensorAssoc R _ _ _).comp ((tensorHom (coprod ε₁ ε₂ ψ₁ ψ₂)
      (VertexAlgHom.id (𝕜 := R) (W1Inf R ε₁ ε₂ ψ₃))).comp (coprod ε₁ ε₂ (ψ₁ + ψ₂) ψ₃)) =
    (tensorHom (VertexAlgHom.id (𝕜 := R) (W1Inf R ε₁ ε₂ ψ₁)) (coprod ε₁ ε₂ ψ₂ ψ₃)).comp
      ((coprod ε₁ ε₂ ψ₁ (ψ₂ + ψ₃)).comp (castLevel ε₁ ε₂ (add_assoc ψ₁ ψ₂ ψ₃))) := by
  refine hom_ext_JTV ?_ ?_ ?_
  · simp only [hom_comp_apply, castLevel_gen]
    rw [coprod_J, coprod_J]
    simp only [map_add, tensorHom_tmul, hom_id_apply, VertexAlgHom.map_vac]
    rw [coprod_J, coprod_J]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, tensorAssoc_tmul, vac_tensor]
    abel
  · simp only [hom_comp_apply, castLevel_stress]
    rw [coprod_stress, coprod_stress]
    simp only [map_add, map_sub, map_smul, tensorHom_tmul, hom_id_apply,
      VertexAlgHom.map_vac, VertexAlgHom.map_T, coprod_stress, coprod_J, T_tmul, T_vac,
      TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', tensorAssoc_tmul,
      vac_tensor, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add]
    match_scalars <;> simp only [ratHalf] <;> algebra
  · simp only [hom_comp_apply, castLevel_spin3]
    rw [coprod_spin3, coprod_spin3]
    simp only [map_add, map_sub, map_smul, tensorHom_tmul, hom_id_apply,
      VertexAlgHom.map_vac, VertexAlgHom.map_T, coprod_spin3, coprod_stress, coprod_J, T_tmul,
      T_vac, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', tensorAssoc_tmul,
      vac_tensor, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add]
    match_scalars <;> simp only [ratHalf, ratThird] <;> algebra

/-- In free bosons the coproduct is the splitting of `N₁ + N₂` bosons into two groups. -/
theorem fockPair_coprod (ε₁ ε₂ : Rˣ) (N₁ N₂ : ℕ) :
    (fockPair ε₁ ε₂ N₁ N₂).comp (coprod (ε₁ : R) ε₂ (N₁ * level₃ ε₁ ε₂) (N₂ * level₃ ε₁ ε₂)) =
      (toFock ε₁ ε₂ (N₁ + N₂)).comp (castLevel (ε₁ : R) ε₂
        (show (N₁ : R) * level₃ ε₁ ε₂ + N₂ * level₃ ε₁ ε₂ = ((N₁ + N₂ : ℕ) : R) * level₃ ε₁ ε₂ by
          push_cast; ring)) := by
  refine hom_ext fun s => ?_
  rw [hom_comp_apply, hom_comp_apply, coprod_gen, castLevel_gen, fockPair_deltaGen, toFock_gen]

end W1Inf

end W1Infinity
