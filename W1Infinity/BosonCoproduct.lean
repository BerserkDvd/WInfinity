module

public import W1Infinity.FreeBosons
public import W1Infinity.VertexAlgebra.Tensor

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Splitting `N₁ + N₂` free bosons

The Miura fields of `N₁ + N₂` bosons are expressed through those of the first `N₁` and the last
`N₂` bosons (`miura_join`):

`u_s = ε₁ε₂ ∑_{a+b+r=s} (-ε₃)^r C(N₁-a, r) u_a ⊗ T^r u_b`, with `u₀ = 1/(ε₁ε₂)`.

Separating the terms with `a = 0` or `b = 0` removes the denominators (`miura_join_split`). The
right-hand side is then the coproduct of `W_{1+∞}`, see `W1Infinity.Coproduct`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA W1Infinity.Fock VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open scoped TensorProduct

variable {R : Type*} [CommRing R]

theorem scalePoly_rename {L₁ L₂ : ℕ} (f : Fin L₁ → Fin L₂) (u : R)
    (v : MvPolynomial (Fin L₁ × ℕ) R) :
    scalePoly L₂ u (MvPolynomial.rename (fun p : Fin L₁ × ℕ => (f p.1, p.2)) v) =
      MvPolynomial.rename (fun p : Fin L₁ × ℕ => (f p.1, p.2)) (scalePoly L₁ u v) := by
  have h : (scalePoly L₂ u).comp (MvPolynomial.rename fun p : Fin L₁ × ℕ => (f p.1, p.2)) =
      (MvPolynomial.rename fun p : Fin L₁ × ℕ => (f p.1, p.2)).comp (scalePoly L₁ u) := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [scalePoly]
  exact DFunLike.congr_fun h v

theorem scaleBoson_join {N₁ N₂ : ℕ} (u κ κ' : R) (x : MultiHeisenbergVOA R N₁ κ)
    (y : MultiHeisenbergVOA R N₂ κ) :
    scaleBoson u κ κ' (MultiHeisenbergVOA.joinLinear N₁ N₂ (x ⊗ₜ[R] y)) =
      MultiHeisenbergVOA.joinLinear N₁ N₂ (scaleBoson u κ κ' x ⊗ₜ[R] scaleBoson u κ κ' y) := by
  apply MultiHeisenbergVOA.ext
  rw [scaleBoson_val, MultiHeisenbergVOA.joinLinear_tmul, MultiHeisenbergVOA.joinLinear_tmul,
    map_mul, MultiHeisenbergVOA.renameBosons_val, MultiHeisenbergVOA.renameBosons_val,
    MultiHeisenbergVOA.renameBosons_val, MultiHeisenbergVOA.renameBosons_val, scaleBoson_val,
    scaleBoson_val]
  exact congrArg₂ (· * ·) (scalePoly_rename (Fin.castAdd N₂) u x.val)
    (scalePoly_rename (Fin.natAdd N₁) u y.val)

variable [Algebra ℚ R]

/-- The Miura fields of `N₁ + N₂` bosons. -/
theorem miura_join (ε₁ ε₂ : Rˣ) (N₁ N₂ s : ℕ) :
    miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) (N₁ + N₂) s =
      ∑ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s - a + 1),
        ((ε₁ * ε₂ : R) * ((ε₁ + ε₂ : R) ^ r * genChoose ((N₁ : R) - a) r)) •
          MultiHeisenbergVOA.joinLinear N₁ N₂
            (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₁ a ⊗ₜ[R]
              ((T (𝕜 := R))^[r])
                (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₂ (s - a - r))) := by
  have hκ := alphaOf_add_one ε₁ ε₂
  have hα : (ε₁ : R) * alphaOf ε₁ ε₂ = -ε₁ - ε₂ := by
    unfold alphaOf
    have h : (ε₁ : R) * ((ε₁⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
    linear_combination (-(ε₂ : R)) * h
  rw [← scaleBoson_miuraU_eq, MultiHeisenbergVOA.miuraU_coproduct_eq, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hs : s = a + r + (s - a - r) := by
    have := Finset.mem_range.mp ha
    have := Finset.mem_range.mp hr
    omega
  have hT : ∀ (r : ℕ) (v : MultiHeisenbergVOA R N₂ (alphaOf ε₁ ε₂ + 1)),
      scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
        (((MultiHeisenbergVOA.T (L := N₂) (κ := alphaOf ε₁ ε₂ + 1))^[r]) v) =
      ((T (𝕜 := R))^[r]) (scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂) v) :=
    fun r v => (scaleBoson_isVertexHom hκ).map_iter_T r v
  rw [map_smul, scaleBoson_join, hT, ← scaleBoson_miuraU_eq, ← scaleBoson_miuraU_eq]
  generalize scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
    (MultiHeisenbergVOA.miuraU (alphaOf ε₁ ε₂) N₁ a) = x
  generalize scaleBoson (ε₂ : R) (alphaOf ε₁ ε₂ + 1) (level₃ ε₁ ε₂)
    (MultiHeisenbergVOA.miuraU (alphaOf ε₁ ε₂) N₂ (s - a - r)) = y
  have hT2 : ∀ (c : R) (r : ℕ) (v : MultiHeisenbergVOA R N₂ (level₃ ε₁ ε₂)),
      ((T (𝕜 := R))^[r]) (c • v) = c • ((T (𝕜 := R))^[r]) v := by
    intro c r v
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
  rw [hT2, TensorProduct.smul_tmul_smul, map_smul, smul_smul, smul_smul]
  congr 1
  have h1 : ((-1 : R) ^ r * genChoose ((N₁ : R) - a) r * alphaOf ε₁ ε₂ ^ r) =
      genChoose ((N₁ : R) - a) r * (-(alphaOf ε₁ ε₂)) ^ r := by rw [neg_pow]; ring
  have h2 : (ε₁ : R) ^ r * (-(alphaOf ε₁ ε₂)) ^ r = (ε₁ + ε₂ : R) ^ r := by
    rw [← mul_pow]; congr 1; linear_combination -hα
  have h3 : ((ε₁ * ε₂ : R)) * ((ε₁⁻¹ * ε₂⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul]
    have : (ε₁ * ε₂) * (ε₁⁻¹ * ε₂⁻¹) = 1 := by rw [← mul_inv, mul_inv_cancel]
    rw [this, Units.val_one]
  rw [h1, ← h2]
  have h4 : (ε₁ : R) ^ s = (ε₁ : R) ^ a * (ε₁ : R) ^ r * (ε₁ : R) ^ (s - a - r) := by
    rw [← pow_add, ← pow_add, ← hs]
  rw [h4]
  linear_combination (-((ε₁ : R) ^ a * (ε₁ : R) ^ r * (ε₁ : R) ^ (s - a - r) *
    ((ε₁⁻¹ * ε₂⁻¹ : Rˣ) : R) * genChoose ((N₁ : R) - a) r * (-(alphaOf ε₁ ε₂)) ^ r)) * h3

theorem iter_T_smul_vac {V : Type*} [AddCommGroup V] [Module R V] [VertexAlgebra R V] (c : R)
    (r : ℕ) : ((T (𝕜 := R))^[r + 1]) (c • vac (𝕜 := R) (V := V)) = 0 := by
  induction r with
  | zero => rw [Function.iterate_one, map_smul, T_vac, smul_zero]
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- The Miura fields of `N₁ + N₂` bosons without denominators. -/
theorem miura_join_split (ε₁ ε₂ : Rˣ) (N₁ N₂ s : ℕ) :
    miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) (N₁ + N₂) (s + 1) =
      MultiHeisenbergVOA.joinLinear N₁ N₂
        (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₁ (s + 1) ⊗ₜ[R] vac (𝕜 := R)) +
      ∑ r ∈ Finset.range (s + 1), ((ε₁ + ε₂ : R) ^ r * genChoose (N₁ : R) r) •
        MultiHeisenbergVOA.joinLinear N₁ N₂ (vac (𝕜 := R) ⊗ₜ[R] ((T (𝕜 := R))^[r])
          (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₂ (s - r + 1))) +
      ∑ a ∈ Finset.range s, ∑ r ∈ Finset.range (s - a),
        ((ε₁ * ε₂ : R) * ((ε₁ + ε₂ : R) ^ r * genChoose ((N₁ : R) - (a + 1)) r)) •
          MultiHeisenbergVOA.joinLinear N₁ N₂
            (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₁ (a + 1) ⊗ₜ[R]
              ((T (𝕜 := R))^[r])
                (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₂ (s - 1 - a - r + 1))) := by
  have hp := mul_level₃ ε₁ ε₂
  have hp' : (ε₁ * ε₂ : R) * -level₃ ε₁ ε₂ = 1 := by rw [mul_neg, hp, neg_neg]
  have hz : ∀ N, miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N 0 =
      (-level₃ ε₁ ε₂) • vac (𝕜 := R) := fun N => by rw [miura_zero, neg_smul]
  rw [miura_join, Finset.sum_range_succ']
  -- the terms with `a = 0`
  have h0 : ∑ r ∈ Finset.range (s + 1 - 0 + 1),
      ((ε₁ * ε₂ : R) * ((ε₁ + ε₂ : R) ^ r * genChoose ((N₁ : R) - ((0 : ℕ) : R)) r)) •
        MultiHeisenbergVOA.joinLinear N₁ N₂
          (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₁ 0 ⊗ₜ[R] ((T (𝕜 := R))^[r])
            (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₂ (s + 1 - 0 - r))) =
      ∑ r ∈ Finset.range (s + 1), ((ε₁ + ε₂ : R) ^ r * genChoose (N₁ : R) r) •
        MultiHeisenbergVOA.joinLinear N₁ N₂ (vac (𝕜 := R) ⊗ₜ[R] ((T (𝕜 := R))^[r])
          (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₂ (s - r + 1))) := by
    rw [Nat.sub_zero, Finset.sum_range_succ, Nat.sub_self, hz N₁, hz N₂,
      iter_T_smul_vac, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have e : s + 1 - r = s - r + 1 := by have := Finset.mem_range.mp hr; omega
    rw [e, ← TensorProduct.smul_tmul', map_smul, smul_smul, Nat.cast_zero, sub_zero]
    congr 1
    linear_combination ((ε₁ + ε₂ : R) ^ r * genChoose (N₁ : R) r) * hp'
  rw [h0]
  -- the terms with `a ≥ 1`
  have h1 : ∀ a ∈ Finset.range (s + 1), ∑ r ∈ Finset.range (s + 1 - (a + 1) + 1),
      ((ε₁ * ε₂ : R) * ((ε₁ + ε₂ : R) ^ r * genChoose ((N₁ : R) - ((a + 1 : ℕ) : R)) r)) •
        MultiHeisenbergVOA.joinLinear N₁ N₂
          (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₁ (a + 1) ⊗ₜ[R] ((T (𝕜 := R))^[r])
            (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₂ (s + 1 - (a + 1) - r))) =
      (∑ r ∈ Finset.range (s - a),
        ((ε₁ * ε₂ : R) * ((ε₁ + ε₂ : R) ^ r * genChoose ((N₁ : R) - (a + 1)) r)) •
          MultiHeisenbergVOA.joinLinear N₁ N₂
            (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₁ (a + 1) ⊗ₜ[R]
              ((T (𝕜 := R))^[r])
                (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₂ (s - 1 - a - r + 1)))) +
        if a = s then MultiHeisenbergVOA.joinLinear N₁ N₂
          (miura (ε₁ * ε₂ : R) (-ε₁ - ε₂) (level₃ ε₁ ε₂) N₁ (s + 1) ⊗ₜ[R] vac (𝕜 := R)) else 0 := by
    intro a ha
    have ha' : a ≤ s := by have := Finset.mem_range.mp ha; omega
    have e0 : s + 1 - (a + 1) = s - a := by omega
    rw [e0, Finset.sum_range_succ, Nat.sub_self, hz N₂]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      have e : s - a - r = s - 1 - a - r + 1 := by have := Finset.mem_range.mp hr; omega
      rw [e]; push_cast; rfl
    · by_cases h : a = s
      · subst h
        rw [ite_eq_left rfl, Nat.sub_self, pow_zero, genChoose_zero_right, Function.iterate_zero_apply,
          TensorProduct.tmul_smul, map_smul, smul_smul, mul_one, mul_one, hp', one_smul]
      · rw [ite_eq_right h]
        obtain ⟨k, hk⟩ : ∃ k, s - a = k + 1 := ⟨s - a - 1, by omega⟩
        rw [hk, iter_T_smul_vac, TensorProduct.tmul_zero, map_zero, smul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left
    (Finset.mem_range.mpr (Nat.lt_succ_self s)), Finset.sum_range_succ, Nat.sub_self,
    Finset.sum_range_zero, add_zero]
  abel

end W1Infinity
