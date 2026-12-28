module

public import W1Infinity.Spin3Stress
public import W1Infinity.Yangian.ModuleModes

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The commutators of the currents on modules of `W_{1+∞}`

Let `M` be a module of `W1Inf R ε₁ ε₂ ψ`, and let `J_n`, `L_n`, `V_n` be the conformal modes of the fields of spins one,
two and three on `M` (`modeJ`, `modeL`, `modeV`). The commutator formula and the operator products of the fields give

* `lie_modeJ_modeJ`: `[J_m, J_n] = m ψ δ_{m+n,0}`;
* `lie_modeL_modeJ`: `[L_m, J_n] = -n J_{m+n}`;
* `lie_modeL_modeL`: `[L_m, L_n] = (m-n) L_{m+n} + (c/12)(m³-m) δ_{m+n,0}`, where `c = -σ₂ψ - σ₃²ψ³`;
* `lie_modeJ_modeV`: `[J_m, V_n] = 2m L_{m+n}`; see Gaberdiel, Gopakumar, Li, Peng, arXiv:1702.05100, (3.23);
* `lie_modeL_modeV`: `[L_m, V_n] = (2m-n) V_{m+n} - ((m³-m)/6)(σ₂+σ₃²ψ²) J_{m+n}`; see (3.29) there. Their `V³` is `-V`.

Together they are the relations `Yangian.CurrentModes` (`currentModes`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The commutator of two fields with poles of order at most four -/

namespace ModuleCurrents

/-- The commutator `[a₍ₘ₎, b₍ₙ₎]` when `a₍ₖ₎b = 0` for `k ≥ 4`. -/
theorem lie_act_four {R V M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    [AddCommGroup M] [Module R M] [VertexModule R V M] {a b : V} (h : ∀ k : ℤ, 4 ≤ k → prod (𝕜 := R) k a b = 0)
    (m n : ℤ) :
    ⁅VertexModule.act (R := R) (M := M) m a, VertexModule.act (R := R) (M := M) n b⁆ =
      VertexModule.act (R := R) (M := M) (m + n) (prod (𝕜 := R) 0 a b) +
        (m : R) • VertexModule.act (R := R) (M := M) (m + n - 1) (prod (𝕜 := R) 1 a b) +
        genChoose (m : R) 2 • VertexModule.act (R := R) (M := M) (m + n - 2) (prod (𝕜 := R) 2 a b) +
        genChoose (m : R) 3 • VertexModule.act (R := R) (M := M) (m + n - 3) (prod (𝕜 := R) 3 a b) := by
  rw [VertexModule.lie_act (N := 4) fun j hj => h j (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, genChoose_zero_right, one_smul,
    genChoose_one_right, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]

end ModuleCurrents

open ModuleCurrents

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-! ### The commutators of the currents -/

/-- `[J_m, J_n] = m ψ δ_{m+n,0}`. -/
theorem lie_modeJ_modeJ (m n : ℤ) : ⁅modeJ ε₁ ε₂ ψ M m, modeJ ε₁ ε₂ ψ M n⁆ =
    if m + n = 0 then ((m : R) * ψ) • (1 : Module.End R M) else 0 := by
  have h := isCurrent_J ε₁ ε₂ ψ
  have h4 : ∀ k : ℤ, 4 ≤ k → prod (𝕜 := R) k (J ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = 0 := fun k hk =>
    current_of_weight ε₁ ε₂ ψ (d := 1) (by exact_mod_cast J_mem_wt) (by push_cast; omega)
  unfold modeJ
  rw [lie_act_four h4, h.zero, h.one, h.two, h.three]
  simp only [map_zero, map_smul, smul_zero, zero_add, add_zero, VertexModule.act_vac]
  by_cases hmn : m + n = 0
  · rw [ite_eq_left hmn, ite_eq_left (by omega), smul_smul]
  · rw [ite_eq_right hmn, ite_eq_right (by omega), smul_zero, smul_zero]

/-- `[L_m, J_n] = -n J_{m+n}`: the current is primary. -/
theorem lie_modeL_modeJ (m n : ℤ) :
    ⁅modeL ε₁ ε₂ ψ M m, modeJ ε₁ ε₂ ψ M n⁆ = (-(n : R)) • modeJ ε₁ ε₂ ψ M (m + n) := by
  have h1 : prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) = J ε₁ ε₂ ψ := by
    simpa using stress_one_gen ε₁ ε₂ ψ 0
  have e : m + 1 + n - 1 = m + n := by ring
  unfold modeL modeJ
  rw [lie_act_four fun k hk => stress_current ε₁ ε₂ ψ (by omega), stress_zero, h1,
    stress_current ε₁ ε₂ ψ (le_refl 2), stress_current ε₁ ε₂ ψ (by norm_num), VertexModule.act_T_eq, e]
  simp only [map_zero, smul_zero, add_zero]
  push_cast
  module

/-- **The Virasoro relations** `[L_m, L_n] = (m-n) L_{m+n} + (c/12)(m³-m) δ_{m+n,0}`. -/
theorem lie_modeL_modeL (m n : ℤ) : ⁅modeL ε₁ ε₂ ψ M m, modeL ε₁ ε₂ ψ M n⁆ =
    ((m : R) - n) • modeL ε₁ ε₂ ψ M (m + n) + if m + n = 0 then
      (ratInv R 12 * centralCharge ε₁ ε₂ ψ * ((m : R) ^ 3 - m)) • (1 : Module.End R M) else 0 := by
  have h4 : ∀ k : ℤ, 4 ≤ k → prod (𝕜 := R) k (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = 0 := fun k hk =>
    prod_eq_zero_of_wt (by omega) (stress_mem_wt ε₁ ε₂ ψ) (stress_mem_wt ε₁ ε₂ ψ)
  have h1 : prod (𝕜 := R) 1 (stress ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = (2 : R) • stress ε₁ ε₂ ψ := by
    exact_mod_cast stress_one ε₁ ε₂ ψ (d := 2) (stress_mem_wt ε₁ ε₂ ψ)
  have e : m + 1 + (n + 1) - 1 = m + n + 1 := by ring
  unfold modeL
  rw [lie_act_four h4, stress_zero, h1, stress_two, stress_three, VertexModule.act_T_eq, e]
  simp only [map_zero, map_smul, smul_zero, add_zero, VertexModule.act_vac]
  congr 1
  · push_cast
    module
  · by_cases hmn : m + n = 0
    · rw [ite_eq_left hmn, ite_eq_left (by omega), smul_smul, genChoose_three]
      congr 1
      have h2 := two_mul_half (R := R)
      have h6 := mul_ratInv R (n := 6) (by norm_num)
      have h12 := mul_ratInv R (n := 12) (by norm_num)
      push_cast at h6 h12 ⊢
      linear_combination (((m : R) ^ 3 - m) * centralCharge ε₁ ε₂ ψ) * (-(ratInv R 6 * half R) * h12 +
        6 * ratInv R 6 * ratInv R 12 * h2 + ratInv R 12 * h6)
    · rw [ite_eq_right hmn, ite_eq_right (by omega), smul_zero, smul_zero]

/-- `[J_m, V_n] = 2m L_{m+n}`. -/
theorem lie_modeJ_modeV (m n : ℤ) :
    ⁅modeJ ε₁ ε₂ ψ M m, modeV ε₁ ε₂ ψ M n⁆ = (2 * (m : R)) • modeL ε₁ ε₂ ψ M (m + n) := by
  have e : m + (n + 2) - 1 = m + n + 1 := by ring
  unfold modeJ modeV modeL
  rw [lie_act_four fun k hk => current_spin3_of_ge ε₁ ε₂ ψ hk, current_zero, current_one_spin3,
    current_two_spin3, current_three_spin3, e]
  simp only [map_zero, map_smul, smul_zero, zero_add, add_zero]
  module

/-- `[L_m, V_n] = (2m-n) V_{m+n} - ((m³-m)/6)(σ₂+σ₃²ψ²) J_{m+n}`. -/
theorem lie_modeL_modeV (m n : ℤ) : ⁅modeL ε₁ ε₂ ψ M m, modeV ε₁ ε₂ ψ M n⁆ =
    (2 * (m : R) - n) • modeV ε₁ ε₂ ψ M (m + n) -
      (ratInv R 6 * ((m : R) ^ 3 - m) * (sigma₂ ε₁ ε₂ + sigma₃ ε₁ ε₂ ^ 2 * ψ ^ 2)) •
        modeJ ε₁ ε₂ ψ M (m + n) := by
  have e1 : m + 1 + (n + 2) - 1 = m + n + 2 := by ring
  have e3 : m + 1 + (n + 2) - 3 = m + n := by ring
  unfold modeL modeV modeJ
  rw [lie_act_four fun k hk => stress_spin3_of_ge ε₁ ε₂ ψ hk, stress_zero, stress_one_spin3, stress_two_spin3,
    stress_three_spin3, VertexModule.act_T_eq, e1, e3, genChoose_three]
  simp only [map_zero, map_smul, smul_zero, add_zero]
  push_cast
  module

/-- **The commutators of the currents.** On every module of `W_{1+∞}` the conformal modes of the fields of spins one,
two and three satisfy the relations `Yangian.CurrentModes`. -/
theorem currentModes : Yangian.CurrentModes (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) ψ (modeJ ε₁ ε₂ ψ M) (modeL ε₁ ε₂ ψ M)
    (modeV ε₁ ε₂ ψ M) where
  smooth := smooth_modeJ ε₁ ε₂ ψ M
  JJ := lie_modeJ_modeJ ε₁ ε₂ ψ M
  LJ := lie_modeL_modeJ ε₁ ε₂ ψ M
  LL m n hm := by
    have e : (m : R) ^ 3 - m = 0 := by rw [← Int.cast_pow, hm, sub_self]
    rw [lie_modeL_modeL, e, mul_zero, zero_smul, ite_self, add_zero]
  JV := lie_modeJ_modeV ε₁ ε₂ ψ M
  LV := lie_modeL_modeV ε₁ ε₂ ψ M

end W1Infinity.W1Inf
