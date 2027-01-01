module

public import VertexAlgebraTools.Modules.ShiftByCurrent
public import W1Infinity.WInfty
public import W1Infinity.Yangian.VertexModules.ModuleModes

import W1Infinity.Yangian.LowRelations
import W1Infinity.Yangian.VertexModules.ModuleCurrents
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The spectral shift

Let `M` be a module of `W1Inf R ε₁ ε₂ ψ`. The module shifted by the current `pJ` (`shiftModule`) is the space `M` with
the fields `Y'(a, z) = Y(Δ(z)a, z)`, where `Δ(z) = exp(p ∑_{n ≥ 1} ((-1)^{n+1}/n) J₍ₙ₎ z⁻ⁿ)`; see `VertexModule.shift`.
This file shows that the shift of the module is the spectral shift `u ↦ u - p` of the affine Yangian, as in Procházka,
arXiv:1512.07178, §2.3. A prime denotes the operators of the shifted module, and `δ = δ_{n,0}`.

* `shift_modeJ`, `shift_modeL`, `shift_modeV`: `J'_n = J_n + pψ δ`, `L'_n = L_n + p J_n + (p²ψ/2) δ`,
  `V'_n = V_n + 2p L_n + p² J_n + (p³ψ/3) δ`.
* `shift_yangianT`: `t' = t + p L₀ + (p²/2 - pσ₃ψ/3) J₀ + p²ψ(p - σ₃ψ)/6`.
* `shift_yangianE`, `shift_yangianF`, `shift_yangianPsi`: `e'_j = ∑_k C(j,k) p^{j-k} e_k`, and the same formula for
  `f'_j` and `ψ'_j`. For the generating functions `e(u) = ∑_j e_j u^{-j-1}`, `f(u)` and `ψ(u)` this means
  `e'(u) = e(u - p)`, `f'(u) = f(u - p)` and `ψ'(u) = ψ(u - p)`.
* `shift_highest`: a highest weight vector of `M` is also a highest weight vector of the shifted module.
* `shift_yangianPsi_apply`: if `ψ_n v = P_n v` for all `n`, then `ψ'_n v = P'_n v` with
  `P'_n = ∑_k C(n,k) p^{n-k} P_k`. The generating function of the `P'_n` is the one of the `P_n` at `u - p`
  (`GeneratingFunctions.psiSeries_shiftSeq`). In particular the shift moves the zeros and the poles of a rational
  function `ψ(u)` by `p` (`GeneratingFunctions.HasDivisor.shiftSeq`).

The proof. The mode `J₍₁₎` maps `V` to `2T`, `T` to `J` and `J` to `ψ|0⟩`, and the modes `J₍ᵢ₎` with `i ≥ 2` annihilate
these vectors. So the recursion for the coefficients of `Δ(z)` gives

    Δ(z)J = J + pψ|0⟩ z⁻¹,    Δ(z)T = T + pJ z⁻¹ + (p²ψ/2)|0⟩ z⁻²,    Δ(z)V = V + 2pT z⁻¹ + p²J z⁻² + (p³ψ/3)|0⟩ z⁻³.

This determines the modes of the shifted module and the operator `t'`. The operators `L₀` and `J₀` commute with `t`, and
`[L₀, e_j] = e_j`, `[L₀, f_j] = -f_j`, `[J₀, e_j] = [J₀, f_j] = 0`. So `[t', e_j] = e_{j+1} + p e_j` and
`-[t', f_j] = f_{j+1} + p f_j`, and the formulas for `e'_j` and `f'_j` follow by induction. No assumption on `σ₃` is
needed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open Finset (range)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SpectralShift

/-! ### The operators `Δ_k` on the fields of spins one, two and three -/

section Fields

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R} (p : R)

/-- The coefficients of `Δ(z) = exp(p ∑_{n ≥ 1} ((-1)^{n+1}/n) J₍ₙ₎ z⁻ⁿ) = ∑_k Δ_k z⁻ᵏ`. -/
local notation "Δ" => shiftCoeff (R := R) (p • J ε₁ ε₂ ψ)

/-- If `J₍ᵢ₎x = 0` for `i ≥ 2`, then `(k+1) Δ_{k+1}x = p Δ_k(J₍₁₎x)`. In the statement this equation is solved for
`Δ_{k+1}x`. -/
theorem shiftCoeff_succ {x y z : W1Inf R ε₁ ε₂ ψ} (h1 : prod (𝕜 := R) 1 (J ε₁ ε₂ ψ) x = y)
    (h2 : ∀ i : ℕ, 2 ≤ i → prod (𝕜 := R) (i : ℤ) (J ε₁ ε₂ ψ) x = 0) {k : ℕ}
    (hz : p • Δ k y = ((k + 1 : ℕ) : R) • z) : Δ (k + 1) x = z := by
  refine (isUnit_natCast_of_pos (R := R) k.succ_pos).smul_left_cancel.mp (Eq.trans ?_ hz)
  rw [ModuleShift.smul_shiftCoeff (ModuleShift.isCurrent_smul p (isCurrent_J ε₁ ε₂ ψ))
    (ModuleShift.prod_zero_smul p (current_zero ε₁ ε₂ ψ)), Finset.sum_eq_single_of_mem (1, k)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_comm 1 k))]
  · rw [Nat.cast_one, map_smul, LinearMap.smul_apply, h1, map_smul]
    norm_num
  · rintro ⟨i, j⟩ hy hne
    have h3 : i + j = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
    rw [map_smul, LinearMap.smul_apply]
    rcases i with _ | _ | i
    · rw [Nat.cast_zero, current_zero, smul_zero, map_zero, smul_zero]
    · obtain rfl : j = k := by omega
      exact absurd rfl hne
    · rw [h2 _ (by omega), smul_zero, map_zero, smul_zero]

/-- `Δ₁J = pψ|0⟩`. -/
theorem shiftCoeff_one_J : Δ 1 (J ε₁ ε₂ ψ) = (p * ψ) • vac (𝕜 := R) := by
  refine shiftCoeff_succ p (k := 0) (current_one ε₁ ε₂ ψ) (isCurrent_J ε₁ ε₂ ψ).ge_two ?_
  rw [ModuleShift.shiftCoeff_zero, zero_add, Nat.cast_one, one_smul, one_apply_eq_self, smul_smul]

/-- `Δ_kJ = 0` for `k ≥ 2`. -/
theorem shiftCoeff_J_of_ge {k : ℕ} (hk : 2 ≤ k) : Δ k (J ε₁ ε₂ ψ) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine shiftCoeff_succ p (current_one ε₁ ε₂ ψ) (isCurrent_J ε₁ ε₂ ψ).ge_two ?_
  rw [map_smul, ModuleShift.shiftCoeff_vac (ModuleShift.isCurrent_smul p (isCurrent_J ε₁ ε₂ ψ))
    (ModuleShift.prod_zero_smul p (current_zero ε₁ ε₂ ψ)) (by omega), smul_zero, smul_zero, smul_zero]

variable (ε₁ ε₂ ψ) in
/-- `J₍ᵢ₎T = 0` for `i ≥ 2`. -/
theorem current_stress_of_ge (i : ℕ) (hi : 2 ≤ i) : prod (𝕜 := R) (i : ℤ) (J ε₁ ε₂ ψ) (stress ε₁ ε₂ ψ) = 0 := by
  obtain rfl | hi := hi.eq_or_lt
  · exact current_two_stress ε₁ ε₂ ψ
  · exact current_of_weight ε₁ ε₂ ψ (d := 2) (by exact_mod_cast stress_mem_wt ε₁ ε₂ ψ) (by exact_mod_cast hi)

/-- `Δ₁T = pJ`. -/
theorem shiftCoeff_one_stress : Δ 1 (stress ε₁ ε₂ ψ) = p • J ε₁ ε₂ ψ := by
  refine shiftCoeff_succ p (k := 0) (current_one_stress ε₁ ε₂ ψ) (current_stress_of_ge ε₁ ε₂ ψ) ?_
  rw [ModuleShift.shiftCoeff_zero, zero_add, Nat.cast_one, one_smul, one_apply_eq_self]

/-- `Δ₂T = (p²ψ/2)|0⟩`. -/
theorem shiftCoeff_two_stress : Δ 2 (stress ε₁ ε₂ ψ) = (ratHalf R * p ^ 2 * ψ) • vac (𝕜 := R) := by
  refine shiftCoeff_succ p (k := 1) (current_one_stress ε₁ ε₂ ψ) (current_stress_of_ge ε₁ ε₂ ψ) ?_
  rw [shiftCoeff_one_J, smul_smul, smul_smul]
  congr 1
  push_cast
  linear_combination (-(p ^ 2 * ψ)) * two_mul_ratHalf (R := R)

/-- `Δ_kT = 0` for `k ≥ 3`. -/
theorem shiftCoeff_stress_of_ge {k : ℕ} (hk : 3 ≤ k) : Δ k (stress ε₁ ε₂ ψ) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine shiftCoeff_succ p (current_one_stress ε₁ ε₂ ψ) (current_stress_of_ge ε₁ ε₂ ψ) ?_
  rw [shiftCoeff_J_of_ge p (by omega), smul_zero, smul_zero]

variable (ε₁ ε₂ ψ) in
/-- `J₍ᵢ₎V = 0` for `i ≥ 2`. -/
theorem current_spin3_of_ge_two (i : ℕ) (hi : 2 ≤ i) : prod (𝕜 := R) (i : ℤ) (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) = 0 := by
  obtain rfl | rfl | hi : i = 2 ∨ i = 3 ∨ 4 ≤ i := by omega
  · exact current_two_spin3 ε₁ ε₂ ψ
  · exact current_three_spin3 ε₁ ε₂ ψ
  · exact current_spin3_of_ge ε₁ ε₂ ψ (by exact_mod_cast hi)

/-- `Δ₁V = 2pT`. -/
theorem shiftCoeff_one_spin3 : Δ 1 (spin3 ε₁ ε₂ ψ) = (2 * p) • stress ε₁ ε₂ ψ := by
  refine shiftCoeff_succ p (k := 0) (current_one_spin3 ε₁ ε₂ ψ) (current_spin3_of_ge_two ε₁ ε₂ ψ) ?_
  rw [ModuleShift.shiftCoeff_zero, zero_add, Nat.cast_one, one_smul, one_apply_eq_self, smul_smul, mul_comm]

/-- `Δ₂V = p²J`. -/
theorem shiftCoeff_two_spin3 : Δ 2 (spin3 ε₁ ε₂ ψ) = p ^ 2 • J ε₁ ε₂ ψ := by
  refine shiftCoeff_succ p (k := 1) (current_one_spin3 ε₁ ε₂ ψ) (current_spin3_of_ge_two ε₁ ε₂ ψ) ?_
  rw [map_smul, shiftCoeff_one_stress, smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- `Δ₃V = (p³ψ/3)|0⟩`. -/
theorem shiftCoeff_three_spin3 : Δ 3 (spin3 ε₁ ε₂ ψ) = (ratThird R * p ^ 3 * ψ) • vac (𝕜 := R) := by
  refine shiftCoeff_succ p (k := 2) (current_one_spin3 ε₁ ε₂ ψ) (current_spin3_of_ge_two ε₁ ε₂ ψ) ?_
  rw [map_smul, shiftCoeff_two_stress, smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  linear_combination (p ^ 3 * ψ) * two_mul_ratHalf (R := R) - (p ^ 3 * ψ) * three_mul_ratThird (R := R)

/-- `Δ_kV = 0` for `k ≥ 4`. -/
theorem shiftCoeff_spin3_of_ge {k : ℕ} (hk : 4 ≤ k) : Δ k (spin3 ε₁ ε₂ ψ) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine shiftCoeff_succ p (current_one_spin3 ε₁ ε₂ ψ) (current_spin3_of_ge_two ε₁ ε₂ ψ) ?_
  rw [map_smul, shiftCoeff_stress_of_ge p (by omega), smul_zero, smul_zero, smul_zero]

/-- `Δ_k` lowers the conformal weight by `k`. -/
theorem shiftCoeff_mem_wt (k : ℕ) {d : ℤ} {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ d) :
    Δ k x ∈ wt R ε₁ ε₂ ψ (d - k) := by
  induction k using Nat.strong_induction_on generalizing d x with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [ModuleShift.shiftCoeff_zero, Nat.cast_zero, sub_zero]
    exact hx
  rw [← Submodule.smul_mem_iff_of_isUnit _ (isUnit_natCast_of_pos (R := R) hk),
    ModuleShift.smul_shiftCoeff (ModuleShift.isCurrent_smul p (isCurrent_J ε₁ ε₂ ψ))
      (ModuleShift.prod_zero_smul p (current_zero ε₁ ε₂ ψ))]
  refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ ?_
  obtain ⟨i, j⟩ := y
  have h1 : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [Nat.cast_zero, ModuleShift.prod_zero_smul p (current_zero ε₁ ε₂ ψ), map_zero]
    exact Submodule.zero_mem _
  · have h2 := ih j (by omega) (prod_mem_wt (Submodule.smul_mem _ p J_mem_wt) hx (i : ℤ))
    have e : 1 + d - (i : ℤ) - 1 - j = d - k := by omega
    rwa [e] at h2

end Fields

/-! ### The binomial theorem for `ad(t + d)` -/

section Shift

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {t d e f : A} {p : R}

/-- If `[d, t] = 0` and `[d, e₀] = p e₀`, then `[d, e_j] = p e_j`. -/
theorem lie_eMode (ht : ⁅d, t⁆ = 0) (he : ⁅d, e⁆ = p • e) (j : ℕ) :
    ⁅d, Yangian.eMode t e j⁆ = p • Yangian.eMode t e j := by
  induction j with
  | zero => exact he
  | succ j ih => rw [Yangian.eMode, leibniz_lie, ht, zero_lie, zero_add, ih, lie_smul]

/-- If `[d, t] = 0` and `[d, e₀] = p e₀`, then `ad(t + d)ʲ e₀ = ∑_k C(j,k) p^{j-k} ad(t)ᵏ e₀`. -/
theorem eMode_add (ht : ⁅d, t⁆ = 0) (he : ⁅d, e⁆ = p • e) (j : ℕ) : Yangian.eMode (t + d) e j =
    ∑ k ∈ range (j + 1), ((j.choose k : R) * p ^ (j - k)) • Yangian.eMode t e k := by
  have hs : ∀ j : ℕ, ∑ k ∈ range (j + 1), ((j.choose k : R) * p ^ (j - k)) • Yangian.eMode t e k =
      ∑ k ∈ range (j + 1), j.choose k • (p ^ (j - k) • Yangian.eMode t e k) := fun j =>
    Finset.sum_congr rfl fun k _ => by rw [mul_smul, Nat.cast_smul_eq_nsmul]
  induction j with
  | zero => simp [Yangian.eMode]
  | succ j ih =>
    rw [Yangian.eMode, ih, hs (j + 1), Finset.sum_choose_succ_nsmul fun k m => p ^ m • Yangian.eMode t e k, lie_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : j + 1 - k = j - k + 1 := Nat.succ_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [lie_smul, add_lie, lie_eMode ht he, mul_smul, Nat.cast_smul_eq_nsmul, hk, pow_succ, mul_smul, Yangian.eMode,
      smul_add, smul_add, add_comm]

/-- If `[d, t] = 0` and `[d, f₀] = -p f₀`, then `(-ad(t + d))ʲ f₀ = ∑_k C(j,k) p^{j-k} (-ad(t))ᵏ f₀`. -/
theorem fMode_add (ht : ⁅d, t⁆ = 0) (hf : ⁅d, f⁆ = -(p • f)) (j : ℕ) : Yangian.fMode (t + d) f j =
    ∑ k ∈ range (j + 1), ((j.choose k : R) * p ^ (j - k)) • Yangian.fMode t f k := by
  have h1 : ⁅-d, -t⁆ = 0 := by rw [neg_lie, lie_neg, ht, neg_zero, neg_zero]
  have h2 : ⁅-d, f⁆ = p • f := by rw [neg_lie, hf, neg_neg]
  simp only [← Yangian.eMode_neg, neg_add]
  exact eMode_add h1 h2 j

end Shift

/-! ### The operator `t` and the generators for shifted modes -/

section Modes

variable {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M] {σ₂ σ₃ ψ p : R}
  {J L V J' L' V' : ℤ → Module.End R M}

/-- The operator `t` for the shifted modes. -/
theorem hamiltonian_shift (h : VertexAlgebraTools.Smooth J) (h' : VertexAlgebraTools.Smooth J')
    (hJ : ∀ n, J' n = J n + (if n = 0 then p * ψ else 0) • (1 : Module.End R M))
    (hL : L' 0 = L 0 + p • J 0 + (ratHalf R * p ^ 2 * ψ) • (1 : Module.End R M))
    (hV : V' 0 = V 0 + (2 * p) • L 0 + p ^ 2 • J 0 + (ratThird R * p ^ 3 * ψ) • (1 : Module.End R M)) :
    Yangian.hamiltonian σ₃ ψ J' L' V' h' = Yangian.hamiltonian σ₃ ψ J L V h + p • L 0 +
      (ratHalf R * p ^ 2 - ratThird R * (p * (σ₃ * ψ))) • J 0 +
      (ratInv R 6 * (p ^ 2 * ψ * (p - σ₃ * ψ))) • (1 : Module.End R M) := by
  have hn : ∀ n : ℤ, n ≠ 0 → J' n = J n := fun n hn => by rw [hJ, ite_eq_right hn, zero_smul, add_zero]
  have hb : Yangian.bilocal J' h' = Yangian.bilocal J h :=
    VertexAlgebraTools.locSum_congr _ _ fun m => by rw [hn _ (by omega), hn _ (by omega)]
  have hq : J' 0 * J' 0 = J 0 * J 0 + (2 * (p * ψ)) • J 0 + (p * ψ) ^ 2 • (1 : Module.End R M) := by
    rw [hJ 0, ite_eq_left rfl]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have h2 := two_mul_ratHalf (R := R)
  have h3 := three_mul_ratThird (R := R)
  have h6 := mul_ratInv R (n := 6) (by norm_num)
  push_cast at h6
  have e2 : ratHalf R = 3 * ratInv R 6 := by linear_combination (-ratHalf R) * h6 + 3 * ratInv R 6 * h2
  have e3 : ratThird R = 2 * ratInv R 6 := by linear_combination (-ratThird R) * h6 + 2 * ratInv R 6 * h3
  rw [Yangian.hamiltonian, Yangian.hamiltonian, hb, hL, hV, hq, e2, e3]
  linear_combination (norm := module) (p * h6) • L 0 + (ratInv R 6 * σ₃ * p * ψ * h6) • J 0 +
    (ratInv R 6 * p ^ 2 * ψ * (p - σ₃ * ψ) * h6) • (1 : Module.End R M)

/-- `L₀`, `J₀` and the constants commute with `t`. -/
theorem lie_hamiltonian (h : Yangian.CurrentModes σ₂ σ₃ ψ J L V) (c r : R) :
    ⁅p • L 0 + c • J 0 + r • (1 : Module.End R M), Yangian.hamiltonian σ₃ ψ J L V h.smooth⁆ = 0 := by
  have hL : ⁅L 0, Yangian.hamiltonian σ₃ ψ J L V h.smooth⁆ = 0 := by
    rw [← lie_skew, h.hamiltonian_lie_L_zero, neg_zero]
  have hJ : ⁅J 0, Yangian.hamiltonian σ₃ ψ J L V h.smooth⁆ = 0 := by
    rw [← lie_skew, h.hamiltonian_lie_J]
    simp
  rw [add_lie, add_lie, smul_lie, smul_lie, smul_lie, hL, hJ, Ring.lie_def, one_mul, mul_one, sub_self]
  simp

/-- `[p L₀ + c J₀ + r, J_n] = -pn J_n`. -/
theorem lie_modeJ (h : Yangian.CurrentModes σ₂ σ₃ ψ J L V) (c r : R) (n : ℤ) :
    ⁅p • L 0 + c • J 0 + r • (1 : Module.End R M), J n⁆ = (-(p * n)) • J n := by
  have hJ : ⁅J 0, J n⁆ = 0 := by rw [h.JJ, Int.cast_zero, zero_mul, zero_smul, ite_self]
  rw [add_lie, add_lie, smul_lie, smul_lie, smul_lie, h.LJ, hJ, Ring.lie_def, one_mul, mul_one, sub_self, zero_add]
  module

/-- The elements `e_j` for the operator `t + p L₀ + c J₀ + r`. -/
theorem eMode_shift (h : Yangian.CurrentModes σ₂ σ₃ ψ J L V) (c r : R) (j : ℕ) :
    Yangian.eMode (Yangian.hamiltonian σ₃ ψ J L V h.smooth + p • L 0 + c • J 0 + r • (1 : Module.End R M)) (J (-1)) j =
      ∑ k ∈ range (j + 1), ((j.choose k : R) * p ^ (j - k)) •
        Yangian.eMode (Yangian.hamiltonian σ₃ ψ J L V h.smooth) (J (-1)) k := by
  rw [add_assoc, add_assoc, ← add_assoc (p • L 0)]
  refine eMode_add (lie_hamiltonian h c r) ((lie_modeJ h c r (-1)).trans ?_) j
  push_cast
  module

/-- The elements `f_j` for the operator `t + p L₀ + c J₀ + r`. -/
theorem fMode_shift (h : Yangian.CurrentModes σ₂ σ₃ ψ J L V) (c r : R) (j : ℕ) :
    Yangian.fMode (Yangian.hamiltonian σ₃ ψ J L V h.smooth + p • L 0 + c • J 0 + r • (1 : Module.End R M)) (-J 1) j =
      ∑ k ∈ range (j + 1), ((j.choose k : R) * p ^ (j - k)) •
        Yangian.fMode (Yangian.hamiltonian σ₃ ψ J L V h.smooth) (-J 1) k := by
  rw [add_assoc, add_assoc, ← add_assoc (p • L 0)]
  refine fMode_add (lie_hamiltonian h c r) ?_ j
  rw [lie_neg, lie_modeJ h]
  push_cast
  module

end Modes

end SpectralShift

open SpectralShift

/-! ### The shifted module and the modes of the currents -/

section Module

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₂ ψ : R) (M : Type*) [AddCommGroup M] [Module R M]
  [VertexModule R (W1Inf R ε₁ ε₂ ψ) M]

/-- **The module shifted by the current `pJ`**: the space `M` with the fields `Y'(a, z) = Y(Δ(z)a, z)`, where
`Δ(z) = exp(p ∑_{n ≥ 1} ((-1)^{n+1}/n) J₍ₙ₎ z⁻ⁿ)` (`VertexModule.shift`).

There are now two module structures on `M`: the given one, which is an instance, and the shifted one, which is a
definition. An operator of the shifted module is written `(letI := shiftModule ε₁ ε₂ ψ M p; modeJ ε₁ ε₂ ψ M n)`. This is
`modeJ ε₁ ε₂ ψ M n` with `shiftModule ε₁ ε₂ ψ M p` in place of the given instance; `letI` leaves no other trace in the
term. Everything outside of the parentheses refers to the given module. A general result, for example
`yangian_relations`, can be applied to the structure `shiftModule ε₁ ε₂ ψ M p`; the theorems of this file then rewrite
the operators of the shifted module in terms of the given ones. -/
@[reducible] def shiftModule (p : R) : VertexModule R (W1Inf R ε₁ ε₂ ψ) M :=
  VertexModule.shift (ModuleShift.isCurrent_smul p (isCurrent_J ε₁ ε₂ ψ))
    (ModuleShift.prod_zero_smul p (current_zero ε₁ ε₂ ψ))
      (ModuleShift.exists_isKilledByModes_smul p (exists_isNil ε₁ ε₂))

/-- The modes of the multiples of the vacuum. -/
theorem SpectralShift.act_smul_vac (c : R) (n : ℤ) :
    VertexModule.act (R := R) (M := M) (n - 1) (c • vac (𝕜 := R) (V := W1Inf R ε₁ ε₂ ψ)) =
      (if n = 0 then c else 0) • (1 : Module.End R M) := by
  rw [map_smul, VertexModule.act_vac]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_left (by omega)]
  · rw [ite_eq_right hn, ite_eq_right (by omega), smul_zero, zero_smul]

/-- **The current on the shifted module**: `J'_n = J_n + pψ δ_{n,0}`. -/
theorem shift_modeJ (p : R) (n : ℤ) : (letI := shiftModule ε₁ ε₂ ψ M p; modeJ ε₁ ε₂ ψ M n) =
    modeJ ε₁ ε₂ ψ M n + (if n = 0 then p * ψ else 0) • (1 : Module.End R M) := by
  refine LinearMap.ext fun v => (VertexModule.shift_act_eq_sum _ _ _ (A := 2)
    (fun k hk => shiftCoeff_J_of_ge p hk) n v).trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one, ModuleShift.shiftCoeff_zero, shiftCoeff_one_J, Nat.cast_one,
    act_smul_vac, Nat.cast_zero, sub_zero]
  rfl

/-- **The stress tensor on the shifted module**: `L'_n = L_n + p J_n + (p²ψ/2) δ_{n,0}`. -/
theorem shift_modeL (p : R) (n : ℤ) : (letI := shiftModule ε₁ ε₂ ψ M p; modeL ε₁ ε₂ ψ M n) =
    modeL ε₁ ε₂ ψ M n + p • modeJ ε₁ ε₂ ψ M n +
      (if n = 0 then ratHalf R * p ^ 2 * ψ else 0) • (1 : Module.End R M) := by
  refine LinearMap.ext fun v => (VertexModule.shift_act_eq_sum _ _ _ (A := 3)
    (fun k hk => shiftCoeff_stress_of_ge p hk) (n + 1) v).trans ?_
  have e1 : n + 1 - ((1 : ℕ) : ℤ) = n := by push_cast; ring
  have e2 : n + 1 - ((2 : ℕ) : ℤ) = n - 1 := by push_cast; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, ModuleShift.shiftCoeff_zero,
    shiftCoeff_one_stress, shiftCoeff_two_stress, e1, e2, act_smul_vac, map_smul, Nat.cast_zero, sub_zero]
  rfl

/-- **The field of spin three on the shifted module**: `V'_n = V_n + 2p L_n + p² J_n + (p³ψ/3) δ_{n,0}`. -/
theorem shift_modeV (p : R) (n : ℤ) : (letI := shiftModule ε₁ ε₂ ψ M p; modeV ε₁ ε₂ ψ M n) =
    modeV ε₁ ε₂ ψ M n + (2 * p) • modeL ε₁ ε₂ ψ M n + p ^ 2 • modeJ ε₁ ε₂ ψ M n +
      (if n = 0 then ratThird R * p ^ 3 * ψ else 0) • (1 : Module.End R M) := by
  refine LinearMap.ext fun v => (VertexModule.shift_act_eq_sum _ _ _ (A := 4)
    (fun k hk => shiftCoeff_spin3_of_ge p hk) (n + 2) v).trans ?_
  have e1 : n + 2 - ((1 : ℕ) : ℤ) = n + 1 := by push_cast; ring
  have e2 : n + 2 - ((2 : ℕ) : ℤ) = n := by push_cast; ring
  have e3 : n + 2 - ((3 : ℕ) : ℤ) = n - 1 := by push_cast; ring
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ModuleShift.shiftCoeff_zero, shiftCoeff_one_spin3, shiftCoeff_two_spin3, shiftCoeff_three_spin3, e1, e2, e3,
    act_smul_vac, map_smul, map_smul, Nat.cast_zero, sub_zero]
  rfl

/-! ### The generators of the affine Yangian -/

/-- **The operator `t` on the shifted module**: `t' = t + p L₀ + (p²/2 - pσ₃ψ/3) J₀ + p²ψ(p - σ₃ψ)/6`. -/
theorem shift_yangianT (p : R) : (letI := shiftModule ε₁ ε₂ ψ M p; yangianT ε₁ ε₂ ψ M) =
    yangianT ε₁ ε₂ ψ M + p • modeL ε₁ ε₂ ψ M 0 +
      (ratHalf R * p ^ 2 - ratThird R * (p * (sigma₃ ε₁ ε₂ * ψ))) • modeJ ε₁ ε₂ ψ M 0 +
      (ratInv R 6 * (p ^ 2 * ψ * (p - sigma₃ ε₁ ε₂ * ψ))) • (1 : Module.End R M) :=
  hamiltonian_shift _ _ (shift_modeJ ε₁ ε₂ ψ M p) (shift_modeL ε₁ ε₂ ψ M p 0) (shift_modeV ε₁ ε₂ ψ M p 0)

/-- **The spectral shift of the `e_j`**: `e'_j = ∑_k C(j,k) p^{j-k} e_k`, that is `e'(u) = e(u - p)`. -/
theorem shift_yangianE (p : R) (j : ℕ) : (letI := shiftModule ε₁ ε₂ ψ M p; yangianE ε₁ ε₂ ψ M j) =
    ∑ k ∈ range (j + 1), ((j.choose k : R) * p ^ (j - k)) • yangianE ε₁ ε₂ ψ M k := by
  rw [yangianE, shift_yangianT, shift_modeJ, ite_eq_right (by norm_num), zero_smul, add_zero]
  exact eMode_shift (currentModes ε₁ ε₂ ψ M) _ _ j

/-- **The spectral shift of the `f_j`**: `f'_j = ∑_k C(j,k) p^{j-k} f_k`, that is `f'(u) = f(u - p)`. -/
theorem shift_yangianF (p : R) (j : ℕ) : (letI := shiftModule ε₁ ε₂ ψ M p; yangianF ε₁ ε₂ ψ M j) =
    ∑ k ∈ range (j + 1), ((j.choose k : R) * p ^ (j - k)) • yangianF ε₁ ε₂ ψ M k := by
  rw [yangianF, shift_yangianT, shift_modeJ, ite_eq_right (by norm_num), zero_smul, add_zero]
  exact fMode_shift (currentModes ε₁ ε₂ ψ M) _ _ j

/-- **The spectral shift of the `ψ_n`**: `ψ'_n = ∑_k C(n,k) p^{n-k} ψ_k`, that is `ψ'(u) = ψ(u - p)`. -/
theorem shift_yangianPsi (p : R) (n : ℕ) : (letI := shiftModule ε₁ ε₂ ψ M p; yangianPsi ε₁ ε₂ ψ M n) =
    ∑ k ∈ range (n + 1), ((n.choose k : R) * p ^ (n - k)) • yangianPsi ε₁ ε₂ ψ M k := by
  have h : ∀ k, yangianPsi ε₁ ε₂ ψ M k = ⁅yangianE ε₁ ε₂ ψ M k, yangianF ε₁ ε₂ ψ M 0⁆ := fun _ => rfl
  change (letI := shiftModule ε₁ ε₂ ψ M p; ⁅yangianE ε₁ ε₂ ψ M n, yangianF ε₁ ε₂ ψ M 0⁆) = _
  simp only [shift_yangianE, shift_yangianF, sum_lie, smul_lie, h, zero_add, Finset.sum_range_one, Nat.choose_self,
    Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul]

/-! ### Highest weight vectors -/

variable {M} {v : M}

/-- If the modes `x_n = x₍ₙ₊d₋₁₎` with `n > 0` of all states `x` of all weights `d` annihilate `v`, then the same holds
on the shifted module. -/
theorem shift_raise (p : R)
    (h : ∀ (d : ℤ), ∀ x ∈ wt R ε₁ ε₂ ψ d, ∀ n : ℤ, 0 < n → VertexModule.act (R := R) (n + d - 1) x v = 0) :
    ∀ (d : ℤ), ∀ x ∈ wt R ε₁ ε₂ ψ d, ∀ n : ℤ, 0 < n → (shiftModule ε₁ ε₂ ψ M p).act (n + d - 1) x v = 0 := by
  refine fun d x hx n hn => finiteSum_eq_zero fun k => ?_
  have h1 := h _ _ (shiftCoeff_mem_wt p k hx) n hn
  rwa [show n + (d - k) - 1 = n + d - 1 - k by ring] at h1

/-- If the zero modes `x₀ = x₍d₋₁₎` of all states `x` of all weights `d` map `v` to multiples of `v`, then the same
holds on the shifted module. -/
theorem shift_zeroMode (p : R)
    (h : ∀ (d : ℤ), ∀ x ∈ wt R ε₁ ε₂ ψ d, ∃ c : R, VertexModule.act (R := R) (d - 1) x v = c • v) :
    ∀ (d : ℤ), ∀ x ∈ wt R ε₁ ε₂ ψ d, ∃ c : R, (shiftModule ε₁ ε₂ ψ M p).act (d - 1) x v = c • v := by
  intro d x hx
  have h1 : ∀ k : ℕ, ∃ c : R,
      VertexModule.act (R := R) (d - 1 - k) (shiftCoeff (R := R) (p • J ε₁ ε₂ ψ) k x) v = c • v := fun k => by
    have h2 := h _ _ (shiftCoeff_mem_wt p k hx)
    rwa [show d - k - 1 = d - 1 - k by ring] at h2
  choose c hc using h1
  obtain ⟨N, hN⟩ := ModuleShift.exists_shiftCoeff (ModuleShift.isCurrent_smul p (isCurrent_J ε₁ ε₂ ψ))
    (ModuleShift.prod_zero_smul p (current_zero ε₁ ε₂ ψ))
      (ModuleShift.exists_isKilledByModes_smul p (exists_isNil ε₁ ε₂)) x
  refine ⟨∑ k ∈ range N, c k, (VertexModule.shift_act_eq_sum _ _ _ hN (d - 1) v).trans ?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => hc k

/-- **Highest weight vectors stay highest weight vectors.** Let `x_n = x₍ₙ₊d₋₁₎` be the modes of a state `x` of weight
`d`. If `x_n v = 0` for `n > 0` and `x₀ v` is a multiple of `v`, for all homogeneous states `x`, then the same holds on
the shifted module. The reason is that `Δ_k` lowers the weight by `k`. -/
theorem shift_highest (p : R)
    (h : ∀ (d : ℤ), ∀ x ∈ wt R ε₁ ε₂ ψ d, (∀ n : ℤ, 0 < n → VertexModule.act (R := R) (n + d - 1) x v = 0) ∧
      ∃ c : R, VertexModule.act (R := R) (d - 1) x v = c • v) :
    ∀ (d : ℤ), ∀ x ∈ wt R ε₁ ε₂ ψ d, (∀ n : ℤ, 0 < n → (shiftModule ε₁ ε₂ ψ M p).act (n + d - 1) x v = 0) ∧
      ∃ c : R, (shiftModule ε₁ ε₂ ψ M p).act (d - 1) x v = c • v := fun d x hx =>
  ⟨shift_raise ε₁ ε₂ ψ p (fun d x hx => (h d x hx).1) d x hx,
    shift_zeroMode ε₁ ε₂ ψ p (fun d x hx => (h d x hx).2) d x hx⟩

/-- **The eigenvalues of the `ψ_n` on the shifted module**: if `ψ_n v = P_n v` for all `n`, then `ψ'_n v = P'_n v` with
`P'_n = ∑_k C(n,k) p^{n-k} P_k`. -/
theorem shift_yangianPsi_apply (p : R) {P : ℕ → R} (hP : ∀ n, yangianPsi ε₁ ε₂ ψ M n v = P n • v) (n : ℕ) :
    (letI := shiftModule ε₁ ε₂ ψ M p; yangianPsi ε₁ ε₂ ψ M n) v =
      (∑ k ∈ range (n + 1), (n.choose k : R) * p ^ (n - k) * P k) • v := by
  rw [shift_yangianPsi, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [LinearMap.smul_apply, hP, smul_smul]

end Module

end W1Infinity.W1Inf
