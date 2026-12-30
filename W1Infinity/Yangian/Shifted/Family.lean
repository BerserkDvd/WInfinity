module

public import W1Infinity.Yangian.Shifted.Raising
public import W1Infinity.Yangian.Axes

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The image of the algebra of M2 branes in the affine Yangian: the family and its first values

Gaiotto and Rapčák (arXiv:2012.04118, (4.1), (4.2), (4.4)) send the generators of the algebra `A` of M2 branes to the
affine Yangian `Y(σ₂, σ₃)` of `gl₁` by `t₀,₀ ↦ ψ₁`, `t₀,ₘ₊₁ ↦ -(1/m!) ad_{f₁}^m f₀` and, up to sign, `t₂,₀ ↦ [e₂, e₁]`.
The relation `[[t₂,₀, t₀,₁], t₀,₁] = 2t₀,₀` fixes the sign. Since `[t₂,₀, t_{n,m+1}] = 2(m+1) t_{n+1,m}` in `A`,
these values determine the image of every generator. This file defines that family and computes its first members. The
family satisfies all relations of `A` (`W1Infinity.Yangian.Shifted.m2Relations`, proved in the other files of this
directory).

## Main definitions

* `vertical σ₂ σ₃ m`: the image of `t₀,ₘ`: `vertical 0 = ψ₁`, `vertical (m+1) = vert m = -(1/m!) ad_{f₁}^m f₀`.
  `W1Infinity.Yangian.w1Mode ε₁ ε₂ m` is `vert (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) m` by definition.
* `energy σ₂ σ₃ = [e₂, e₁]`, the image of `t₂,₀`.
* `m2Mode σ₂ σ₃ = raise R (energy σ₂ σ₃) (vertical σ₂ σ₃)`: the family `u_{n,m}`, with `u₀,ₘ = vertical m` and
  `u_{n+1,m} = [[e₂, e₁], u_{n,m+1}] / (2(m+1))`.

## Main statements

* `psi_central`: `ψ₀` and `ψ₁` are central.
* `vertical_one`, `vertical_two`, `m2Mode_one_zero`: `u₀,₁ = -f₀`, `u₀,₂ = -[f₁, f₀]`, `u₁,₀ = -e₁`.
* `energy_lie_f_one_f_zero`: `[[e₂, e₁], [f₁, f₀]] = 2ψ₂ + σ₃(ψ₀ψ₁ + ψ₁ψ₀)`, so `u₁,₁ = -(2ψ₂ + σ₃(ψ₀ψ₁ + ψ₁ψ₀))/4`.
* `m2Mode_two_zero`: `u₂,₀ = [e₂, e₁]`.
* `m2Seed`: the family satisfies the seed `M2Seed` of `W1Infinity.Yangian.Shifted.Raising` as soon as `ψ₁`, `-f₀`,
  `-[f₁, f₀]` commute with all `vertical n` and `[e₂, e₁]` commutes with all `u_{d,0}`; the three other fields of the
  seed are proved here. The two conditions hold (`W1Infinity.Yangian.Shifted.vertical_comm_all`,
  `W1Infinity.Yangian.Shifted.energy_lie_horizontal`).

## Proofs

Only the relations `ef`, `psipsi`, `psi0_*`, `psi1_*`, `psi2_*` and `psie` (for `ψ₃`) are used. The relation
`[ψ₂, f_j] = -2f_j` gives `[ψ₂, ad_{f₁}^k f₀] = -2(k+1) ad_{f₁}^k f₀`. From `[e₁, f_j] = ψ_{j+1}` and the derivation
property, `[e₁, ad_{f₁}^{k+1} f₀] = -(k+1)(k+2) ad_{f₁}^k f₀`. The brackets of `[e₂, e₁]` with `f₀` and `f₁` are `2e₁`
and `4e₂ + σ₃(ψ₀e₁ + e₁ψ₀)`, by `[e_i, f_j] = ψ_{i+j}` and `[ψ₃, e₁] = 6e₂ + σ₃(ψ₀e₁ + e₁ψ₀)`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

section Family

variable {R : Type*} [CommRing R] [Algebra ℚ R] (σ₂ σ₃ : R)

/-- `-(1/m!) ad_{f₁}^m f₀`, the image of `t₀,ₘ₊₁`. -/
def vert (m : ℕ) : AffineYangian σ₂ σ₃ :=
  -(algebraMap ℚ R ((m.factorial : ℚ)⁻¹) • adIter (f σ₂ σ₃ 1) m (f σ₂ σ₃ 0))

/-- The images of the `t₀,ₘ`: `ψ₁` for `m = 0`, and `vert (m - 1)` for `m ≥ 1`. -/
def vertical : ℕ → AffineYangian σ₂ σ₃
  | 0 => psi σ₂ σ₃ 1
  | m + 1 => vert σ₂ σ₃ m

/-- `[e₂, e₁]`, the image of `t₂,₀`. -/
def energy : AffineYangian σ₂ σ₃ := ⁅e σ₂ σ₃ 2, e σ₂ σ₃ 1⁆

/-- **The family `u_{n,m}`**: the images of the generators `t_{n,m}` of the algebra of M2 branes, obtained from
`u₀,ₘ = vertical m` by raising with `[e₂, e₁]`. -/
def m2Mode : ℕ → ℕ → AffineYangian σ₂ σ₃ := raise R (energy σ₂ σ₃) (vertical σ₂ σ₃)

/-- `w1Mode` of `W1Infinity.Yangian.Axes` is `vert` with the parameters `σ₂ = sigma₂ ε₁ ε₂`,
`σ₃ = sigma₃ ε₁ ε₂`. -/
theorem w1Mode_eq_vert (ε₁ ε₂ : R) (m : ℕ) : w1Mode ε₁ ε₂ m = vert (sigma₂ ε₁ ε₂) (sigma₃ ε₁ ε₂) m := rfl

variable {σ₂ σ₃}

omit [Algebra ℚ R] in
/-- `ψ₀` and `ψ₁` are central. -/
theorem psi_central {n : ℕ} (hn : n ≤ 1) (x : AffineYangian σ₂ σ₃) : ⁅psi σ₂ σ₃ n, x⁆ = 0 := by
  have h := relations σ₂ σ₃
  induction x using AffineYangian.induction with
  | scalar r => rw [Ring.lie_def, Algebra.commutes, sub_self]
  | he j => interval_cases n; exacts [h.psi0_e j, h.psi1_e j]
  | hf j => interval_cases n; exacts [h.psi0_f j, h.psi1_f j]
  | hpsi j => exact h.psipsi n j
  | add x y hx hy => rw [lie_add, hx, hy, add_zero]
  | mul x y hx hy => rw [lie_mul_eq, hx, hy, zero_mul, mul_zero, add_zero]

omit [Algebra ℚ R] in
/-- `[ψ₂, ad_{f₁}^k f₀] = -2(k+1) ad_{f₁}^k f₀`. -/
theorem psi_two_adIter (k : ℕ) : ⁅psi σ₂ σ₃ 2, adIter (f σ₂ σ₃ 1) k (f σ₂ σ₃ 0)⁆ =
    -((2 * ((k : R) + 1)) • adIter (f σ₂ σ₃ 1) k (f σ₂ σ₃ 0)) := by
  have h := relations σ₂ σ₃
  induction k with
  | zero => rw [adIter, h.psi2_f]; simp
  | succ k ih =>
    rw [adIter, leibniz_lie, h.psi2_f, ih, neg_lie, smul_lie, lie_neg, lie_smul]
    push_cast
    module

omit [Algebra ℚ R] in
/-- `[e₁, ad_{f₁}^{k+1} f₀] = -(k+1)(k+2) ad_{f₁}^k f₀`. -/
theorem e_one_adIter (k : ℕ) : ⁅e σ₂ σ₃ 1, adIter (f σ₂ σ₃ 1) (k + 1) (f σ₂ σ₃ 0)⁆ =
    -((((k : R) + 1) * (k + 2)) • adIter (f σ₂ σ₃ 1) k (f σ₂ σ₃ 0)) := by
  have h := relations σ₂ σ₃
  induction k with
  | zero =>
    -- `[e₁, [f₁, f₀]] = [ψ₂, f₀] + [f₁, ψ₁] = -2f₀`
    show ⁅e σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆ = -(((((0 : ℕ) : R) + 1) * (((0 : ℕ) : R) + 2)) • f σ₂ σ₃ 0)
    rw [leibniz_lie, h.ef 1 1, h.ef 1 0, ← lie_skew (f σ₂ σ₃ 1) (psi σ₂ σ₃ (1 + 0)),
      psi_central (n := 1 + 0) (by norm_num), neg_zero, add_zero, show (1 + 1 : ℕ) = 2 from rfl, h.psi2_f]
    norm_num
  | succ k ih =>
    rw [adIter, leibniz_lie, h.ef, psi_two_adIter, ih, lie_neg, lie_smul, ← adIter]
    push_cast
    module

omit [Algebra ℚ R] in
/-- `[[e₂, e₁], f₀] = 2e₁`. -/
theorem energy_lie_f_zero : ⁅energy σ₂ σ₃, f σ₂ σ₃ 0⁆ = (2 : R) • e σ₂ σ₃ 1 := by
  have h := relations σ₂ σ₃
  rw [energy, lie_lie, h.ef, h.ef, ← lie_skew (e σ₂ σ₃ 2), h.psi1_e, ← lie_skew (e σ₂ σ₃ 1), h.psi2_e]
  simp

omit [Algebra ℚ R] in
/-- `[[e₂, e₁], f₁] = 4e₂ + σ₃(ψ₀e₁ + e₁ψ₀)`. -/
theorem energy_lie_f_one :
    ⁅energy σ₂ σ₃, f σ₂ σ₃ 1⁆ = (4 : R) • e σ₂ σ₃ 2 + σ₃ • anti (psi σ₂ σ₃ 0) (e σ₂ σ₃ 1) := by
  have h := relations σ₂ σ₃
  rw [energy, lie_lie, h.ef, h.ef, ← lie_skew (e σ₂ σ₃ 2), h.psi2_e, ← lie_skew (e σ₂ σ₃ 1), h.psi3_e]
  module

omit [Algebra ℚ R] in
/-- `[[e₂, e₁], [f₁, f₀]] = 2ψ₂ + σ₃(ψ₀ψ₁ + ψ₁ψ₀)`. -/
theorem energy_lie_f_one_f_zero : ⁅energy σ₂ σ₃, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆ =
    (2 : R) • psi σ₂ σ₃ 2 + σ₃ • anti (psi σ₂ σ₃ 0) (psi σ₂ σ₃ 1) := by
  have h := relations σ₂ σ₃
  have hf : ⁅anti (psi σ₂ σ₃ 0) (e σ₂ σ₃ 1), f σ₂ σ₃ 0⁆ = anti (psi σ₂ σ₃ 0) (psi σ₂ σ₃ 1) := by
    simp only [anti, add_lie, mul_lie_eq, h.ef, h.psi0_f, zero_mul, mul_zero, add_zero, zero_add]
  rw [leibniz_lie, energy_lie_f_one, energy_lie_f_zero, add_lie, smul_lie, smul_lie, h.ef, hf, lie_smul,
    ← lie_skew (f σ₂ σ₃ 1), h.ef]
  module

/-- `u₀,₁ = -f₀`. -/
theorem vertical_one : vertical σ₂ σ₃ 1 = -f σ₂ σ₃ 0 := by simp [vertical, vert, adIter]

/-- `u₀,₂ = -[f₁, f₀]`. -/
theorem vertical_two : vertical σ₂ σ₃ 2 = -⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆ := by simp [vertical, vert, adIter]

/-- `[ψ₂, v_d] = -2d v_d`: `ψ₂` measures the number of letters `f`. -/
theorem psi_two_vertical (d : ℕ) :
    ⁅psi σ₂ σ₃ 2, vertical σ₂ σ₃ d⁆ = -((2 * (d : R)) • vertical σ₂ σ₃ d) := by
  cases d with
  | zero => rw [vertical, (relations σ₂ σ₃).psipsi]; simp
  | succ d => rw [vertical, vert, lie_neg, lie_smul, psi_two_adIter]; push_cast; module

/-- `(1/(d+1)!) (d+1)(d+2) = (d+2)/d!`. -/
theorem factorial_scalar (d : ℕ) :
    algebraMap ℚ R (((d + 1).factorial : ℚ)⁻¹) * (((d : R) + 1) * ((d : R) + 2)) =
      ((d : R) + 2) * algebraMap ℚ R ((d.factorial : ℚ)⁻¹) := by
  have h1 : (((d : R) + 1) * ((d : R) + 2)) = algebraMap ℚ R (((d : ℚ) + 1) * ((d : ℚ) + 2)) := by
    rw [map_mul, map_add, map_add, map_natCast, map_one, map_ofNat]
  have h2 : ((d : R) + 2) = algebraMap ℚ R ((d : ℚ) + 2) := by rw [map_add, map_natCast, map_ofNat]
  rw [h1, h2, ← map_mul, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- `[[E, v₂], E] = -8E` for `E = [e₂, e₁]`. -/
theorem weight_E_energy :
    ⁅⁅energy σ₂ σ₃, vertical σ₂ σ₃ 2⁆, energy σ₂ σ₃⁆ = -((8 : R) • energy σ₂ σ₃) := by
  have h4 : ⁅psi σ₂ σ₃ 2, energy σ₂ σ₃⁆ = (4 : R) • energy σ₂ σ₃ := by
    rw [energy, leibniz_lie, (relations σ₂ σ₃).psi2_e, (relations σ₂ σ₃).psi2_e, smul_lie, lie_smul]
    module
  have ha : ⁅anti (psi σ₂ σ₃ 0) (psi σ₂ σ₃ 1), energy σ₂ σ₃⁆ = 0 := by
    rw [anti, add_lie, mul_lie_eq, mul_lie_eq, psi_central (by norm_num), psi_central (by norm_num)]
    simp
  rw [vertical_two, lie_neg, energy_lie_f_one_f_zero, neg_lie, add_lie, smul_lie, smul_lie, h4, ha, smul_zero,
    add_zero]
  module

/-- **`u₂,₀ = [e₂, e₁]`.** -/
theorem m2Mode_two_zero : m2Mode σ₂ σ₃ 2 0 = energy σ₂ σ₃ := raise_two_zero_of weight_E_energy

/-- `u₁,₀ = -e₁`. -/
theorem m2Mode_one_zero : m2Mode σ₂ σ₃ 1 0 = -e σ₂ σ₃ 1 := by
  rw [m2Mode, raise, raise_zero, vertical_one, lie_neg, energy_lie_f_zero, smul_neg, smul_smul]
  rw [show ratInv R (2 * (0 + 1)) * (2 : R) = 1 by
    rw [mul_comm]; exact mul_ratInv R (n := 2 * (0 + 1)) (by omega), one_smul]

/-- `[[E, v₂], v_d] = 4d v_d` for `E = [e₂, e₁]`: the field `weight` of `W1Infinity.Yangian.Shifted.M2Seed` for the
family. -/
theorem energy_vertical_two_lie_vertical (d : ℕ) :
    ⁅⁅energy σ₂ σ₃, vertical σ₂ σ₃ 2⁆, vertical σ₂ σ₃ d⁆ = (4 * (d : R)) • vertical σ₂ σ₃ d := by
  have ha : ⁅anti (psi σ₂ σ₃ 0) (psi σ₂ σ₃ 1), vertical σ₂ σ₃ d⁆ = 0 := by
    rw [anti, add_lie, mul_lie_eq, mul_lie_eq, psi_central (by norm_num), psi_central (by norm_num)]
    simp
  rw [vertical_two, lie_neg, energy_lie_f_one_f_zero, neg_lie, add_lie, smul_lie, smul_lie, psi_two_vertical, ha,
    smul_zero, add_zero]
  module

/-- **The seed of the family**: the three fields `weight_E`, `shift`, `weight` of `M2Seed` hold in the affine
Yangian; the two others are the hypotheses. -/
theorem m2Seed (hc : ∀ q, q ≤ 2 → ∀ n, ⁅vertical σ₂ σ₃ q, vertical σ₂ σ₃ n⁆ = 0)
    (ht : ∀ d, ⁅energy σ₂ σ₃, m2Mode σ₂ σ₃ d 0⁆ = 0) : M2Seed R (energy σ₂ σ₃) (vertical σ₂ σ₃) where
  comm := hc
  top := ht
  weight_E := weight_E_energy
  shift d := by
    rw [vertical_one, lie_neg, energy_lie_f_zero, neg_lie, smul_lie]
    cases d with
    | zero =>
      simp only [vertical, vert, adIter, Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul, lie_neg,
        (relations σ₂ σ₃).ef]
      module
    | succ d =>
      rw [vertical, vertical, vert, vert, lie_neg, lie_smul, e_one_adIter, smul_neg, neg_neg, smul_neg, smul_smul,
        factorial_scalar]
      push_cast
      module
  weight := energy_vertical_two_lie_vertical

end Family

end W1Infinity.Yangian.Shifted
