module

public import W1Infinity.Yangian.Shifted.VerticalShift
public import W1Infinity.Yangian.Shifted.SerreLetters
public import W1Infinity.Yangian.Shifted.FourLetters

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The bracket of `ψ₄` with the vertical modes

Write `F_m = ad_{f₁}^m f₀`, so that the image of the generator `t₀,ₘ₊₁` of the algebra of M2 branes is
`u₀,ₘ₊₁ = -F_m/m!`, and let `t = (ψ₃ - σ₃ψ₀ψ₂)/6` (`shiftElt`), with `[t, f_j] = -f_{j+1}`. This file proves
`PsiFourVertical` of `W1Infinity.Yangian.Shifted.Cubic` for all `n`: with `N = n + 1`,
`N[ψ₄, u₀,N] = -12[t, [t, u₀,N]] + 6Nσ₃ψ₀[t, u₀,N] + N²(N²+1)σ₂u₀,N - 2N²σ₃ψ₁u₀,N - 6Nσ₃ ∑_{i=0}^{N} i(N-i) u₀,ᵢu₀,N₋ᵢ`.
With `W1Infinity.Yangian.Shifted.shiftVertical` it gives the cubic relations of the algebra of M2 branes for the
family (`W1Infinity.Yangian.Shifted.cubic_of_vertical`).

## Main statements

* `four_shiftElt_lie_shiftElt_lie_adIter`: `4[t, [t, F_{m+3}]]` as a combination of
  `ad_{f₁}^{m+2} [f₃, f₀]`, `ad_{f₁}^{m+1} [f₂, [f₂, f₀]]` and `ad_{f₁}^m [[f₁, f₂], [f₂, f₀]]`.
* `psi_four_lie_adIter`: `[ψ₄, F_{m+2}]` as a combination of `ad_{f₁}^{m+1} [f₃, f₀]`, `ad_{f₁}^m [f₂, [f₂, f₀]]`,
  `ψ₀[t, F_{m+2}]`, `F_{m+2}` and `ψ₁F_{m+2}`.
* `adIter_f_three_f_zero`: `ad_{f₁}^{k+1} [f₃, f₀] = -σ₂ F_{k+2} - σ₃ ad_{f₁}^{k+1} (f₀²)`, from the relation `ff` at
  `(0, 0)`.
* `psi_four_lie_adIter_add_three`: the identity for `F_M`, `M ≥ 3`, with the products written as
  `ad_{f₁}^{M-1}(f₀²)` and `ad_{f₁}^{M-3}([f₁, f₀]²)`.
* `f_one_lie_vertical`, `f_one_lie_prodSum`, `adIter_f_zero_mul_f_zero`, `adIter_F_one_mul_F_one`,
  `products_vertical`: these products as sums `∑ w(k) u₀,ₖu₀,N₋ₖ`.
* `psiFourVertical`: **`PsiFourVertical σ₂ σ₃` holds.**

## Proof

Let `φ = ad f₁`, `X = [f₂, f₀]`, `Y = [f₃, f₀]`, `Z = [f₂, [f₂, f₀]]`, `W = [[f₁, f₂], [f₂, f₀]]`. The bracket of `t`
with `φ^{m+1} y` is `-[f₂, φ^m y] + φ[t, φ^m y]`, and that of `ψ₄` with `F_{m+1}` is
`-12[f₃, F_m] - 6σ₃ψ₀[f₂, F_m] + 2(σ₂ - σ₃ψ₁)F_{m+1} + φ[ψ₄, F_m]`. With the closed forms of the brackets of `f₂` and
`f₃` with `F_m` and `φ^m X` (`W1Infinity.Yangian.Shifted.SerreLetters`, which uses only the Serre relations), and
`2[t, F_{k+1}] = -(k+1)(k+2) φ^k X`, induction gives the closed forms of `[t, [t, F_M]]` and `[ψ₄, F_M]`. In the
identity for `F_M` the coefficients of `φ^{M-2} Z` and `φ^{M-3} W` are in the ratio `2 : 3`. The relation `ff` at
`(0, 0)` turns `φ^{M-1} Y` into `-σ₂F_M - σ₃φ^{M-1}(f₀²)`, and the four-letter relation
`2φZ + 3W + σ₂F₃ + 6σ₃[f₁, f₀]² = 0` (`W1Infinity.Yangian.Shifted.four_letter_relation`) turns
`2φ^{M-2}Z + 3φ^{M-3}W` into `-σ₂F_M - 6σ₃φ^{M-3}([f₁, f₀]²)`; the remaining coefficient of `σ₂F_M` vanishes. The
products: `[f₁, u₀,ₖ] = k u₀,ₖ₊₁`, so `φ` acts on `∑ w(k) u₀,ₖu₀,N₋ₖ` by the Leibniz rule; this gives
`φ^j(f₀²) = j! ∑_{k=1}^{j+1} u₀,ₖu₀,ⱼ₊₂₋ₖ` and `φ^j([f₁, f₀]²) = j! ∑_k (k-1)(j+3-k) u₀,ₖu₀,ⱼ₊₄₋ₖ`, and with
`k(M+1-k) = M + (k-1)(M-k)` the products combine into the sum of `PsiFourVertical`. The cases `n = 1, 2` are the
relation `ff` at `(0, 0)` and its bracket with `f₁`; the case `n = 0` is
`W1Infinity.Yangian.Shifted.psiFourVertical_zero`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open W1Infinity.Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ₂ σ₃ : R}

local notation "𝐞" => e σ₂ σ₃
local notation "𝐟" => f σ₂ σ₃
local notation "𝛙" => psi σ₂ σ₃
local notation "𝐯" => vertical σ₂ σ₃
local notation "𝐭" => shiftElt σ₂ σ₃
local notation "𝛗" => adIter (f σ₂ σ₃ 1)

section ClosedForms

/-- `2[t, F_{k+1}] = -(k+1)(k+2) ad_{f₁}^k [f₂, f₀]` for `F_m = ad_{f₁}^m f₀`. -/
theorem two_shiftElt_lie_adIter_eq (k : ℕ) :
    (2 : R) • ⁅𝐭, 𝛗 (k + 1) (𝐟 0)⁆ = (-(((k : R) + 1) * ((k : R) + 2))) • 𝛗 k ⁅𝐟 2, 𝐟 0⁆ := by
  rw [two_shiftElt_lie_adIter, (isSerre_f σ₂ σ₃).lie_two_adIter_eq, smul_smul]
  congr 1
  ring

/-- `[t, [f₂, f₀]] = -[f₃, f₀] + [f₁, f₂]`. -/
theorem shiftElt_lie_f_two_f_zero : ⁅𝐭, ⁅𝐟 2, 𝐟 0⁆⁆ = -⁅𝐟 3, 𝐟 0⁆ + ⁅𝐟 1, 𝐟 2⁆ := by
  rw [leibniz_lie, shiftElt_lie_f, shiftElt_lie_f, neg_lie, lie_neg, ← lie_skew (𝐟 1) (𝐟 2)]

/-- `[t, [f₁, [f₂, f₀]]] = -[f₁, [f₃, f₀]] - [f₂, [f₂, f₀]]`. -/
theorem shiftElt_lie_adIter_one_f_two_f_zero :
    ⁅𝐭, 𝛗 1 ⁅𝐟 2, 𝐟 0⁆⁆ = -𝛗 1 ⁅𝐟 3, 𝐟 0⁆ - ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆ := by
  rw [shiftElt_lie_adIter_succ, show 𝛗 0 ⁅𝐟 2, 𝐟 0⁆ = ⁅𝐟 2, 𝐟 0⁆ from rfl, shiftElt_lie_f_two_f_zero, lie_add,
    lie_neg, (isSerre_f σ₂ σ₃).lie_one_lie_one_two, add_zero, show 𝛗 1 ⁅𝐟 3, 𝐟 0⁆ = ⁅𝐟 1, ⁅𝐟 3, 𝐟 0⁆⁆ from rfl]
  abel

/-- **`2[t, ad_{f₁}^{m+2} [f₂, f₀]] = -2 ad_{f₁}^{m+2} [f₃, f₀] - 2(m+2) ad_{f₁}^{m+1} [f₂, [f₂, f₀]] +
(m+1)(m+2) ad_{f₁}^m [[f₁, f₂], [f₂, f₀]]`**. -/
theorem two_shiftElt_lie_adIter_f_two_f_zero (m : ℕ) :
    (2 : R) • ⁅𝐭, 𝛗 (m + 2) ⁅𝐟 2, 𝐟 0⁆⁆ = (-2 : R) • 𝛗 (m + 2) ⁅𝐟 3, 𝐟 0⁆ +
      (-(2 * ((m : R) + 2))) • 𝛗 (m + 1) ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆ +
      (((m : R) + 1) * ((m : R) + 2)) • 𝛗 m ⁅⁅𝐟 1, 𝐟 2⁆, ⁅𝐟 2, 𝐟 0⁆⁆ := by
  have hS := isSerre_f σ₂ σ₃
  induction m with
  | zero =>
    have h2 := hS.lie_two_adIter_succ ⁅𝐟 2, 𝐟 0⁆ 0
    rw [shiftElt_lie_adIter_succ, h2, shiftElt_lie_adIter_one_f_two_f_zero]
    simp only [adIter, Nat.cast_zero, zero_add, lie_sub, lie_neg]
    module
  | succ m ih =>
    have h2 := hS.lie_two_adIter_succ ⁅𝐟 2, 𝐟 0⁆ (m + 1)
    rw [shiftElt_lie_adIter_succ, smul_add, ← lie_smul, ih, h2]
    simp only [lie_add, lie_smul, show ∀ k (y : AffineYangian σ₂ σ₃), ⁅𝐟 1, 𝛗 k y⁆ = 𝛗 (k + 1) y from
      fun _ _ => rfl]
    push_cast
    module

/-- **`4[t, [t, F_{m+3}]] = (m+3)(m+4) (2 ad_{f₁}^{m+2} [f₃, f₀] + 2(m+2) ad_{f₁}^{m+1} [f₂, [f₂, f₀]] -
(m+1)(m+2) ad_{f₁}^m [[f₁, f₂], [f₂, f₀]])`** for `F_k = ad_{f₁}^k f₀`. -/
theorem four_shiftElt_lie_shiftElt_lie_adIter (m : ℕ) :
    (4 : R) • ⁅𝐭, ⁅𝐭, 𝛗 (m + 3) (𝐟 0)⁆⁆ = (((m : R) + 3) * ((m : R) + 4)) •
      ((2 : R) • 𝛗 (m + 2) ⁅𝐟 3, 𝐟 0⁆ + (2 * ((m : R) + 2)) • 𝛗 (m + 1) ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆ +
        (-(((m : R) + 1) * ((m : R) + 2))) • 𝛗 m ⁅⁅𝐟 1, 𝐟 2⁆, ⁅𝐟 2, 𝐟 0⁆⁆) := by
  have h1 := two_shiftElt_lie_adIter_eq (σ₂ := σ₂) (σ₃ := σ₃) (m + 2)
  have h2 := two_shiftElt_lie_adIter_f_two_f_zero (σ₂ := σ₂) (σ₃ := σ₃) m
  rw [show (4 : R) = 2 * 2 by norm_num, mul_smul, ← lie_smul, h1, lie_smul, smul_comm, h2]
  push_cast
  module

omit [Algebra ℚ R] in
/-- The bracket of `ψ₄` with `F_{k+1} = [f₁, F_k]`, for `F_m = ad_{f₁}^m f₀`. -/
theorem psi_four_lie_adIter_succ (k : ℕ) : ⁅𝛙 4, 𝛗 (k + 1) (𝐟 0)⁆ = (-12 : R) • ⁅𝐟 3, 𝛗 k (𝐟 0)⁆ +
    (-6 * σ₃) • (𝛙 0 * ⁅𝐟 2, 𝛗 k (𝐟 0)⁆) + (2 * σ₂) • 𝛗 (k + 1) (𝐟 0) +
    (-2 * σ₃) • (𝛙 1 * 𝛗 (k + 1) (𝐟 0)) + ⁅𝐟 1, ⁅𝛙 4, 𝛗 k (𝐟 0)⁆⁆ := by
  rw [adIter, leibniz_lie, psi_four_lie_f]
  simp only [add_lie, smul_lie, psi_zero_mul_lie, psi_one_mul_lie]

/-- `[t, F₂] = -3[f₁, [f₂, f₀]]`. -/
private theorem shiftElt_lie_F2 : ⁅𝐭, 𝛗 2 (𝐟 0)⁆ = (-3 : R) • ⁅𝐟 1, ⁅𝐟 2, 𝐟 0⁆⁆ := by
  have h := two_shiftElt_lie_adIter_eq (σ₂ := σ₂) (σ₃ := σ₃) 1
  refine eq_of_natCast_smul_eq (R := R) (n := 2) (by norm_num) ?_
  push_cast
  rw [h]
  simp only [adIter]
  module

/-- `[ψ₄, F₂] = -36[f₁, [f₃, f₀]] - 12[f₂, [f₂, f₀]] - 18σ₃ψ₀[f₁, [f₂, f₀]] + 6σ₂F₂ - 6σ₃ψ₁F₂`. -/
private theorem psi_four_lie_F2 : ⁅𝛙 4, 𝛗 2 (𝐟 0)⁆ = (-36 : R) • ⁅𝐟 1, ⁅𝐟 3, 𝐟 0⁆⁆ +
    (-12 : R) • ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆ + (-18 * σ₃) • (𝛙 0 * ⁅𝐟 1, ⁅𝐟 2, 𝐟 0⁆⁆) + (6 * σ₂) • 𝛗 2 (𝐟 0) +
    (-6 * σ₃) • (𝛙 1 * 𝛗 2 (𝐟 0)) := by
  have hS := isSerre_f σ₂ σ₃
  have h3 := hS.two_lie_three_adIter 0
  have h2 := hS.lie_two_adIter_eq 1
  rw [psi_four_lie_adIter_succ, psi_four_lie_adIter_succ, show 𝛗 0 (𝐟 0) = 𝐟 0 from rfl, psi_four_lie_f]
  simp only [adIter, Nat.cast_zero, Nat.cast_one, zero_add, lie_add, lie_smul, lie_psi_zero_mul, lie_psi_one_mul,
    lie_self, mul_zero, smul_zero, add_zero, hS.lie_one_lie_one_two] at h3 h2 ⊢
  rw [h2]
  simp only [mul_smul_comm]
  linear_combination (norm := module) (-6 : R) • h3

/-- **`[ψ₄, F_{m+2}] = -2(3(m+2)(m+3) ad_{f₁}^{m+1} [f₃, f₀] + (m+1)(m+2)(m+3) ad_{f₁}^m [f₂, [f₂, f₀]]) +
6σ₃ψ₀[t, F_{m+2}] + 2(m+3)(σ₂ - σ₃ψ₁)F_{m+2}`** for `F_k = ad_{f₁}^k f₀`. -/
theorem psi_four_lie_adIter (m : ℕ) : ⁅𝛙 4, 𝛗 (m + 2) (𝐟 0)⁆ =
    (-2 : R) • ((3 * ((m : R) + 2) * ((m : R) + 3)) • 𝛗 (m + 1) ⁅𝐟 3, 𝐟 0⁆ +
      (((m : R) + 1) * ((m : R) + 2) * ((m : R) + 3)) • 𝛗 m ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆) +
    (6 * σ₃) • (𝛙 0 * ⁅𝐭, 𝛗 (m + 2) (𝐟 0)⁆) + (2 * ((m : R) + 3) * σ₂) • 𝛗 (m + 2) (𝐟 0) +
    (-2 * ((m : R) + 3) * σ₃) • (𝛙 1 * 𝛗 (m + 2) (𝐟 0)) := by
  have hS := isSerre_f σ₂ σ₃
  have hφ : ∀ k (y : AffineYangian σ₂ σ₃), ⁅𝐟 1, 𝛗 k y⁆ = 𝛗 (k + 1) y := fun _ _ => rfl
  induction m with
  | zero =>
    have hT2 := shiftElt_lie_F2 (σ₂ := σ₂) (σ₃ := σ₃)
    rw [show (0 + 2 : ℕ) = 2 from rfl, psi_four_lie_F2, hT2]
    simp only [adIter, Nat.cast_zero, zero_add, mul_smul_comm]
    module
  | succ m ih =>
    have h3 := hS.two_lie_three_adIter (m + 1)
    have ht : 𝛙 0 * ⁅𝐭, 𝛗 (m + 3) (𝐟 0)⁆ = -(𝛙 0 * ⁅𝐟 2, 𝛗 (m + 2) (𝐟 0)⁆) +
        𝛙 0 * ⁅𝐟 1, ⁅𝐭, 𝛗 (m + 2) (𝐟 0)⁆⁆ := by
      rw [shiftElt_lie_adIter_succ (𝐟 0) (m + 2), mul_add, mul_neg]
    simp only [show m + 1 + 1 = m + 2 from rfl] at h3
    rw [show m + 1 + 2 = m + 3 from rfl, psi_four_lie_adIter_succ, ih]
    simp only [lie_add, lie_smul, lie_psi_zero_mul, lie_psi_one_mul, hφ]
    push_cast at h3 ⊢
    linear_combination (norm := module) (-6 : R) • h3 + (-6 * σ₃) • ht

/-- `ad_{f₁}^{k+1} [f₃, f₀] = -σ₂ F_{k+2} - σ₃ ad_{f₁}^{k+1} (f₀²)`, from the relation `ff` at `(0, 0)`. -/
theorem adIter_f_three_f_zero (k : ℕ) :
    𝛗 (k + 1) ⁅𝐟 3, 𝐟 0⁆ = (-σ₂) • 𝛗 (k + 2) (𝐟 0) + (-σ₃) • 𝛗 (k + 1) (𝐟 0 * 𝐟 0) := by
  have hS := isSerre_f σ₂ σ₃
  have h := congrArg (𝛗 (k + 1)) (ff_zero_zero (σ₂ := σ₂) (σ₃ := σ₃))
  simp only [adIter_add, adIter_smul, adIter_zero_right] at h
  have h21 : 𝛗 (k + 1) ⁅𝐟 2, 𝐟 1⁆ = 0 := by
    rw [adIter_succ', ← lie_skew (𝐟 2) (𝐟 1), lie_neg, hS.lie_one_lie_one_two, neg_zero, adIter_zero_right]
  have hF : 𝛗 (k + 1) ⁅𝐟 1, 𝐟 0⁆ = 𝛗 (k + 2) (𝐟 0) := adIter_adIter (𝐟 1) (𝐟 0) (k + 1) 1
  rw [h21, hF] at h
  refine eq_of_natCast_smul_eq (R := R) (n := 2) (by norm_num) ?_
  push_cast
  linear_combination (norm := module) h

/-- `2 ad_{f₁}^{m+1} [f₂, [f₂, f₀]] + 3 ad_{f₁}^m [[f₁, f₂], [f₂, f₀]] + σ₂ F_{m+3} + 6σ₃ ad_{f₁}^m ([f₁, f₀]²) = 0`:
`four_letter_relation` under `ad_{f₁}^m`. -/
theorem adIter_four_letter (m : ℕ) : (2 : R) • 𝛗 (m + 1) ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆ +
    (3 : R) • 𝛗 m ⁅⁅𝐟 1, 𝐟 2⁆, ⁅𝐟 2, 𝐟 0⁆⁆ + σ₂ • 𝛗 (m + 3) (𝐟 0) +
    (6 * σ₃) • 𝛗 m (⁅𝐟 1, 𝐟 0⁆ * ⁅𝐟 1, 𝐟 0⁆) = 0 := by
  have h := congrArg (𝛗 m) (four_letter_relation (σ₂ := σ₂) (σ₃ := σ₃))
  simp only [adIter_add, adIter_smul, adIter_zero_right, ← adIter_succ', adIter_adIter] at h
  exact h

/-- **The bracket of `ψ₄` with `F_M`, `M = m + 3`**, for `F_k = ad_{f₁}^k f₀`:
`(M+1)[ψ₄, F_M] = -12[t, [t, F_M]] + 6(M+1)σ₃ψ₀[t, F_M] + (M+1)²((M+1)²+1)σ₂F_M - 2(M+1)²σ₃ψ₁F_M +
6σ₃(M²(M+1) ad_{f₁}^{M-1}(f₀²) + (M+1)M(M-1)(M-2) ad_{f₁}^{M-3}([f₁, f₀]²))`. -/
theorem psi_four_lie_adIter_add_three (m : ℕ) : ((m : R) + 4) • ⁅𝛙 4, 𝛗 (m + 3) (𝐟 0)⁆ =
    (-12 : R) • ⁅𝐭, ⁅𝐭, 𝛗 (m + 3) (𝐟 0)⁆⁆ + (6 * ((m : R) + 4) * σ₃) • (𝛙 0 * ⁅𝐭, 𝛗 (m + 3) (𝐟 0)⁆) +
    (((m : R) + 4) ^ 2 * (((m : R) + 4) ^ 2 + 1) * σ₂) • 𝛗 (m + 3) (𝐟 0) +
    (-2 * ((m : R) + 4) ^ 2 * σ₃) • (𝛙 1 * 𝛗 (m + 3) (𝐟 0)) +
    (6 * σ₃) • ((((m : R) + 3) ^ 2 * ((m : R) + 4)) • 𝛗 (m + 2) (𝐟 0 * 𝐟 0) +
      (((m : R) + 1) * ((m : R) + 2) * ((m : R) + 3) * ((m : R) + 4)) • 𝛗 m (⁅𝐟 1, 𝐟 0⁆ * ⁅𝐟 1, 𝐟 0⁆)) := by
  have hψ := psi_four_lie_adIter (σ₂ := σ₂) (σ₃ := σ₃) (m + 1)
  have htt := four_shiftElt_lie_shiftElt_lie_adIter (σ₂ := σ₂) (σ₃ := σ₃) m
  have hY := adIter_f_three_f_zero (σ₂ := σ₂) (σ₃ := σ₃) (m + 1)
  have hX := adIter_four_letter (σ₂ := σ₂) (σ₃ := σ₃) m
  simp only [show m + 1 + 2 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl] at hψ hY
  push_cast at hψ
  linear_combination (norm := module) ((m : R) + 4) • hψ + (3 : R) • htt +
    (-6 * ((m : R) + 3) ^ 2 * ((m : R) + 4)) • hY +
    (-(((m : R) + 1) * ((m : R) + 2) * ((m : R) + 3) * ((m : R) + 4))) • hX

end ClosedForms

section Products

/-- `[f₁, u₀,ₖ] = k u₀,ₖ₊₁`: the letter `f₁` raises the vertical modes. -/
theorem f_one_lie_vertical (k : ℕ) : ⁅𝐟 1, 𝐯 k⁆ = (k : R) • 𝐯 (k + 1) := by
  cases k with
  | zero =>
    rw [show 𝐯 0 = 𝛙 1 from rfl, ← lie_skew, psi_central (by norm_num), neg_zero, Nat.cast_zero, zero_smul]
  | succ k =>
    rw [show 𝐯 (k + 1) = vert σ₂ σ₃ k from rfl, show 𝐯 (k + 1 + 1) = vert σ₂ σ₃ (k + 1) from rfl, vert, vert,
      lie_neg, lie_smul, smul_neg, smul_smul]
    push_cast
    rw [succ_mul_inv_factorial]
    rfl

/-- `[f₁, ∑_{k=0}^{N} w(k) u₀,ₖu₀,N₋ₖ] = ∑_{k=0}^{N+1} ((k-1)w(k-1) + (N-k)w(k)) u₀,ₖu₀,N₊₁₋ₖ`, with the differences of
natural numbers cut off at `0`. -/
theorem f_one_lie_prodSum (N : ℕ) (w : ℕ → R) : ⁅𝐟 1, prodSum σ₂ σ₃ N w⁆ =
    prodSum σ₂ σ₃ (N + 1) (fun k => ((k - 1 : ℕ) : R) * w (k - 1) + ((N - k : ℕ) : R) * w k) := by
  simp only [prodSum, lie_sum, lie_smul, lie_mul_eq, f_one_lie_vertical, smul_add, add_smul,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ' (fun k => (((k - 1 : ℕ) : R) * w (k - 1)) • (𝐯 k * 𝐯 (N + 1 - k)))]
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show N + 1 - (i + 1) = N - i by omega, smul_mul_assoc, smul_smul, mul_comm]
  · rw [Finset.sum_range_succ (fun k => (((N - k : ℕ) : R) * w k) • (𝐯 k * 𝐯 (N + 1 - k)))]
    simp only [show N - (N + 1) = 0 by omega, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := by simpa [Nat.lt_succ_iff] using hi
    rw [show N + 1 - i = N - i + 1 by omega, mul_smul_comm, smul_smul, mul_comm]

/-- **`ad_{f₁}^j (f₀²) = j! ∑_{k=1}^{j+1} u₀,ₖ u₀,ⱼ₊₂₋ₖ`.** -/
theorem adIter_f_zero_mul_f_zero (j : ℕ) : 𝛗 j (𝐟 0 * 𝐟 0) =
    prodSum σ₂ σ₃ (j + 2) (fun k => if 1 ≤ k ∧ k ≤ j + 1 then (j.factorial : R) else 0) := by
  induction j with
  | zero =>
    simp [prodSum, Finset.sum_range_succ, vertical_one, adIter]
  | succ j ih =>
    rw [adIter, ih, f_one_lie_prodSum]
    refine prodSum_congr _ fun k hk => ?_
    rcases (show k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k ≤ j + 1) ∨ k = j + 2 ∨ k = j + 3 by omega) with h | h | h | h | h
    · subst h; simp
    · subst h; simp [Nat.factorial_succ]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_sub (by omega : k ≤ j + 2), Nat.factorial_succ]
      push_cast
      ring
    · subst h
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show j + 2 - 1 = j + 1 by omega,
        Nat.factorial_succ]
      push_cast
      ring
    · subst h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring

/-- **`ad_{f₁}^j ([f₁, f₀]²) = j! ∑_k (k-1)(j+3-k) u₀,ₖ u₀,ⱼ₊₄₋ₖ`** (the sum runs over `2 ≤ k ≤ j + 2`). -/
theorem adIter_F_one_mul_F_one (j : ℕ) : 𝛗 j (⁅𝐟 1, 𝐟 0⁆ * ⁅𝐟 1, 𝐟 0⁆) =
    prodSum σ₂ σ₃ (j + 4) (fun k => (j.factorial : R) * (((k - 1 : ℕ) : R) * ((j + 3 - k : ℕ) : R))) := by
  induction j with
  | zero =>
    simp [prodSum, Finset.sum_range_succ, vertical_two, adIter]
    rw [← lie_skew (𝐟 0) (𝐟 1), neg_mul_neg]
  | succ j ih =>
    rw [adIter, ih, f_one_lie_prodSum]
    refine prodSum_congr _ fun k hk => ?_
    rcases (show k ≤ 1 ∨ (2 ≤ k ∧ k ≤ j + 3) ∨ j + 4 ≤ k by omega) with h | h | h
    · rw [show k - 1 = 0 by omega]
      simp
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
      obtain ⟨p, hp⟩ : ∃ p, j + 1 = l + p := ⟨j + 1 - l, by omega⟩
      have hpR : ((j + 1 : ℕ) : R) = ((l + p : ℕ) : R) := by rw [hp]
      push_cast at hpR
      rw [show l + 2 - 1 = l + 1 by omega, show l + 1 - 1 = l by omega, show j + 3 - (l + 1) = p + 1 by omega,
        show j + 4 - (l + 2) = p + 1 by omega, show j + 3 - (l + 2) = p by omega, Nat.factorial_succ]
      push_cast
      linear_combination (-((j.factorial : R) * ((l : R) + 1) * ((p : R) + 1))) * hpR
    · rw [show j + 3 - (k - 1) = 0 by omega, show j + 3 - k = 0 by omega, show j + 1 + 3 - k = 0 by omega]
      simp

/-- **The products of the vertical modes**: for `M = m + 3`,
`M²(M+1) ad_{f₁}^{M-1}(f₀²) + (M+1)M(M-1)(M-2) ad_{f₁}^{M-3}([f₁, f₀]²)` equals
`(M+1) M! ∑_{k=0}^{M+1} k(M+1-k) u₀,ₖu₀,M₊₁₋ₖ`. -/
theorem products_vertical (m : ℕ) : (((m : R) + 3) ^ 2 * ((m : R) + 4)) • 𝛗 (m + 2) (𝐟 0 * 𝐟 0) +
    (((m : R) + 1) * ((m : R) + 2) * ((m : R) + 3) * ((m : R) + 4)) • 𝛗 m (⁅𝐟 1, 𝐟 0⁆ * ⁅𝐟 1, 𝐟 0⁆) =
    ((((m + 3).factorial : ℕ) : R) * ((m : R) + 4)) •
      prodSum σ₂ σ₃ (m + 3 + 1) (fun i => (i : R) * (((m + 3 : ℕ) : R) + 1 - i)) := by
  rw [adIter_f_zero_mul_f_zero, adIter_F_one_mul_F_one, smul_prodSum, smul_prodSum, smul_prodSum,
    show m + 2 + 2 = m + 3 + 1 from rfl, show m + 4 = m + 3 + 1 from rfl, prodSum_add]
  refine prodSum_congr _ fun k hk => ?_
  rcases (show k = 0 ∨ (1 ≤ k ∧ k ≤ m + 3) ∨ k = m + 4 by omega) with h | h | h
  · subst h; simp
  · rw [ite_eq_left (by omega), Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : k ≤ m + 3)]
    simp only [Nat.factorial_succ]
    push_cast
    ring
  · subst h
    rw [ite_eq_right (by omega), show m + 3 - (m + 4) = 0 by omega]
    push_cast
    ring

end Products

section Vertical

/-- `PsiFourVertical` at `n = m + 3`. -/
private theorem psiFour_add_three (m : ℕ) : ((((m + 3 : ℕ) : R)) + 1) • ⁅𝛙 4, 𝐯 (m + 3 + 1)⁆ =
    (-12 : R) • ⁅𝐭, ⁅𝐭, 𝐯 (m + 3 + 1)⁆⁆ + (6 * (((m + 3 : ℕ) : R) + 1) * σ₃) • (𝛙 0 * ⁅𝐭, 𝐯 (m + 3 + 1)⁆) +
    ((((m + 3 : ℕ) : R) + 1) ^ 2 * ((((m + 3 : ℕ) : R) + 1) ^ 2 + 1) * σ₂) • 𝐯 (m + 3 + 1) +
    (-2 * (((m + 3 : ℕ) : R) + 1) ^ 2 * σ₃) • (𝛙 1 * 𝐯 (m + 3 + 1)) +
    (-6 * (((m + 3 : ℕ) : R) + 1) * σ₃) •
      prodSum σ₂ σ₃ (m + 3 + 1) (fun i => (i : R) * (((m + 3 : ℕ) : R) + 1 - i)) := by
  have hP := psi_four_lie_adIter_add_three (σ₂ := σ₂) (σ₃ := σ₃) m
  have hV := products_vertical (σ₂ := σ₂) (σ₃ := σ₃) m
  have hc : algebraMap ℚ R ((((m + 3).factorial : ℕ) : ℚ)⁻¹) * (((m + 3).factorial : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast (m + 3).factorial_ne_zero),
      map_one]
  rw [show 𝐯 (m + 3 + 1) = vert σ₂ σ₃ (m + 3) from rfl, vert]
  simp only [lie_neg, lie_smul, smul_neg, mul_neg, mul_smul_comm]
  set S := prodSum σ₂ σ₃ (m + 3 + 1) (fun i => (i : R) * (((m + 3 : ℕ) : R) + 1 - i))
  set c := algebraMap ℚ R ((((m + 3).factorial : ℕ) : ℚ)⁻¹)
  push_cast at hc hV ⊢
  linear_combination (norm := module) (-c) • hP + (-6 * σ₃ * c) • hV + (-6 * ((m : R) + 4) * σ₃) • hc • S

/-- `PsiFourVertical` at `n = 0`. -/
private theorem psiFour_zero : ((((0 : ℕ) : R)) + 1) • ⁅𝛙 4, 𝐯 (0 + 1)⁆ =
    (-12 : R) • ⁅𝐭, ⁅𝐭, 𝐯 (0 + 1)⁆⁆ + (6 * (((0 : ℕ) : R) + 1) * σ₃) • (𝛙 0 * ⁅𝐭, 𝐯 (0 + 1)⁆) +
    ((((0 : ℕ) : R) + 1) ^ 2 * ((((0 : ℕ) : R) + 1) ^ 2 + 1) * σ₂) • 𝐯 (0 + 1) +
    (-2 * (((0 : ℕ) : R) + 1) ^ 2 * σ₃) • (𝛙 1 * 𝐯 (0 + 1)) +
    (-6 * (((0 : ℕ) : R) + 1) * σ₃) •
      prodSum σ₂ σ₃ (0 + 1) (fun i => (i : R) * (((0 : ℕ) : R) + 1 - i)) := by
  have h := psiFourVertical_zero (σ₂ := σ₂) (σ₃ := σ₃)
  have hz : prodSum σ₂ σ₃ (0 + 1) (fun i => (i : R) * (((0 : ℕ) : R) + 1 - i)) = 0 := by
    simp [prodSum, Finset.sum_range_succ]
  rw [hz]
  norm_num
  linear_combination (norm := module) h

/-- `PsiFourVertical` at `n = 1`: the relation `ff` at `(0, 0)`. -/
private theorem psiFour_one : ((((1 : ℕ) : R)) + 1) • ⁅𝛙 4, 𝐯 (1 + 1)⁆ =
    (-12 : R) • ⁅𝐭, ⁅𝐭, 𝐯 (1 + 1)⁆⁆ + (6 * (((1 : ℕ) : R) + 1) * σ₃) • (𝛙 0 * ⁅𝐭, 𝐯 (1 + 1)⁆) +
    ((((1 : ℕ) : R) + 1) ^ 2 * ((((1 : ℕ) : R) + 1) ^ 2 + 1) * σ₂) • 𝐯 (1 + 1) +
    (-2 * (((1 : ℕ) : R) + 1) ^ 2 * σ₃) • (𝛙 1 * 𝐯 (1 + 1)) +
    (-6 * (((1 : ℕ) : R) + 1) * σ₃) •
      prodSum σ₂ σ₃ (1 + 1) (fun i => (i : R) * (((1 : ℕ) : R) + 1 - i)) := by
  have hff := ff_zero_zero (σ₂ := σ₂) (σ₃ := σ₃)
  have hψ := psi_four_lie_adIter_succ (σ₂ := σ₂) (σ₃ := σ₃) 0
  have ht := shiftElt_lie_adIter_succ (𝐟 0) 0
  have htX := shiftElt_lie_f_two_f_zero (σ₂ := σ₂) (σ₃ := σ₃)
  have h12 : ⁅𝐟 1, 𝐟 2⁆ = -⁅𝐟 2, 𝐟 1⁆ := (lie_skew _ _).symm
  have hP : prodSum σ₂ σ₃ (1 + 1) (fun i => (i : R) * (((1 : ℕ) : R) + 1 - i)) = 𝐟 0 * 𝐟 0 := by
    simp [prodSum, Finset.sum_range_succ, vertical_one]
    norm_num
  simp only [adIter, Nat.zero_add, psi_four_lie_f, shiftElt_lie_f, lie_neg, lie_self, neg_zero, add_zero, lie_add,
    lie_smul, lie_psi_zero_mul, lie_psi_one_mul, mul_zero, smul_zero] at hψ ht
  rw [hP, show (1 + 1 : ℕ) = 2 from rfl, vertical_two]
  simp only [lie_neg, mul_neg, smul_neg, hψ, ht, neg_neg, htX]
  push_cast
  linear_combination (norm := module) (6 : R) • hff + (36 : R) • h12

/-- `PsiFourVertical` at `n = 2`: the relation `ff` at `(0, 0)` under `ad_{f₁}`. -/
private theorem psiFour_two : ((((2 : ℕ) : R)) + 1) • ⁅𝛙 4, 𝐯 (2 + 1)⁆ =
    (-12 : R) • ⁅𝐭, ⁅𝐭, 𝐯 (2 + 1)⁆⁆ + (6 * (((2 : ℕ) : R) + 1) * σ₃) • (𝛙 0 * ⁅𝐭, 𝐯 (2 + 1)⁆) +
    ((((2 : ℕ) : R) + 1) ^ 2 * ((((2 : ℕ) : R) + 1) ^ 2 + 1) * σ₂) • 𝐯 (2 + 1) +
    (-2 * (((2 : ℕ) : R) + 1) ^ 2 * σ₃) • (𝛙 1 * 𝐯 (2 + 1)) +
    (-6 * (((2 : ℕ) : R) + 1) * σ₃) •
      prodSum σ₂ σ₃ (2 + 1) (fun i => (i : R) * (((2 : ℕ) : R) + 1 - i)) := by
  have hA := psi_four_lie_F2 (σ₂ := σ₂) (σ₃ := σ₃)
  have hB := shiftElt_lie_F2 (σ₂ := σ₂) (σ₃ := σ₃)
  have hC := shiftElt_lie_adIter_one_f_two_f_zero (σ₂ := σ₂) (σ₃ := σ₃)
  have hD := adIter_f_three_f_zero (σ₂ := σ₂) (σ₃ := σ₃) 0
  simp only [adIter, lie_mul_eq] at hC hD
  have hB' : ⁅𝐭, ⁅𝐭, 𝛗 2 (𝐟 0)⁆⁆ = (3 : R) • ⁅𝐟 1, ⁅𝐟 3, 𝐟 0⁆⁆ + (3 : R) • ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆ := by
    rw [hB, lie_smul, hC]
    module
  have hBψ : 𝛙 0 * ⁅𝐭, 𝛗 2 (𝐟 0)⁆ = (-3 : R) • (𝛙 0 * ⁅𝐟 1, ⁅𝐟 2, 𝐟 0⁆⁆) := by
    rw [hB, mul_smul_comm]
  have hP : prodSum σ₂ σ₃ (2 + 1) (fun i => (i : R) * (((2 : ℕ) : R) + 1 - i)) =
      (2 : R) • (𝐟 0 * ⁅𝐟 1, 𝐟 0⁆) + (2 : R) • (⁅𝐟 1, 𝐟 0⁆ * 𝐟 0) := by
    simp only [prodSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, vertical_one,
      vertical_two, neg_mul_neg, Nat.reduceAdd, Nat.reduceSub, show 𝐯 0 = 𝛙 1 from rfl]
    push_cast
    norm_num
  have hc : algebraMap ℚ R ((((2 : ℕ).factorial : ℕ) : ℚ)⁻¹) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num [Nat.factorial]
  rw [hP, show 𝐯 (2 + 1) = vert σ₂ σ₃ 2 from rfl, vert]
  set c := algebraMap ℚ R ((((2 : ℕ).factorial : ℕ) : ℚ)⁻¹)
  simp only [lie_neg, lie_smul, smul_neg, mul_neg, mul_smul_comm]
  simp only [adIter] at hA hB' hBψ ⊢
  push_cast
  linear_combination (norm := module) (-3 * c) • hA + (-12 * c) • hB' + (18 * c * σ₃) • hBψ +
    (72 * c) • hD + (-36 * σ₃) • hc • (𝐟 0 * ⁅𝐟 1, 𝐟 0⁆ + ⁅𝐟 1, 𝐟 0⁆ * 𝐟 0)

/-- **`PsiFourVertical` holds**: for all `N = n + 1 ≥ 1`,
`N[ψ₄, u₀,N] = -12[t, [t, u₀,N]] + 6Nσ₃ψ₀[t, u₀,N] + N²(N²+1)σ₂u₀,N - 2N²σ₃ψ₁u₀,N -
6Nσ₃ ∑_{i=0}^{N} i(N-i) u₀,ᵢu₀,N₋ᵢ`, with `t = (ψ₃ - σ₃ψ₀ψ₂)/6`. -/
theorem psiFourVertical : PsiFourVertical σ₂ σ₃ := by
  intro n
  match n with
  | 0 => exact psiFour_zero
  | 1 => exact psiFour_one
  | 2 => exact psiFour_two
  | m + 3 => exact psiFour_add_three m

end Vertical

end W1Infinity.Yangian.Shifted
