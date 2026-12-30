module

public import W1Infinity.Yangian.Shifted.Vertical

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Closed forms of the images of `t₁,₁`, `t₁,₂`, `t₂,₁`, and the two raising operators

In the algebra `A` of M2 branes the elements `t₁,₂` and `t₂,₁` raise the modes along the two axes:
`[t₁,₂, t₀,ₙ] = n t₀,ₙ₊₁` and `[t₂,₁, t_{n,0}] = -n t_{n+1,0}`. Their images in the affine Yangian are generators, up to
a term with the central element `ψ₀`: `u₁,₂ = f₁ + σ₃ψ₀f₀` and `u₂,₁ = e₂ + σ₃ψ₀e₁`. With the commutation of the
vertical modes (`W1Infinity.Yangian.Shifted.Vertical`) this gives the raising along the vertical axis in the affine
Yangian, and the raising of the horizontal candidates `ad_{e₂}^d e₁`.

## Main statements

* `m2Mode_one_one`: `u₁,₁ = -(2ψ₂ + σ₃(ψ₀ψ₁ + ψ₁ψ₀))/4`.
* `m2Mode_one_two`: `u₁,₂ = f₁ + σ₃ψ₀f₀`.
* `m2Mode_two_one`: `u₂,₁ = e₂ + σ₃ψ₀e₁`.
* `m2Mode_one_three`: `u₁,₃ = ½[f₂, f₀] + σ₃ψ₀[f₁, f₀]`.
* `m2Mode_two_two`: **`u₂,₂ = ⅓ψ₃ + ⅔σ₃ψ₀ψ₂ + (σ₃/6)ψ₁² + (σ₃²ψ₀²/3 - σ₂/6)ψ₁`**, a polynomial in the `ψ_j`.
* `m2Mode_three_one`: `u₃,₁ = -½[e₃, e₁] - σ₃ψ₀[e₂, e₁]`.
* `shiftElt`, `shiftElt_lie_e`, `shiftElt_lie_f`, `shiftElt_lie_psi`: the element `t = (ψ₃ - σ₃ψ₀ψ₂)/6` with
  `[t, e_j] = e_{j+1}`, `[t, f_j] = -f_{j+1}`, `[t, ψ_j] = 0`;
  `lie_m2Mode_two_two`: `[u₂,₂, x] = 2[t, x] + σ₃ψ₀[ψ₂, x]`.
* `m2Mode_one_two_lie_vertical`: `[u₁,₂, vertical n] = n vertical (n+1)`.
* `m2Mode_two_one_lie_adIter`: `[u₂,₁, ad_{e₂}^d e₁] = ad_{e₂}^{d+1} e₁`.
* `psi_four_lie_e_one`, `psi_four_lie_f`: the brackets of `ψ₄` with `e₁` and with `f_j`.

## Proofs

`u₁,₁ = [[e₂, e₁], -[f₁, f₀]]/4` is `W1Infinity.Yangian.Shifted.energy_lie_f_one_f_zero`. For
`u₁,₂ = -[[e₂, e₁], F₂]/12`, `F₂ = [f₁, [f₁, f₀]]`, one computes with `[e_i, f_j] = ψ_{i+j}`, `[ψ₂, f_j] = -2f_j` and
`[ψ₃, f_j] = -6f_{j+1} - σ₃(ψ₀f_j + f_jψ₀)`: `[e₁, F₂] = -6[f₁, f₀]`, `[e₂, [f₁, f₀]] = -4f₁ - 2σ₃ψ₀f₀`,
`[e₂, F₂] = -6[f₂, f₀] - 6σ₃ψ₀[f₁, f₀]`, `[e₁, [e₂, F₂]] = 36f₁ + 24σ₃ψ₀f₀`, so `[[e₂, e₁], F₂] = -12f₁ - 12σ₃ψ₀f₀`.
Then `u₂,₁ = [[e₂, e₁], u₁,₂]/4 = (4e₂ + 2σ₃ψ₀e₁ + 2σ₃ψ₀e₁)/4`. In the same way
`[[e₂, e₁], F₃] = -24[f₂, f₀] - 48σ₃ψ₀[f₁, f₀]` gives `u₁,₃`; then `[[e₂, e₁], [f₂, f₀]] = 4ψ₃ + 4σ₃ψ₀ψ₂ - 2σ₂ψ₁
+ 2σ₃ψ₁²`, which uses `[ψ₄, e₁] = 12e₃ + 6σ₃ψ₀e₂ - 2σ₂e₁ + 2σ₃ψ₁e₁` (the relation `psie` at `(1, 1)`), and
`[[e₂, e₁], [f₁, f₀]]` give `u₂,₂ = [[e₂, e₁], u₁,₃]/6`. Finally `[u₂,₂, [e₂, e₁]] = 2[e₃, e₁] + 4σ₃ψ₀[e₂, e₁]` gives
`u₃,₁ = [[e₂, e₁], u₂,₂]/4`. The raising statements use that `ψ₀` is central and
that `[f₀, ad_{f₁}^m f₀] = 0` and `[e₁, ad_{e₂}^m e₁] = 0`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ₂ σ₃ : R}

omit [Algebra ℚ R] in
/-- `ψ₀` commutes with every element. -/
theorem psi_zero_comm (x : AffineYangian σ₂ σ₃) : x * psi σ₂ σ₃ 0 = psi σ₂ σ₃ 0 * x := by
  have h := psi_central (σ₂ := σ₂) (σ₃ := σ₃) (n := 0) (by norm_num) x
  rw [Ring.lie_def, sub_eq_zero] at h
  exact h.symm

omit [Algebra ℚ R] in
/-- `ψ₀x + xψ₀ = 2ψ₀x`. -/
theorem anti_psi_zero (x : AffineYangian σ₂ σ₃) : anti (psi σ₂ σ₃ 0) x = (2 : R) • (psi σ₂ σ₃ 0 * x) := by
  rw [anti, psi_zero_comm, two_smul]

omit [Algebra ℚ R] in
/-- `[x, ψ₀y] = ψ₀[x, y]`. -/
theorem lie_psi_zero_mul (x y : AffineYangian σ₂ σ₃) : ⁅x, psi σ₂ σ₃ 0 * y⁆ = psi σ₂ σ₃ 0 * ⁅x, y⁆ := by
  rw [lie_mul_eq, ← lie_skew, psi_central (by norm_num), neg_zero, zero_mul, zero_add]

omit [Algebra ℚ R] in
/-- `[ψ₀x, y] = ψ₀[x, y]`. -/
theorem psi_zero_mul_lie (x y : AffineYangian σ₂ σ₃) : ⁅psi σ₂ σ₃ 0 * x, y⁆ = psi σ₂ σ₃ 0 * ⁅x, y⁆ := by
  rw [mul_lie_eq, psi_central (by norm_num), zero_mul, add_zero]

/-- **`u₁,₁ = -(2ψ₂ + σ₃(ψ₀ψ₁ + ψ₁ψ₀))/4`.** -/
theorem m2Mode_one_one :
    m2Mode σ₂ σ₃ 1 1 = -(ratInv R 4 • ((2 : R) • psi σ₂ σ₃ 2 + σ₃ • anti (psi σ₂ σ₃ 0) (psi σ₂ σ₃ 1))) := by
  rw [m2Mode, raise, raise_zero, vertical_two, lie_neg, energy_lie_f_one_f_zero, smul_neg]

omit [Algebra ℚ R] in
/-- `[e₂, [f₁, f₀]] = -4f₁ - 2σ₃ψ₀f₀`. -/
theorem e_two_lie_F1 : ⁅e σ₂ σ₃ 2, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆ =
    -((4 : R) • f σ₂ σ₃ 1) - (2 * σ₃) • (psi σ₂ σ₃ 0 * f σ₂ σ₃ 0) := by
  have h := relations σ₂ σ₃
  rw [leibniz_lie, h.ef 2 1, h.ef 2 0, h.psi3_f, ← lie_skew (f σ₂ σ₃ 1), h.psi2_f, anti_psi_zero]
  module

omit [Algebra ℚ R] in
/-- `[ψ₃, [f₁, f₀]] = -6[f₂, f₀] - 4σ₃ψ₀[f₁, f₀]`. -/
theorem psi_three_lie_F1 : ⁅psi σ₂ σ₃ 3, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆ =
    -((6 : R) • ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆) - (4 * σ₃) • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆) := by
  have h := relations σ₂ σ₃
  rw [leibniz_lie, h.psi3_f, h.psi3_f, anti_psi_zero, anti_psi_zero]
  simp only [neg_lie, lie_neg, add_lie, lie_add, smul_lie, lie_smul, psi_zero_mul_lie, lie_psi_zero_mul, lie_self]
  module

omit [Algebra ℚ R] in
/-- `[e₂, F₂] = -6[f₂, f₀] - 6σ₃ψ₀[f₁, f₀]`, with `F₂ = [f₁, [f₁, f₀]]`. -/
theorem e_two_lie_F2 : ⁅e σ₂ σ₃ 2, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆⁆ =
    -((6 : R) • ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆) - (6 * σ₃) • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆) := by
  have h := relations σ₂ σ₃
  rw [leibniz_lie, h.ef 2 1, psi_three_lie_F1, e_two_lie_F1]
  simp only [lie_neg, lie_add, sub_eq_add_neg, lie_smul, lie_psi_zero_mul, lie_self]
  module

omit [Algebra ℚ R] in
/-- `[e₁, [e₂, F₂]] = 36f₁ + 24σ₃ψ₀f₀`. -/
theorem e_one_e_two_lie_F2 : ⁅e σ₂ σ₃ 1, ⁅e σ₂ σ₃ 2, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆⁆⁆ =
    (36 : R) • f σ₂ σ₃ 1 + (24 * σ₃) • (psi σ₂ σ₃ 0 * f σ₂ σ₃ 0) := by
  have h := relations σ₂ σ₃
  have h20 : ⁅e σ₂ σ₃ 1, ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆⁆ =
      -((6 : R) • f σ₂ σ₃ 1) - (2 * σ₃) • (psi σ₂ σ₃ 0 * f σ₂ σ₃ 0) := by
    rw [leibniz_lie, h.ef 1 2, h.ef 1 0, h.psi3_f, anti_psi_zero, ← lie_skew (f σ₂ σ₃ 2),
      psi_central (by norm_num), neg_zero, add_zero]
    module
  have h10 : ⁅e σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆ = -((2 : R) • f σ₂ σ₃ 0) := by
    have := e_one_adIter (σ₂ := σ₂) (σ₃ := σ₃) 0
    simpa [adIter] using this
  rw [e_two_lie_F2]
  simp only [lie_sub, lie_neg, lie_smul, lie_psi_zero_mul, h20, h10, mul_neg, mul_smul_comm]
  module

omit [Algebra ℚ R] in
/-- `[[e₂, e₁], F₂] = -12f₁ - 12σ₃ψ₀f₀`. -/
theorem energy_lie_F2 : ⁅energy σ₂ σ₃, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆⁆ =
    -((12 : R) • f σ₂ σ₃ 1) - (12 * σ₃) • (psi σ₂ σ₃ 0 * f σ₂ σ₃ 0) := by
  have h1 := e_one_adIter (σ₂ := σ₂) (σ₃ := σ₃) 1
  simp only [adIter] at h1
  rw [energy, lie_lie, h1, lie_neg, lie_smul, e_one_e_two_lie_F2, e_two_lie_F1]
  push_cast
  module

/-- **`u₁,₂ = f₁ + σ₃ψ₀f₀`**: the image of `t₁,₂`, which raises the vertical modes. -/
theorem m2Mode_one_two : m2Mode σ₂ σ₃ 1 2 = f σ₂ σ₃ 1 + σ₃ • (psi σ₂ σ₃ 0 * f σ₂ σ₃ 0) := by
  -- `[[e₂, e₁], F₂] = [e₂, [e₁, F₂]] - [e₁, [e₂, F₂]] = -12f₁ - 12σ₃ψ₀f₀`
  have hc : ratInv R (2 * (2 + 1)) * algebraMap ℚ R ((Nat.factorial 2 : ℚ)⁻¹) * 12 = 1 := by
    rw [ratInv, ← map_ofNat (algebraMap ℚ R) 12, ← map_mul, ← map_mul]
    norm_num [Nat.factorial]
  have hv : ∀ (r a : R) (v w : AffineYangian σ₂ σ₃),
      r • -(a • (-((12 : R) • v) - (12 * σ₃) • w)) = (r * a * 12) • (v + σ₃ • w) := fun r a v w => by module
  rw [m2Mode, raise, raise_zero, vertical, vert]
  simp only [adIter, lie_neg, lie_smul, energy_lie_F2]
  rw [hv, hc, one_smul]

/-- **`u₂,₁ = e₂ + σ₃ψ₀e₁`**: the image of `t₂,₁`. -/
theorem m2Mode_two_one : m2Mode σ₂ σ₃ 2 1 = e σ₂ σ₃ 2 + σ₃ • (psi σ₂ σ₃ 0 * e σ₂ σ₃ 1) := by
  have hv : ∀ (r : R) (v w : AffineYangian σ₂ σ₃),
      r • ((4 : R) • v + σ₃ • ((2 : R) • w) + σ₃ • ((2 : R) • w)) = (r * 4) • (v + σ₃ • w) := fun r v w => by
    module
  have hc : ratInv R (2 * (1 + 1)) * 4 = 1 := by
    rw [mul_comm, show (4 : R) = ((2 * (1 + 1) : ℕ) : R) by norm_num]
    exact mul_ratInv R (by norm_num)
  rw [show m2Mode σ₂ σ₃ 2 1 = ratInv R (2 * (1 + 1)) • ⁅energy σ₂ σ₃, m2Mode σ₂ σ₃ 1 2⁆ from rfl, m2Mode_one_two,
    lie_add, energy_lie_f_one, lie_smul, lie_psi_zero_mul, energy_lie_f_zero, anti_psi_zero, mul_smul_comm, hv, hc,
    one_smul]

/-- `(m+1)/(m+1)! = 1/m!`. -/
theorem succ_mul_inv_factorial (m : ℕ) :
    ((m : R) + 1) * algebraMap ℚ R (((m + 1).factorial : ℚ)⁻¹) = algebraMap ℚ R ((m.factorial : ℚ)⁻¹) := by
  rw [show ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) by rw [map_add, map_natCast, map_one], ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- **Vertical raising**: `[u₁,₂, vertical n] = n vertical (n+1)`, the image of `[t₁,₂, t₀,ₙ] = n t₀,ₙ₊₁`. -/
theorem m2Mode_one_two_lie_vertical (n : ℕ) :
    ⁅m2Mode σ₂ σ₃ 1 2, vertical σ₂ σ₃ n⁆ = (n : R) • vertical σ₂ σ₃ (n + 1) := by
  rw [m2Mode_one_two, add_lie, smul_lie, psi_zero_mul_lie]
  cases n with
  | zero =>
    rw [vertical, ← lie_skew, psi_central (by norm_num), ← lie_skew (f σ₂ σ₃ 0), psi_central (by norm_num)]
    simp
  | succ m =>
    -- `[f₁, F_m] = F_{m+1}` and `[f₀, F_m] = 0`
    rw [vertical, vertical, vert, vert, lie_neg, lie_smul, lie_neg, lie_smul,
      (isSerre_f σ₂ σ₃).lie_adIter m, smul_zero, neg_zero, mul_zero, smul_zero, add_zero, smul_neg, smul_smul]
    push_cast
    rw [succ_mul_inv_factorial]
    rfl

/-- **Raising of the horizontal candidates**: `[u₂,₁, ad_{e₂}^d e₁] = ad_{e₂}^{d+1} e₁`. -/
theorem m2Mode_two_one_lie_adIter (d : ℕ) :
    ⁅m2Mode σ₂ σ₃ 2 1, adIter (e σ₂ σ₃ 2) d (e σ₂ σ₃ 1)⁆ = adIter (e σ₂ σ₃ 2) (d + 1) (e σ₂ σ₃ 1) := by
  rw [m2Mode_two_one, add_lie, smul_lie, psi_zero_mul_lie, e_one_lie_adIter, mul_zero, smul_zero, add_zero]
  rfl

omit [Algebra ℚ R] in
/-- `ψ₁` commutes with every element. -/
theorem psi_one_comm (x : AffineYangian σ₂ σ₃) : x * psi σ₂ σ₃ 1 = psi σ₂ σ₃ 1 * x := by
  have h := psi_central (σ₂ := σ₂) (σ₃ := σ₃) (n := 1) (by norm_num) x
  rw [Ring.lie_def, sub_eq_zero] at h
  exact h.symm

omit [Algebra ℚ R] in
/-- `[x, ψ₁y] = ψ₁[x, y]`. -/
theorem lie_psi_one_mul (x y : AffineYangian σ₂ σ₃) : ⁅x, psi σ₂ σ₃ 1 * y⁆ = psi σ₂ σ₃ 1 * ⁅x, y⁆ := by
  rw [lie_mul_eq, ← lie_skew, psi_central (by norm_num), neg_zero, zero_mul, zero_add]

omit [Algebra ℚ R] in
/-- `[ψ₁x, y] = ψ₁[x, y]`. -/
theorem psi_one_mul_lie (x y : AffineYangian σ₂ σ₃) : ⁅psi σ₂ σ₃ 1 * x, y⁆ = psi σ₂ σ₃ 1 * ⁅x, y⁆ := by
  rw [mul_lie_eq, psi_central (by norm_num), zero_mul, add_zero]

omit [Algebra ℚ R] in
/-- `[ψ₄, f_j] = -12f_{j+2} - 6σ₃ψ₀f_{j+1} + 2σ₂f_j - 2σ₃ψ₁f_j`: the relation `psif` at `(1, j)`. -/
theorem psi_four_lie_f (j : ℕ) : ⁅psi σ₂ σ₃ 4, f σ₂ σ₃ j⁆ = (-12 : R) • f σ₂ σ₃ (j + 2) +
    (-6 * σ₃) • (psi σ₂ σ₃ 0 * f σ₂ σ₃ (j + 1)) + (2 * σ₂) • f σ₂ σ₃ j + (-2 * σ₃) • (psi σ₂ σ₃ 1 * f σ₂ σ₃ j) := by
  have h := relations σ₂ σ₃
  have h1 := h.psif 1 j
  simp only [cubic, show (1 + 3 : ℕ) = 4 from rfl, show (1 + 2 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
    h.psi3_f, h.psi2_f, h.psi1_f, anti_psi_zero, add_assoc] at h1
  have ha : anti (psi σ₂ σ₃ 1) (f σ₂ σ₃ j) = (2 : R) • (psi σ₂ σ₃ 1 * f σ₂ σ₃ j) := by
    rw [anti, psi_one_comm, two_smul]
  rw [ha] at h1
  linear_combination (norm := module) h1

omit [Algebra ℚ R] in
/-- `[e₁, [f₂, [f₁, f₀]]] = -8[f₂, f₀] - 4σ₃ψ₀[f₁, f₀]`. -/
theorem e_one_lie_f_two_F1 : ⁅e σ₂ σ₃ 1, ⁅f σ₂ σ₃ 2, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆⁆ =
    -((8 : R) • ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆) - (4 * σ₃) • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆) := by
  have h := relations σ₂ σ₃
  have h10 : ⁅e σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆ = -((2 : R) • f σ₂ σ₃ 0) := by
    have := e_one_adIter (σ₂ := σ₂) (σ₃ := σ₃) 0
    simpa [adIter] using this
  rw [leibniz_lie, h.ef 1 2, psi_three_lie_F1, h10]
  simp only [lie_neg, lie_smul]
  module

omit [Algebra ℚ R] in
/-- `[e₁, [f₁, [f₂, f₀]]] = -4[f₂, f₀] - 2σ₃ψ₀[f₁, f₀]`. -/
theorem e_one_lie_f_one_lie_f_two_f_zero : ⁅e σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆⁆⁆ =
    -((4 : R) • ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆) - (2 * σ₃) • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆) := by
  have h := relations σ₂ σ₃
  have h20 : ⁅e σ₂ σ₃ 1, ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆⁆ =
      -((6 : R) • f σ₂ σ₃ 1) - (2 * σ₃) • (psi σ₂ σ₃ 0 * f σ₂ σ₃ 0) := by
    rw [leibniz_lie, h.ef 1 2, h.ef 1 0, h.psi3_f, anti_psi_zero, ← lie_skew (f σ₂ σ₃ 2),
      psi_central (by norm_num), neg_zero, add_zero]
    module
  have hψ2 : ⁅psi σ₂ σ₃ 2, ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆⁆ = -((4 : R) • ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆) := by
    rw [leibniz_lie, h.psi2_f, h.psi2_f, neg_lie, smul_lie, lie_neg, lie_smul]
    module
  rw [leibniz_lie, h.ef 1 1, hψ2, h20]
  simp only [lie_sub, lie_neg, lie_smul, lie_psi_zero_mul, lie_self]
  module

omit [Algebra ℚ R] in
/-- `[e₂, F₃] = -6[f₂, F₁] - 12[f₁, [f₂, f₀]] - 12σ₃ψ₀F₂`, with `F₃ = ad_{f₁}³ f₀`. -/
theorem e_two_lie_F3 : ⁅e σ₂ σ₃ 2, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆⁆⁆ =
    -((6 : R) • ⁅f σ₂ σ₃ 2, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆) - (12 : R) • ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆⁆ -
      (12 * σ₃) • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆) := by
  have h := relations σ₂ σ₃
  have hF2 : ⁅psi σ₂ σ₃ 3, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆⁆ =
      -((6 : R) • ⁅f σ₂ σ₃ 2, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆) - (6 : R) • ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆⁆ -
        (6 * σ₃) • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆) := by
    rw [leibniz_lie, h.psi3_f, anti_psi_zero, psi_three_lie_F1]
    simp only [neg_lie, add_lie, smul_lie, psi_zero_mul_lie, lie_neg, lie_sub, lie_smul, lie_psi_zero_mul]
    module
  rw [leibniz_lie, h.ef 2 1, hF2, e_two_lie_F2]
  simp only [lie_sub, lie_neg, lie_smul, lie_psi_zero_mul]
  module

omit [Algebra ℚ R] in
/-- `[[e₂, e₁], F₃] = -24[f₂, f₀] - 48σ₃ψ₀[f₁, f₀]`. -/
theorem energy_lie_F3 : ⁅energy σ₂ σ₃, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆⁆⁆ =
    -((24 : R) • ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆) - (48 * σ₃) • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆) := by
  have h1 := e_one_adIter (σ₂ := σ₂) (σ₃ := σ₃) 2
  have h1' := e_one_adIter (σ₂ := σ₂) (σ₃ := σ₃) 1
  simp only [adIter] at h1 h1'
  -- `[e₁, [e₂, F₃]] = 96[f₂, f₀] + 120σ₃ψ₀[f₁, f₀]`
  have h2 : ⁅e σ₂ σ₃ 1, ⁅e σ₂ σ₃ 2, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆⁆⁆⁆⁆ =
      (96 : R) • ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆ + (120 * σ₃) • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆) := by
    rw [e_two_lie_F3]
    simp only [lie_sub, lie_neg, lie_smul, lie_psi_zero_mul, e_one_lie_f_two_F1, e_one_lie_f_one_lie_f_two_f_zero,
      h1', mul_neg, mul_smul_comm]
    push_cast
    module
  rw [energy, lie_lie, h1, lie_neg, lie_smul, e_two_lie_F2, h2]
  push_cast
  module

/-- **`u₁,₃ = ½[f₂, f₀] + σ₃ψ₀[f₁, f₀]`.** -/
theorem m2Mode_one_three :
    m2Mode σ₂ σ₃ 1 3 = ratInv R 2 • ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆ + σ₃ • (psi σ₂ σ₃ 0 * ⁅f σ₂ σ₃ 1, f σ₂ σ₃ 0⁆) := by
  have hv : ∀ (r a : R) (v w : AffineYangian σ₂ σ₃),
      r • -(a • (-((24 : R) • v) - (48 * σ₃) • w)) = (r * a * 24) • v + (r * a * 48 * σ₃) • w :=
    fun r a v w => by module
  have hc1 : ratInv R (2 * (3 + 1)) * algebraMap ℚ R ((Nat.factorial 3 : ℚ)⁻¹) * 24 = ratInv R 2 := by
    simp only [ratInv, ← map_ofNat (algebraMap ℚ R) 24, ← map_mul]
    norm_num [Nat.factorial]
  have hc2 : ratInv R (2 * (3 + 1)) * algebraMap ℚ R ((Nat.factorial 3 : ℚ)⁻¹) * 48 * σ₃ = σ₃ := by
    rw [show ratInv R (2 * (3 + 1)) * algebraMap ℚ R ((Nat.factorial 3 : ℚ)⁻¹) * 48 =
      (1 : R) by simp only [ratInv, ← map_ofNat (algebraMap ℚ R) 48, ← map_mul]; norm_num [Nat.factorial], one_mul]
  rw [m2Mode, raise, raise_zero, vertical, vert]
  simp only [adIter, lie_neg, lie_smul, energy_lie_F3]
  rw [hv, hc1, hc2]

omit [Algebra ℚ R] in
/-- `[ψ₄, e₁] = 12e₃ + 6σ₃ψ₀e₂ - 2σ₂e₁ + 2σ₃ψ₁e₁`. -/
theorem psi_four_lie_e_one : ⁅psi σ₂ σ₃ 4, e σ₂ σ₃ 1⁆ = (12 : R) • e σ₂ σ₃ 3 + (6 * σ₃) • (psi σ₂ σ₃ 0 * e σ₂ σ₃ 2) -
    (2 * σ₂) • e σ₂ σ₃ 1 + (2 * σ₃) • (psi σ₂ σ₃ 1 * e σ₂ σ₃ 1) := by
  have h := relations σ₂ σ₃
  have h1 := h.psie 1 1
  simp only [cubic, show (1 + 3 : ℕ) = 4 from rfl, show (1 + 2 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl,
    h.psi3_e, h.psi2_e, h.psi1_e, anti_psi_zero] at h1
  have ha : anti (psi σ₂ σ₃ 1) (e σ₂ σ₃ 1) = (2 : R) • (psi σ₂ σ₃ 1 * e σ₂ σ₃ 1) := by
    rw [anti, psi_one_comm, two_smul]
  rw [ha] at h1
  linear_combination (norm := module) h1

omit [Algebra ℚ R] in
/-- `[[e₂, e₁], [f₂, f₀]] = 4ψ₃ + 4σ₃ψ₀ψ₂ - 2σ₂ψ₁ + 2σ₃ψ₁²`. -/
theorem energy_lie_f_two_f_zero : ⁅energy σ₂ σ₃, ⁅f σ₂ σ₃ 2, f σ₂ σ₃ 0⁆⁆ = (4 : R) • psi σ₂ σ₃ 3 +
    (4 * σ₃) • (psi σ₂ σ₃ 0 * psi σ₂ σ₃ 2) - (2 * σ₂) • psi σ₂ σ₃ 1 + (2 * σ₃) • (psi σ₂ σ₃ 1 * psi σ₂ σ₃ 1) := by
  have h := relations σ₂ σ₃
  -- `[[e₂, e₁], f₂] = [e₂, ψ₃] - [e₁, ψ₄] = 6e₃ + 4σ₃ψ₀e₂ - 2σ₂e₁ + 2σ₃ψ₁e₁`
  have hf2 : ⁅energy σ₂ σ₃, f σ₂ σ₃ 2⁆ = (6 : R) • e σ₂ σ₃ 3 + (4 * σ₃) • (psi σ₂ σ₃ 0 * e σ₂ σ₃ 2) -
      (2 * σ₂) • e σ₂ σ₃ 1 + (2 * σ₃) • (psi σ₂ σ₃ 1 * e σ₂ σ₃ 1) := by
    rw [energy, lie_lie, h.ef 1 2, h.ef 2 2, ← lie_skew (e σ₂ σ₃ 2), ← lie_skew (e σ₂ σ₃ 1),
      show (1 + 2 : ℕ) = 3 from rfl, show (2 + 2 : ℕ) = 4 from rfl, h.psi3_e, anti_psi_zero, psi_four_lie_e_one]
    module
  have hψ1 : ⁅psi σ₂ σ₃ 1 * e σ₂ σ₃ 1, f σ₂ σ₃ 0⁆ = psi σ₂ σ₃ 1 * psi σ₂ σ₃ 1 := by
    rw [mul_lie_eq, h.ef, h.psi1_f, zero_mul, add_zero]
  rw [leibniz_lie, hf2, energy_lie_f_zero]
  simp only [add_lie, sub_lie, smul_lie, psi_zero_mul_lie, hψ1, h.ef, lie_smul]
  rw [← lie_skew (f σ₂ σ₃ 2) (e σ₂ σ₃ 1), h.ef 1 2]
  module

/-- **`u₂,₂ = ⅓ψ₃ + ⅔σ₃ψ₀ψ₂ + (σ₃/6)ψ₁² + (σ₃²ψ₀²/3 - σ₂/6)ψ₁`.** -/
theorem m2Mode_two_two : m2Mode σ₂ σ₃ 2 2 =
    algebraMap ℚ R (1 / 3) • psi σ₂ σ₃ 3 + (algebraMap ℚ R (2 / 3) * σ₃) • (psi σ₂ σ₃ 0 * psi σ₂ σ₃ 2) +
      (algebraMap ℚ R (1 / 6) * σ₃) • (psi σ₂ σ₃ 1 * psi σ₂ σ₃ 1) +
      (algebraMap ℚ R (1 / 3) * σ₃ ^ 2) • (psi σ₂ σ₃ 0 * psi σ₂ σ₃ 0 * psi σ₂ σ₃ 1) -
      (algebraMap ℚ R (1 / 6) * σ₂) • psi σ₂ σ₃ 1 := by
  rw [show m2Mode σ₂ σ₃ 2 2 = ratInv R (2 * (2 + 1)) • ⁅energy σ₂ σ₃, m2Mode σ₂ σ₃ 1 3⁆ from rfl, m2Mode_one_three,
    lie_add, lie_smul, lie_smul, lie_psi_zero_mul, energy_lie_f_two_f_zero, energy_lie_f_one_f_zero, anti_psi_zero]
  simp only [mul_add, mul_smul_comm, ← mul_assoc, smul_add, smul_sub, smul_smul]
  have s1 : ratInv R (2 * 2 + 2 * 1) * ratInv R 2 * 4 = algebraMap ℚ R (1 / 3) := by
    simp only [ratInv, ← map_ofNat (algebraMap ℚ R) 4, ← map_mul]; norm_num
  have s2 : ratInv R (2 * 2 + 2 * 1) * ratInv R 2 * 2 = algebraMap ℚ R (1 / 6) := by
    simp only [ratInv, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have s3 : ratInv R (2 * 2 + 2 * 1) * 2 = algebraMap ℚ R (1 / 3) := by
    simp only [ratInv, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have s4 : algebraMap ℚ R (1 / 3) + algebraMap ℚ R (1 / 3) = algebraMap ℚ R (2 / 3) := by
    rw [← map_add]; norm_num
  linear_combination (norm := module) s1 • psi σ₂ σ₃ 3 +
    (σ₃ • s1 + σ₃ • s3 + σ₃ • s4) • (psi σ₂ σ₃ 0 * psi σ₂ σ₃ 2) + (-σ₂) • s2 • psi σ₂ σ₃ 1 +
    σ₃ • s2 • (psi σ₂ σ₃ 1 * psi σ₂ σ₃ 1) + σ₃ ^ 2 • s3 • (psi σ₂ σ₃ 0 * psi σ₂ σ₃ 0 * psi σ₂ σ₃ 1)

omit [Algebra ℚ R] in
/-- `[ψ₃, [e₂, e₁]] = 6[e₃, e₁] + 4σ₃ψ₀[e₂, e₁]`. -/
theorem psi_three_lie_energy :
    ⁅psi σ₂ σ₃ 3, energy σ₂ σ₃⁆ = (6 : R) • ⁅e σ₂ σ₃ 3, e σ₂ σ₃ 1⁆ + (4 * σ₃) • (psi σ₂ σ₃ 0 * energy σ₂ σ₃) := by
  have h := relations σ₂ σ₃
  rw [energy, leibniz_lie, h.psi3_e, h.psi3_e, anti_psi_zero, anti_psi_zero]
  simp only [add_lie, lie_add, smul_lie, lie_smul, psi_zero_mul_lie, lie_psi_zero_mul, lie_self]
  module

/-- `u₃,₁ = -½[e₃, e₁] - σ₃ψ₀[e₂, e₁]`, from the closed form of `u₂,₂`. -/
theorem m2Mode_three_one :
    m2Mode σ₂ σ₃ 3 1 = -(ratInv R 2 • ⁅e σ₂ σ₃ 3, e σ₂ σ₃ 1⁆) - σ₃ • (psi σ₂ σ₃ 0 * energy σ₂ σ₃) := by
  have h := relations σ₂ σ₃
  have hc : ∀ n, n ≤ 1 → ∀ x : AffineYangian σ₂ σ₃, ⁅energy σ₂ σ₃, psi σ₂ σ₃ n * x⁆ = psi σ₂ σ₃ n * ⁅energy σ₂ σ₃, x⁆ :=
    fun n hn x => by rw [lie_mul_eq, ← lie_skew, psi_central hn, neg_zero, zero_mul, zero_add]
  have h2 : ⁅energy σ₂ σ₃, psi σ₂ σ₃ 2⁆ = -((4 : R) • energy σ₂ σ₃) := by
    rw [← lie_skew, energy, leibniz_lie, h.psi2_e, h.psi2_e, smul_lie, lie_smul]
    module
  have h1 : ⁅energy σ₂ σ₃, psi σ₂ σ₃ 1⁆ = 0 := by rw [← lie_skew, psi_central (by norm_num), neg_zero]
  have h3 : ⁅energy σ₂ σ₃, psi σ₂ σ₃ 3⁆ =
      -((6 : R) • ⁅e σ₂ σ₃ 3, e σ₂ σ₃ 1⁆ + (4 * σ₃) • (psi σ₂ σ₃ 0 * energy σ₂ σ₃)) := by
    rw [← lie_skew, psi_three_lie_energy]
  have hv : ∀ (r : R) (X Y : AffineYangian σ₂ σ₃), r • (algebraMap ℚ R (1 / 3) • -((6 : R) • X + (4 * σ₃) • Y) +
      (algebraMap ℚ R (2 / 3) * σ₃) • -((4 : R) • Y)) =
      (r * 4) • (-(algebraMap ℚ R (1 / 2) • X) - σ₃ • Y) := fun r X Y => by
    have e1 : algebraMap ℚ R (1 / 3) * 6 = 4 * algebraMap ℚ R (1 / 2) := by
      rw [← map_ofNat (algebraMap ℚ R) 6, ← map_ofNat (algebraMap ℚ R) 4, ← map_mul, ← map_mul]; norm_num
    have e2 : algebraMap ℚ R (1 / 3) * 4 + algebraMap ℚ R (2 / 3) * 4 = 4 := by
      rw [← map_ofNat (algebraMap ℚ R) 4, ← map_mul, ← map_mul, ← map_add]; norm_num
    linear_combination (norm := module) (-r) • e1 • X + (-(r * σ₃)) • e2 • Y
  have h0 : ⁅energy σ₂ σ₃, psi σ₂ σ₃ 0⁆ = 0 := by rw [← lie_skew, psi_central (by norm_num), neg_zero]
  have hr : ratInv R (2 * (1 + 1)) * 4 = 1 := by
    rw [mul_comm, show (4 : R) = ((2 * (1 + 1) : ℕ) : R) by norm_num]
    exact mul_ratInv R (by norm_num)
  have hhalf : algebraMap ℚ R (1 / 2) = ratInv R 2 := by rw [ratInv]; norm_num
  rw [show m2Mode σ₂ σ₃ 3 1 = ratInv R (2 * (1 + 1)) • ⁅energy σ₂ σ₃, m2Mode σ₂ σ₃ 2 2⁆ from rfl, m2Mode_two_two]
  simp only [lie_add, lie_sub, lie_smul, lie_mul_eq, h0, h1, h2, h3, zero_mul, mul_zero, add_zero, zero_add,
    smul_zero, sub_zero, mul_neg, mul_smul_comm]
  rw [hv, hr, one_smul, hhalf]

variable (σ₂ σ₃) in
/-- The element `t = (ψ₃ - σ₃ψ₀ψ₂)/6`, whose bracket shifts the indices: `[t, e_j] = e_{j+1}`, `[t, f_j] = -f_{j+1}`. -/
def shiftElt : AffineYangian σ₂ σ₃ := ratInv R 6 • (psi σ₂ σ₃ 3 - σ₃ • (psi σ₂ σ₃ 0 * psi σ₂ σ₃ 2))

/-- `[t, e_j] = e_{j+1}`. -/
theorem shiftElt_lie_e (j : ℕ) : ⁅shiftElt σ₂ σ₃, e σ₂ σ₃ j⁆ = e σ₂ σ₃ (j + 1) := by
  have h := relations σ₂ σ₃
  rw [shiftElt, smul_lie, sub_lie, smul_lie, psi_zero_mul_lie, h.psi3_e, h.psi2_e, anti_psi_zero, mul_smul_comm,
    add_sub_assoc, smul_smul, sub_self, add_zero, smul_smul, mul_comm (ratInv R 6),
    show (6 : R) = ((6 : ℕ) : R) by norm_num, mul_ratInv R (by norm_num), one_smul]

/-- `[t, f_j] = -f_{j+1}`. -/
theorem shiftElt_lie_f (j : ℕ) : ⁅shiftElt σ₂ σ₃, f σ₂ σ₃ j⁆ = -f σ₂ σ₃ (j + 1) := by
  have h := relations σ₂ σ₃
  have h6 : ratInv R 6 * 6 = 1 := by
    rw [mul_comm, show (6 : R) = ((6 : ℕ) : R) by norm_num]; exact mul_ratInv R (by norm_num)
  rw [shiftElt, smul_lie, sub_lie, smul_lie, psi_zero_mul_lie, h.psi3_f, h.psi2_f, anti_psi_zero, mul_neg,
    mul_smul_comm]
  linear_combination (norm := module) (-h6) • f σ₂ σ₃ (j + 1)

/-- `[t, ψ_j] = 0`. -/
theorem shiftElt_lie_psi (j : ℕ) : ⁅shiftElt σ₂ σ₃, psi σ₂ σ₃ j⁆ = 0 := by
  have h := relations σ₂ σ₃
  rw [shiftElt, smul_lie, sub_lie, smul_lie, mul_lie_eq, h.psipsi, h.psipsi, h.psipsi]
  simp

/-- **The bracket with `u₂,₂`**: `[u₂,₂, x] = 2[t, x] + σ₃ψ₀[ψ₂, x]`, where `[t, ·]` shifts the indices of the `e_j`
and `f_j`, and `[ψ₂, ·]` counts the `e`'s minus the `f`'s, twice. The other terms of `u₂,₂` are central. -/
theorem lie_m2Mode_two_two (x : AffineYangian σ₂ σ₃) :
    ⁅m2Mode σ₂ σ₃ 2 2, x⁆ = (2 : R) • ⁅shiftElt σ₂ σ₃, x⁆ + σ₃ • (psi σ₂ σ₃ 0 * ⁅psi σ₂ σ₃ 2, x⁆) := by
  have c0 := psi_central (σ₂ := σ₂) (σ₃ := σ₃) (n := 0) (by norm_num) x
  have c1 := psi_central (σ₂ := σ₂) (σ₃ := σ₃) (n := 1) (by norm_num) x
  have h3 : algebraMap ℚ R (1 / 3) * 6 = 2 := by
    rw [← map_ofNat (algebraMap ℚ R) 6, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hr : ratInv R 6 * 6 = 1 := by
    rw [mul_comm, show (6 : R) = ((6 : ℕ) : R) by norm_num]; exact mul_ratInv R (by norm_num)
  have ht : ⁅psi σ₂ σ₃ 3, x⁆ = (6 : R) • ⁅shiftElt σ₂ σ₃, x⁆ + σ₃ • (psi σ₂ σ₃ 0 * ⁅psi σ₂ σ₃ 2, x⁆) := by
    rw [shiftElt, smul_lie, sub_lie, smul_lie, mul_lie_eq, c0, zero_mul, add_zero]
    linear_combination (norm := module) (-1 : R) • hr • ⁅psi σ₂ σ₃ 3, x⁆ +
      σ₃ • hr • (psi σ₂ σ₃ 0 * ⁅psi σ₂ σ₃ 2, x⁆)
  have h13 : algebraMap ℚ R (1 / 3) + algebraMap ℚ R (2 / 3) = 1 := by
    rw [← map_add]; norm_num
  rw [m2Mode_two_two]
  simp only [add_lie, sub_lie, smul_lie, mul_lie_eq, c0, c1, ht, zero_mul, mul_zero, add_zero, smul_zero, sub_zero]
  linear_combination (norm := module) h3 • ⁅shiftElt σ₂ σ₃, x⁆ + σ₃ • h13 • (psi σ₂ σ₃ 0 * ⁅psi σ₂ σ₃ 2, x⁆)

end W1Infinity.Yangian.Shifted
