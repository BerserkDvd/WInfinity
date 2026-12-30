module

public import W1Infinity.Yangian.Shifted.Cubic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The bracket of the index shift with the vertical modes

Write `F_m = ad_{f₁}^m f₀`, so that the image of the generator `t₀,ₘ₊₁` of the algebra of M2 branes is
`u₀,ₘ₊₁ = -F_m/m!`, and let `t = (ψ₃ - σ₃ψ₀ψ₂)/6` (`shiftElt`), whose bracket shifts the indices:
`[t, f_j] = -f_{j+1}`, `[t, e_j] = e_{j+1}`. This file proves `ShiftVertical` of
`W1Infinity.Yangian.Shifted.Cubic` for all `n`: the bracket `[t, u₀,ₙ₊₁]` is `(n+1) u₁,ₙ₊₂ + (n+1)σ₃ψ₀u₀,ₙ₊₁`. Since
`[u₂,₂, x] = 2[t, x] + σ₃ψ₀[ψ₂, x]` and `[ψ₂, u₀,ₙ₊₁] = -2(n+1) u₀,ₙ₊₁`, it says that the images satisfy
`[u₂,₂, u₀,ₙ₊₁] = 2(n+1) u₁,ₙ₊₂`: the formula `[t_{p,q}, t_{n,m}] = (mp - nq) t_{p+n-1,q+m-1}` at `(p, q) = (2, 2)`,
outside the range `p + q ≤ 2` of the defining relations.

## Main statements

* `two_shiftElt_lie_adIter`: `2[t, F_{k+1}] = -(k+2)[f₂, F_k]`.
* `e_two_lie_adIter`: `[e₂, F_{k+1}] = 2(k+2)[t, F_k] - (k+1)(k+2)σ₃ψ₀F_k`.
* `energy_lie_adIter_add_two`: `[[e₂, e₁], F_{n+2}] = 2(n+2)(n+3)([t, F_n] - (n+1)σ₃ψ₀F_n)`.
* `shiftVertical`: **`ShiftVertical σ₂ σ₃` holds.**

## Proof

Only the Serre relations of the `f_j` enter, through
`W1Infinity.Yangian.Shifted.IsSerre.lie_one_lie_two_adIter`: `(k+2)[f₁, [f₂, F_k]] = (k+1)[f₂, F_{k+1}]`. Since
`[t, f₁] = -f₂`, the bracket of `t` with `F_{k+1} = [f₁, F_k]` is `-[f₂, F_k] + [f₁, [t, F_k]]`, and by induction
`2[t, F_{k+1}] = -(k+2)[f₂, F_k]`; equivalently `(j+2)[f₁, [t, F_j]] = j[t, F_{j+1}]`. The bracket of `e₂` with
`F_{k+1}` is `[ψ₃, F_k] + [f₁, [e₂, F_k]]`, where `[ψ₃, x] = 6[t, x] + σ₃ψ₀[ψ₂, x]` and `[ψ₂, F_k] = -2(k+1)F_k`; with
the previous identity this gives `[e₂, F_{k+1}]` by induction. Since `[t, e₁] = e₂`, one has
`[e₂, x] = [t, [e₁, x]] - [e₁, [t, x]]`, which gives `[e₁, [t, F_{k+1}]]` from `[e₁, F_{k+1}] = -(k+1)(k+2)F_k`.
Finally `[[e₂, e₁], x] = [e₂, [e₁, x]] - [e₁, [e₂, x]]`, and `u₁,ₙ₊₂ = [[e₂, e₁], u₀,ₙ₊₃]/(2(n+3))`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] {σ₂ σ₃ : R}

local notation "𝐞" => e σ₂ σ₃
local notation "𝐟" => f σ₂ σ₃
local notation "𝛙" => psi σ₂ σ₃
local notation "𝐄" => energy σ₂ σ₃
local notation "𝐯" => vertical σ₂ σ₃
local notation "𝐭" => shiftElt σ₂ σ₃

/-- `[t, ad_{f₁}^{m+1} y] = -[f₂, ad_{f₁}^m y] + [f₁, [t, ad_{f₁}^m y]]`, since `[t, f₁] = -f₂`. -/
theorem shiftElt_lie_adIter_succ (y : AffineYangian σ₂ σ₃) (m : ℕ) :
    ⁅𝐭, adIter (𝐟 1) (m + 1) y⁆ = -⁅𝐟 2, adIter (𝐟 1) m y⁆ + ⁅𝐟 1, ⁅𝐭, adIter (𝐟 1) m y⁆⁆ := by
  rw [show adIter (𝐟 1) (m + 1) y = ⁅𝐟 1, adIter (𝐟 1) m y⁆ from rfl, leibniz_lie, shiftElt_lie_f, neg_lie]

/-- **`2[t, F_{k+1}] = -(k+2)[f₂, F_k]`** for `F_m = ad_{f₁}^m f₀`. -/
theorem two_shiftElt_lie_adIter (k : ℕ) :
    (2 : R) • ⁅𝐭, adIter (𝐟 1) (k + 1) (𝐟 0)⁆ = (-((k : R) + 2)) • ⁅𝐟 2, adIter (𝐟 1) k (𝐟 0)⁆ := by
  induction k with
  | zero =>
    rw [shiftElt_lie_adIter_succ]
    simp only [adIter, shiftElt_lie_f, lie_neg, lie_self, neg_zero, add_zero, Nat.cast_zero, zero_add]
    module
  | succ k ih =>
    have hs := (isSerre_f σ₂ σ₃).lie_one_lie_two_adIter k
    rw [shiftElt_lie_adIter_succ (𝐟 0) (k + 1), smul_add, ← lie_smul, ih, lie_smul]
    push_cast
    linear_combination (norm := module) (-1 : R) • hs

/-- `(j+2)[f₁, [t, F_j]] = j[t, F_{j+1}]`. -/
theorem lie_f_one_shiftElt_lie_adIter (j : ℕ) :
    ((j : R) + 2) • ⁅𝐟 1, ⁅𝐭, adIter (𝐟 1) j (𝐟 0)⁆⁆ = (j : R) • ⁅𝐭, adIter (𝐟 1) (j + 1) (𝐟 0)⁆ := by
  have h1 := shiftElt_lie_adIter_succ (𝐟 0) j
  have h2 := two_shiftElt_lie_adIter (σ₂ := σ₂) (σ₃ := σ₃) j
  linear_combination (norm := module) (-((j : R) + 2)) • h1 + h2

/-- `[ψ₃, x] = 6[t, x] + σ₃ψ₀[ψ₂, x]`, from `t = (ψ₃ - σ₃ψ₀ψ₂)/6`. -/
theorem psi_three_lie_eq (x : AffineYangian σ₂ σ₃) :
    ⁅𝛙 3, x⁆ = (6 : R) • ⁅𝐭, x⁆ + σ₃ • (𝛙 0 * ⁅𝛙 2, x⁆) := by
  have hr : ratInv R 6 * 6 = 1 := by
    rw [mul_comm, show (6 : R) = ((6 : ℕ) : R) by norm_num]; exact mul_ratInv R (by norm_num)
  rw [shiftElt, smul_lie, sub_lie, smul_lie, mul_lie_eq, psi_central (n := 0) (by norm_num) x, zero_mul, add_zero]
  linear_combination (norm := module) (-1 : R) • hr • ⁅𝛙 3, x⁆ + σ₃ • hr • (𝛙 0 * ⁅𝛙 2, x⁆)

/-- **`[e₂, F_{k+1}] = 2(k+2)[t, F_k] - (k+1)(k+2)σ₃ψ₀F_k`** for `F_m = ad_{f₁}^m f₀`. -/
theorem e_two_lie_adIter (k : ℕ) :
    ⁅𝐞 2, adIter (𝐟 1) (k + 1) (𝐟 0)⁆ = (2 * ((k : R) + 2)) • ⁅𝐭, adIter (𝐟 1) k (𝐟 0)⁆ +
      (-(((k : R) + 1) * ((k : R) + 2) * σ₃)) • (𝛙 0 * adIter (𝐟 1) k (𝐟 0)) := by
  induction k with
  | zero =>
    rw [show adIter (𝐟 1) (0 + 1) (𝐟 0) = ⁅𝐟 1, 𝐟 0⁆ from rfl, e_two_lie_F1]
    simp only [adIter, shiftElt_lie_f, Nat.cast_zero, zero_add]
    module
  | succ k ih =>
    have hc := lie_f_one_shiftElt_lie_adIter (σ₂ := σ₂) (σ₃ := σ₃) k
    have h2 := psi_two_adIter (σ₂ := σ₂) (σ₃ := σ₃) (k + 1)
    rw [show adIter (𝐟 1) (k + 1 + 1) (𝐟 0) = ⁅𝐟 1, adIter (𝐟 1) (k + 1) (𝐟 0)⁆ from rfl, leibniz_lie,
      (relations σ₂ σ₃).ef 2 1, psi_three_lie_eq, h2, ih, lie_add, lie_smul, lie_smul, lie_psi_zero_mul,
      show ⁅𝐟 1, adIter (𝐟 1) k (𝐟 0)⁆ = adIter (𝐟 1) (k + 1) (𝐟 0) from rfl]
    push_cast
    simp only [mul_neg, mul_smul_comm]
    linear_combination (norm := module) (2 : R) • hc

/-- `[e₁, [t, F_{k+1}]] = -(k+2)(k+3)[t, F_k] + (k+1)(k+2)σ₃ψ₀F_k`. -/
theorem e_one_lie_shiftElt_lie_adIter (k : ℕ) :
    ⁅𝐞 1, ⁅𝐭, adIter (𝐟 1) (k + 1) (𝐟 0)⁆⁆ = (-(((k : R) + 2) * ((k : R) + 3))) • ⁅𝐭, adIter (𝐟 1) k (𝐟 0)⁆ +
      (((k : R) + 1) * ((k : R) + 2) * σ₃) • (𝛙 0 * adIter (𝐟 1) k (𝐟 0)) := by
  have h := e_two_lie_eq (adIter (𝐟 1) (k + 1) (𝐟 0))
  rw [e_two_lie_adIter, e_one_adIter, lie_neg, lie_smul] at h
  linear_combination (norm := module) h

/-- **`[[e₂, e₁], F_{n+2}] = 2(n+2)(n+3)([t, F_n] - (n+1)σ₃ψ₀F_n)`** for `F_m = ad_{f₁}^m f₀`. -/
theorem energy_lie_adIter_add_two (n : ℕ) :
    ⁅𝐄, adIter (𝐟 1) (n + 2) (𝐟 0)⁆ = (2 * ((n : R) + 2) * ((n : R) + 3)) • ⁅𝐭, adIter (𝐟 1) n (𝐟 0)⁆ +
      (-(2 * ((n : R) + 1) * ((n : R) + 2) * ((n : R) + 3) * σ₃)) • (𝛙 0 * adIter (𝐟 1) n (𝐟 0)) := by
  have h1 := e_one_adIter (σ₂ := σ₂) (σ₃ := σ₃) (n + 1)
  have h2 := e_two_lie_adIter (σ₂ := σ₂) (σ₃ := σ₃) n
  have h3 := e_two_lie_adIter (σ₂ := σ₂) (σ₃ := σ₃) (n + 1)
  have h4 := e_one_lie_shiftElt_lie_adIter (σ₂ := σ₂) (σ₃ := σ₃) n
  have h5 := e_one_adIter (σ₂ := σ₂) (σ₃ := σ₃) n
  rw [energy, lie_lie, show n + 2 = n + 1 + 1 from rfl, h1, lie_neg, lie_smul, h2, h3, lie_add, lie_smul,
    lie_smul, h4, lie_psi_zero_mul, h5]
  push_cast
  simp only [mul_neg, mul_smul_comm]
  module

/-- **`ShiftVertical` holds**: `[t, u₀,ₙ₊₁] = (n+1) u₁,ₙ₊₂ + (n+1)σ₃ψ₀u₀,ₙ₊₁` for all `n`. -/
theorem shiftVertical : ShiftVertical σ₂ σ₃ := by
  intro n
  have hr : ((2 * (n + 2 + 1) : ℕ) : R) • m2Mode σ₂ σ₃ 1 (n + 2) = ⁅𝐄, 𝐯 (n + 3)⁆ :=
    nat_smul_raise (R := R) (E := 𝐄) (v := 𝐯) 0 (n + 2)
  have hE := energy_lie_adIter_add_two (σ₂ := σ₂) (σ₃ := σ₃) n
  have c1 : ((n : R) + 2) * algebraMap ℚ R (((n + 2).factorial : ℚ)⁻¹) =
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) := by
    have h := succ_mul_inv_factorial (R := R) (n + 1)
    push_cast at h
    rwa [show (n : R) + 1 + 1 = (n : R) + 2 by ring] at h
  have c0 := succ_mul_inv_factorial (R := R) n
  refine eq_of_natCast_smul (R := R) (n := 2 * (n + 3)) (by omega) ?_
  rw [show 𝐯 (n + 3) = vert σ₂ σ₃ (n + 2) from rfl, vert, lie_neg, lie_smul, hE] at hr
  rw [show 𝐯 (n + 1) = vert σ₂ σ₃ n from rfl, vert, smul_add, smul_smul, lie_neg, lie_smul]
  simp only [mul_neg, mul_smul_comm]
  push_cast at hr ⊢
  linear_combination (norm := module) (-((n : R) + 1)) • hr +
    (2 * ((n : R) + 3) * ((n : R) + 1)) • c1 • ⁅𝐭, adIter (𝐟 1) n (𝐟 0)⁆ +
    (2 * ((n : R) + 3)) • c0 • ⁅𝐭, adIter (𝐟 1) n (𝐟 0)⁆ +
    (-(2 * ((n : R) + 1) * ((n : R) + 3) * σ₃ * ((n : R) + 1))) • c1 • (𝛙 0 * adIter (𝐟 1) n (𝐟 0)) +
    (-(2 * ((n : R) + 1) * ((n : R) + 3) * σ₃)) • c0 • (𝛙 0 * adIter (𝐟 1) n (𝐟 0))

end W1Infinity.Yangian.Shifted
