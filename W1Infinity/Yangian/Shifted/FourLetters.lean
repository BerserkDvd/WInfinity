module

public import W1Infinity.Yangian.Shifted.Family

import Mathlib.Tactic.Module

/-!
# A relation between four letters `f_j` of the affine Yangian

In the affine Yangian `Y(σ₂, σ₃)` of `gl₁` the letters `f₀, f₁, f₂` satisfy
`2[f₁, [f₂, [f₂, f₀]]] + 3[[f₁, f₂], [f₂, f₀]] + σ₂ ad_{f₁}³ f₀ + 6σ₃ [f₁, f₀]² = 0`
(`four_letter_relation`). It is a consequence of the quadratic relations `ff` at `(0, 0)`, `(0, 1)`, `(1, 1)` and of
the Serre relations of the `f_j`; it does not follow from the Serre relations alone (the product `σ₃ [f₁, f₀]²` comes
from the quadratic relations). Together with the relation `ff` at `(0, 0)`, in the form
`2[f₃, f₀] - 6[f₂, f₁] + 2σ₂[f₁, f₀] + 2σ₃f₀² = 0` (`ff_zero_zero`), it is the input of the bracket of `ψ₄` with the
vertical modes (`W1Infinity.Yangian.Shifted.PsiFour`).

## Proof

Six times the left hand side is an explicit combination `∑ c u R v` of thirty products of a relation `R` (the
relations `ff` at `(0, 0)`, `(0, 1)`, `(1, 1)` and eight Serre relations) with words `u`, `v` in the letters, with
coefficients in `ℤ[σ₂, σ₃]` (`four_letter_expand`). This identity holds in every associative algebra; it is checked by
expanding both sides into words of four letters. The combination was found by exact linear algebra over `ℚ`; it is not
unique.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools W1Infinity.Yangian.AffineYangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] {σ₂ σ₃ : R}

local notation "𝐟" => f σ₂ σ₃

/-- Six times the four-letter expression `2[f₁, [f₂, [f₂, f₀]]] + 3[[f₁, f₂], [f₂, f₀]] + σ₂ F₃ + 6σ₃ F₁²`, with
`F_m = ad_{f₁}^m f₀`, is the combination of the relations `ff` and of the Serre relations written on the right. This
holds in every associative algebra over `R`; only the letters `f_j` enter. -/
theorem four_letter_expand : (12 : R) • ⁅𝐟 1, ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆⁆ + (18 : R) • ⁅⁅𝐟 1, 𝐟 2⁆, ⁅𝐟 2, 𝐟 0⁆⁆ +
    (6 * σ₂) • ⁅𝐟 1, ⁅𝐟 1, ⁅𝐟 1, 𝐟 0⁆⁆⁆ + (36 * σ₃) • (⁅𝐟 1, 𝐟 0⁆ * ⁅𝐟 1, 𝐟 0⁆) =
    (3 : R) • ((cubic σ₂ (f σ₂ σ₃) (f σ₂ σ₃) 0 0 + σ₃ • anti (𝐟 0) (𝐟 0)) * (𝐟 0 * 𝐟 2)) +
    (-3 : R) • ((𝐟 0) * (cubic σ₂ (f σ₂ σ₃) (f σ₂ σ₃) 0 0 + σ₃ • anti (𝐟 0) (𝐟 0)) * (𝐟 2)) +
    (6 : R) • ((cubic σ₂ (f σ₂ σ₃) (f σ₂ σ₃) 0 1 + σ₃ • anti (𝐟 0) (𝐟 1)) * (𝐟 1 * 𝐟 0)) +
    (18 : R) • ((𝐟 0) * (cubic σ₂ (f σ₂ σ₃) (f σ₂ σ₃) 0 1 + σ₃ • anti (𝐟 0) (𝐟 1)) * (𝐟 1)) +
    (-6 : R) • ((𝐟 1) * (cubic σ₂ (f σ₂ σ₃) (f σ₂ σ₃) 0 1 + σ₃ • anti (𝐟 0) (𝐟 1)) * (𝐟 0)) +
    (-18 : R) • ((𝐟 0 * 𝐟 1) * (cubic σ₂ (f σ₂ σ₃) (f σ₂ σ₃) 0 1 + σ₃ • anti (𝐟 0) (𝐟 1))) +
    (12 : R) • ((cubic σ₂ (f σ₂ σ₃) (f σ₂ σ₃) 1 1 + σ₃ • anti (𝐟 1) (𝐟 1)) * (𝐟 0 * 𝐟 0)) +
    (-12 : R) • ((𝐟 0) * (cubic σ₂ (f σ₂ σ₃) (f σ₂ σ₃) 1 1 + σ₃ • anti (𝐟 1) (𝐟 1)) * (𝐟 0)) +
    (1 : R) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 0) * (𝐟 4)) +
    (-1 : R) • ((𝐟 4) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 0)) +
    (-1 * σ₂) • ((𝐟 2) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 0)) +
    (-3 * σ₃) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 0) * (𝐟 1)) +
    (-3 * σ₃) • ((𝐟 1) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 0)) +
    (-3 : R) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 1) * (𝐟 3)) +
    (3 : R) • ((𝐟 3) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 1)) +
    (3 * σ₂) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 1) * (𝐟 1)) +
    (-3 * σ₂) • ((𝐟 1) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 1)) +
    (-6 : R) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 2) * (𝐟 2)) +
    (3 : R) • ((𝐟 2) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 2)) +
    (3 : R) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 3) * (𝐟 1)) +
    (-3 : R) • ((𝐟 1) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 0 3)) +
    (12 : R) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 1 1) * (𝐟 2)) +
    (-9 : R) • ((𝐟 2) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 1 1)) +
    (-9 * σ₂) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 1 1) * (𝐟 0)) +
    (-3 * σ₂) • ((𝐟 0) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 1 1)) +
    (-18 : R) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 1 3) * (𝐟 0)) +
    (-6 : R) • ((𝐟 0) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 1 3)) +
    (15 : R) • ((sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 2 2) * (𝐟 0)) +
    (-3 : R) • ((𝐟 0) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 0 2 2)) +
    (12 : R) • ((𝐟 0) * (sym3 (fun p q r => ⁅𝐟 p, ⁅𝐟 q, 𝐟 (r + 1)⁆⁆) 1 1 2)) := by
  simp only [cubic, anti, sym3, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
    mul_smul_comm, smul_mul_assoc, mul_assoc, Nat.reduceAdd]
  module

/-- **A relation between four letters**: `2[f₁, [f₂, [f₂, f₀]]] + 3[[f₁, f₂], [f₂, f₀]] + σ₂ ad_{f₁}³ f₀ +
6σ₃ [f₁, f₀]² = 0` in the affine Yangian, a consequence of the relations `ff` and of the Serre relations. -/
theorem four_letter_relation [Algebra ℚ R] : (2 : R) • ⁅𝐟 1, ⁅𝐟 2, ⁅𝐟 2, 𝐟 0⁆⁆⁆ + (3 : R) • ⁅⁅𝐟 1, 𝐟 2⁆, ⁅𝐟 2, 𝐟 0⁆⁆ +
    σ₂ • adIter (𝐟 1) 3 (𝐟 0) + (6 * σ₃) • (⁅𝐟 1, 𝐟 0⁆ * ⁅𝐟 1, 𝐟 0⁆) = 0 := by
  have h := relations σ₂ σ₃
  have hx := four_letter_expand (σ₂ := σ₂) (σ₃ := σ₃)
  simp only [h.ff, h.serre_f, zero_mul, mul_zero, smul_zero, add_zero] at hx
  refine eq_zero_of_natCast_smul (R := R) (n := 6) (by norm_num) ?_
  rw [← hx]
  simp only [adIter]
  push_cast
  module

private theorem letter_flip_0_1 : ⁅𝐟 0, 𝐟 1⁆ = -⁅𝐟 1, 𝐟 0⁆ := (lie_skew _ _).symm

private theorem letter_flip_1_2 : ⁅𝐟 1, 𝐟 2⁆ = -⁅𝐟 2, 𝐟 1⁆ := (lie_skew _ _).symm

private theorem letter_flip_0_3 : ⁅𝐟 0, 𝐟 3⁆ = -⁅𝐟 3, 𝐟 0⁆ := (lie_skew _ _).symm

/-- **The relation `ff` at `(0, 0)`**: `2[f₃, f₀] - 6[f₂, f₁] + 2σ₂[f₁, f₀] + 2σ₃f₀² = 0`. -/
theorem ff_zero_zero : (2 : R) • ⁅𝐟 3, 𝐟 0⁆ + (-6 : R) • ⁅𝐟 2, 𝐟 1⁆ + (2 * σ₂) • ⁅𝐟 1, 𝐟 0⁆ +
    (2 * σ₃) • (𝐟 0 * 𝐟 0) = 0 := by
  have h := (relations σ₂ σ₃).ff 0 0
  simp only [cubic, anti, Nat.reduceAdd, letter_flip_0_3, letter_flip_1_2, letter_flip_0_1] at h
  rw [← h]
  module

end W1Infinity.Yangian.Shifted
