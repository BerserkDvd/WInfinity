module

public import VertexAlgebraTools.Series.InverseDifferences

import Mathlib.Tactic.LinearCombination

/-!
# Rational functions of several points and their expansions

`ConfigRing n R` is the ring of the rational functions of `n` points whose only poles are on the diagonals `xᵢ = xⱼ`.
They have expansions in the region `|x₀| < |x₁| < ⋯`. The series `dInv i j` is the expansion of `1/(xᵢ - xⱼ)`, and zero
for `i = j`.

* `dInv_mul_dInv`: partial fractions.
* `map_dInv`: the change of the ring of constants.
* `propagator`: the series `q(i, j)` for `1/(xⱼ - xᵢ)`.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open Ser

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The series `dInv i j` is the expansion of the rational function `1/(xᵢ - xⱼ)`. -/
theorem expand_invDiff0 (i j : Fin n) : expand R n (ConfigRing.invDiff0 i j) = dInv i j := rfl

/-- **Partial fractions.** For three different points `o, k, l`,
`1/((x_o - xₖ)(xₗ - x_o)) = (1/(x_o - xₖ) - 1/(x_o - xₗ)) · 1/(xₗ - xₖ)`. -/
theorem dInv_mul_dInv {o k l : Fin n} (hk : o ≠ k) (hl : l ≠ o) (hkl : l ≠ k) :
    dInv o k * dInv l o = ((dInv o k - dInv o l) * dInv l k : Ser R n) := by
  have h1 := dInv_mul (R := R) hk
  have h2 := dInv_mul (R := R) hl
  have h3 := dInv_mul (R := R) hkl
  rw [dInv_comm o l]
  linear_combination dInv l k * dInv l o * h1 + dInv l k * dInv o k * h2 - dInv o k * dInv l o * h3

/-- A homomorphism of the constants does not change the expansion of `1/(xᵢ - xⱼ)`. -/
theorem map_dInv {R' : Type*} [CommRing R'] (f : R →+* R') (i j : Fin n) : Ser.map f n (dInv i j) = dInv i j := by
  by_cases h : i = j
  · rw [h, dInv_self, dInv_self, map_zero]
  · refine eq_dInv h ?_
    rw [← map_x f, ← map_x f, ← map_sub, ← map_mul, dInv_mul h, map_one]

variable (R) in
/-- The propagator `q(i, j) = 1/(xⱼ - xᵢ)`, expanded in the region `|x₀| < |x₁| < ⋯`. -/
def propagator (i j : Fin n) : Ser R n := dInv j i

end VertexAlgebraTools
