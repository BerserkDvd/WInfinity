module

public import VertexAlgebraTools.DifferentialOperators.CalogeroHamiltonians

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A ground state with particles of all three kinds

Let `ε₀ + ε₁ + ε₂ = 0`. For three particles, one of each kind, the pair potential between the particles `i` and `j` in
the Hamiltonian

`H = -∑ᵢ εᵢ ∂ᵢ² - ∑_{i≠j} ε_k (xᵢ - xⱼ)⁻²`

has the coupling constant `σ₃/(εᵢεⱼ) = ε_k`, where `k` is the third particle. The function

`G = (ε₀x₀ + ε₁x₁ + ε₂x₂)/((x₀-x₁)(x₀-x₂)(x₁-x₂))`

satisfies `HG = 0` (`threeKinds_ground_state`).

Products of powers of the differences `xᵢ - xⱼ`, the correlators of degenerate fields of one free boson, are ground
states for particles of at most two kinds. (For such products as ground states of several species of particles see
D. Sen, arXiv:cond-mat/9512014, §3, and the references there.) Gaiotto and Rapčák, arXiv:2012.04118, remark after (2.34)
that all three kinds need another algebra, for example `W_{0,1,1}`, which has a realization in two bosons. The function
`G` arises in this way: the fields of the kinds `0` and `2` belong to a boson of the kind `1`, and the field of the kind
`1` is the composition of the Miura operator of this boson with a field on a boson of the kind `2`. The theorem here is
a direct computation. That `G` is this correlator is `threeKindsCorrelator_mul`. -/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open VertexAlgebraTools Calogero ConfigRing

variable {R : Type*} [CommRing R] (ε : Fin 3 → R)

/-- The function `(ε₀x₀ + ε₁x₁ + ε₂x₂)/((x₀-x₁)(x₀-x₂)(x₁-x₂))`. -/
def threeKinds : ConfigRing 3 R :=
  (ε 0 • z 0 + ε 1 • z 1 + ε 2 • z 2) * (invDiff0 0 1 * invDiff0 0 2 * invDiff0 1 2)

variable {ε}

/-- Partial fractions: `G = ε₀/((x₀-x₁)(x₁-x₂)) + ε₁/((x₀-x₁)(x₀-x₂))`, if `ε₀ + ε₁ + ε₂ = 0`. -/
theorem threeKinds_eq (hε : ∑ i, ε i = 0) : threeKinds ε =
    ε 0 • (invDiff0 0 1 * invDiff0 1 2) + ε 1 • (invDiff0 0 1 * invDiff0 0 2) := by
  have h2 : ε 2 = -ε 0 - ε 1 := by rw [Fin.sum_univ_three] at hε; linear_combination hε
  have h02 := z_sub_z_mul_invDiff0 (𝕜 := R) (0 : Fin 3) 2
  have h12 := z_sub_z_mul_invDiff0 (𝕜 := R) (1 : Fin 3) 2
  rw [ite_eq_right (by decide)] at h02 h12
  simp only [threeKinds, h2, Algebra.smul_def, map_sub, map_neg]
  linear_combination (algebraMap R (ConfigRing 3 R) (ε 0) * invDiff0 0 1 * invDiff0 1 2) * h02 +
    (algebraMap R (ConfigRing 3 R) (ε 1) * invDiff0 0 1 * invDiff0 0 2) * h12

/-- **A ground state for one particle of each of the three kinds**: `HG = 0`. The coupling constant of the pair
`(i, j)` is `ε_k`, where `k = -(i + j)` in `Fin 3` is the third particle. -/
theorem threeKinds_ground_state (hε : ∑ i, ε i = 0) :
    -(∑ i, ε i • pderiv i (pderiv i (threeKinds ε))) - potential (fun i j => ε (-(i + j))) * threeKinds ε = 0 := by
  have h2 : ε 2 = -ε 0 - ε 1 := by rw [Fin.sum_univ_three] at hε; linear_combination hε
  have r := invDiff0_arnold_common (𝕜 := R) (r := (0 : Fin 3)) (s := 1) (t := 2) (by decide) (by decide) (by decide)
  rw [invDiff0_swap 0 1, invDiff0_swap 0 2, invDiff0_swap 1 2] at r
  have e01 : (-(0 + 1) : Fin 3) = 2 := by decide
  have e02 : (-(0 + 2) : Fin 3) = 1 := by decide
  have e12 : (-(1 + 2) : Fin 3) = 0 := by decide
  have e10 : (-(1 + 0) : Fin 3) = 2 := by decide
  have e20 : (-(2 + 0) : Fin 3) = 1 := by decide
  have e21 : (-(2 + 1) : Fin 3) = 0 := by decide
  -- the derivatives of the three functions `1/(xᵢ - xⱼ)`
  have a0 : pderiv (𝕜 := R) (0 : Fin 3) (invDiff0 0 1) = -invDiff0 0 1 ^ 2 := by simp [pderiv_invDiff0]
  have a1 : pderiv (𝕜 := R) (1 : Fin 3) (invDiff0 0 1) = invDiff0 0 1 ^ 2 := by simp [pderiv_invDiff0]
  have a2 : pderiv (𝕜 := R) (2 : Fin 3) (invDiff0 0 1) = 0 := by simp [pderiv_invDiff0]
  have b0 : pderiv (𝕜 := R) (0 : Fin 3) (invDiff0 0 2) = -invDiff0 0 2 ^ 2 := by simp [pderiv_invDiff0]
  have b1 : pderiv (𝕜 := R) (1 : Fin 3) (invDiff0 0 2) = 0 := by simp [pderiv_invDiff0]
  have b2 : pderiv (𝕜 := R) (2 : Fin 3) (invDiff0 0 2) = invDiff0 0 2 ^ 2 := by simp [pderiv_invDiff0]
  have c0 : pderiv (𝕜 := R) (0 : Fin 3) (invDiff0 1 2) = 0 := by simp [pderiv_invDiff0]
  have c1 : pderiv (𝕜 := R) (1 : Fin 3) (invDiff0 1 2) = -invDiff0 1 2 ^ 2 := by simp [pderiv_invDiff0]
  have c2 : pderiv (𝕜 := R) (2 : Fin 3) (invDiff0 1 2) = invDiff0 1 2 ^ 2 := by simp [pderiv_invDiff0]
  have e00 : (invDiff0 (𝕜 := R) (0 : Fin 3) 0) = 0 := invDiff0_self 0
  have e11 : (invDiff0 (𝕜 := R) (1 : Fin 3) 1) = 0 := invDiff0_self 1
  have e22 : (invDiff0 (𝕜 := R) (2 : Fin 3) 2) = 0 := invDiff0_self 2
  rw [threeKinds_eq hε, potential]
  simp only [Fin.sum_univ_three, e00, e11, e22, invDiff0_swap 0 1, invDiff0_swap 0 2, invDiff0_swap 1 2]
  generalize invDiff0 (𝕜 := R) (0 : Fin 3) 1 = a at *
  generalize invDiff0 (𝕜 := R) (0 : Fin 3) 2 = b at *
  generalize invDiff0 (𝕜 := R) (1 : Fin 3) 2 = c at *
  simp only [map_add, map_smul, map_neg, map_zero, pow_two, AlgDeriv.leibniz, a0, a1, a2, b0, b1, b2, c0, c1, c2,
    e01, e02, e12, e10, e20, e21]
  simp only [h2, Algebra.smul_def, map_sub, map_neg]
  linear_combination (-2 * a * (b + c) * algebraMap R (ConfigRing 3 R) (ε 0) * algebraMap R (ConfigRing 3 R) (ε 1)) * r

end W1Infinity.Calogero
