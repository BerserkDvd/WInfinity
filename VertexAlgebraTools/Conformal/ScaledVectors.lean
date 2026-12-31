module

public import VertexAlgebraTools.Basic.ConformalVectors
public import VertexAlgebraTools.Algebra.RationalScalars

import Mathlib.Tactic.LinearCombination

/-!
# Conformal vectors up to a factor

A vector `P` of a vertex algebra is often a multiple `κω` of a conformal vector `ω`, and one wants to calculate with
`P`, because `κ` need not be invertible. An example is the vector of Sugawara without its normalization, at any level.

* `prod_two_self`: the product `P₍₂₎P` vanishes, if `P₍₃₎P` is a multiple of the vacuum and `P₍ₙ₎P = 0` for `n ≥ 4`.
* `scaledVirasoro`: if `P` has the operator products of `κω`, and if `κ` is invertible, then `κ⁻¹P` is a conformal
  vector.
* `prod_two_self_of_even`, `superScaledVirasoro`: the same statements for an even vector `P` of a vertex superalgebra.

The identity `P₍₀₎ = κ ∂` can be checked on generators (`prod_zero_eq_smul_T_of_even` in
`VertexAlgebraTools.Constructions.GeneratedImages`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

/-! ### Conformal vectors up to a factor -/

section Super

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] {P : V} {κ : R}

/-- Let `P` be an even vector of a vertex superalgebra. If `P₍₃₎P` is a multiple of the vacuum and `P₍ₙ₎P = 0` for
`n ≥ 4`, then `P₍₂₎P = 0`. The reason is the skew-symmetry `P₍₂₎P = -P₍₂₎P + ∂(P₍₃₎P) - ⋯`. -/
theorem prod_two_self_of_even (hP : proj (𝕜 := R) .even P = P) {r : R} (h3 : prod (𝕜 := R) 3 P P = r • vac (𝕜 := R))
    (h4 : ∀ n : ℕ, 4 ≤ n → prod (𝕜 := R) (n : ℤ) P P = 0) : prod (𝕜 := R) 2 P P = 0 := by
  have h := skew_symmetry (𝕜 := R) 2 hP hP
  rw [Parity.koszulSign_even_left, one_smul, finiteSum_eq_sum_range (N := 2) fun j hj => by
    rw [show (2 : ℤ) + j = ((2 + j : ℕ) : ℤ) by push_cast; ring, h4 _ (by omega), iterate_map_zero, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_one, Function.iterate_one, show (2 : ℤ) + ((1 : ℕ) : ℤ) = 3 from rfl, h3,
    map_smul, T_vac, smul_zero, smul_zero, add_zero] at h
  have h1 : (2 : R) • prod (𝕜 := R) 2 P P = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; simp [intSign, invFact]
  rw [← one_smul R (prod (𝕜 := R) 2 P P), ← two_mul_ratHalf (R := R), mul_comm, mul_smul, h1, smul_zero]

/-- Let `P` be an even vector of a vertex superalgebra with `P₍₀₎ = κ ∂`, `P₍₁₎P = 2κ P`, `P₍₃₎P = κ (x/2)|0⟩` and
`P₍ₙ₎P = 0` for `n ≥ 4`; then `P₍₂₎P = 0` (`prod_two_self_of_even`). If `κ` has the inverse `e`, then `e P` is a
conformal vector with the central charge `e x`. -/
def superScaledVirasoro {e x : R} (hP : proj (𝕜 := R) .even P = P) (he : κ * e = 1)
    (h0 : ∀ y, prod (𝕜 := R) 0 P y = κ • T (𝕜 := R) y)
    (h1 : prod (𝕜 := R) 1 P P = (2 * κ) • P)
    (h3 : prod (𝕜 := R) 3 P P = (κ * (ratHalf R * x)) • vac (𝕜 := R))
    (h4 : ∀ n : ℕ, 4 ≤ n → prod (𝕜 := R) (n : ℤ) P P = 0) : VirasoroElement R V :=
  have hT : ∀ y, prod (𝕜 := R) 0 (e • P) y = T (𝕜 := R) y := fun y => by
    rw [map_smul, LinearMap.smul_apply, h0, smul_smul, mul_comm, he, one_smul]
  have hee : ∀ n : ℤ, prod (𝕜 := R) n (e • P) (e • P) = (e * e) • prod (𝕜 := R) n P P := fun n => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]
  { omega := e • P
    centralCharge := e * x
    omega_even := by rw [map_smul, hP]
    L_neg_one_eq_T := hT
    omega_zero := hT _
    omega_one := by
      rw [hee, h1, smul_smul, smul_smul]
      congr 1
      linear_combination (2 * e) * he
    omega_two := by rw [hee, prod_two_self_of_even hP h3 h4, smul_zero]
    omega_three := by
      rw [hee, h3, smul_smul]
      congr 1
      change _ = ratHalf R * (e * x)
      linear_combination (e * ratHalf R * x) * he
    omega_ge_four := fun n hn => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      rw [hee, h4 n (by exact_mod_cast hn), smul_zero] }

end Super

section Scaled

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] {P : V} {κ : R}

/-- If `P₍₃₎P` is a multiple of the vacuum and `P₍ₙ₎P = 0` for `n ≥ 4`, then `P₍₂₎P = 0`. The reason is the
skew-symmetry `P₍₂₎P = -P₍₂₎P + ∂(P₍₃₎P) - ⋯`. -/
theorem prod_two_self {r : R} (h3 : prod (𝕜 := R) 3 P P = r • vac (𝕜 := R))
    (h4 : ∀ n : ℕ, 4 ≤ n → prod (𝕜 := R) (n : ℤ) P P = 0) : prod (𝕜 := R) 2 P P = 0 :=
  prod_two_self_of_even (VertexAlgebra.proj_even_eq P) h3 h4

/-- Let `P₍₀₎ = κ ∂`, `P₍₁₎P = 2κ P`, `P₍₃₎P = κ (x/2)|0⟩` and `P₍ₙ₎P = 0` for `n ≥ 4`; then `P₍₂₎P = 0`
(`prod_two_self`). If `κ` has the inverse `e`, then `e P` is a conformal vector with the central charge `e x`. -/
def scaledVirasoro {e x : R} (he : κ * e = 1) (h0 : ∀ y, prod (𝕜 := R) 0 P y = κ • T (𝕜 := R) y)
    (h1 : prod (𝕜 := R) 1 P P = (2 * κ) • P)
    (h3 : prod (𝕜 := R) 3 P P = (κ * (ratHalf R * x)) • vac (𝕜 := R))
    (h4 : ∀ n : ℕ, 4 ≤ n → prod (𝕜 := R) (n : ℤ) P P = 0) : VirasoroElement R V :=
  superScaledVirasoro (VertexAlgebra.proj_even_eq P) he h0 h1 h3 h4

end Scaled

end VertexAlgebraTools
