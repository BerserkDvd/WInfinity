module

public import W1Infinity.NullVectors
public import W1Infinity.VertexAlgebra.Stress

import W1Infinity.Yangian.RationalModules

/-!
# The vacuum functional and the mode `L₁`

Let `L₁ = T₍₂₎` be the mode of the stress tensor `T` that lowers the conformal weight by one, and let `⟨0|x⟩` be the
coefficient of the vacuum. For `b` of weight `e` and `x` of weight `d` the number `⟨0|b₍ₙ₎x⟩` can be different from
zero only for `n = e + d - 1`. This file proves two identities between these numbers. They hold over every commutative
`ℚ`-algebra and for all parameters.

* `vacCoeff_stress_two`: `⟨0|L₁x⟩ = 0` for every `x`. The space of weight one is spanned by the current `J`, and `J` is
  primary.
* `vacCoeff_invariance`: for `b` of weight `e` and `x` of weight `d`,
  `⟨0|b₍ₑ₊d₋₂₎L₁x⟩ + (e - d) ⟨0|b₍ₑ₊d₋₁₎x⟩ + ⟨0|(L₁b)₍ₑ₊d₋₂₎x⟩ = 0`.
* `vacCoeff_prod_iter_T`: `⟨0|(T^{d-e}b)₍₂d₋₁₎x⟩ = (-1)^{d-e} (d-e)! C(2d-1, d-e) ⟨0|b₍ₑ₊d₋₁₎x⟩` for `e ≤ d`.
* `vacCoeff_prod_eq_zero_of_le`: so if `⟨0|y₍₂d₋₁₎x⟩ = 0` for all `y` of weight `d`, then `⟨0|b₍ₑ₊d₋₁₎x⟩ = 0` for all
  `b` of weight `e ≤ d`.

*Proof of the invariance.* The commutator of `L₁` with the modes of `b` is
`[L₁, b₍ₙ₎] = (2e - n - 2) b₍ₙ₊₁₎ + (L₁b)₍ₙ₎` (`stress_two_mode`). Apply it to `x` with `n = e + d - 2`; then `b₍ₙ₎x`
has weight one, and the vacuum coefficient of `L₁(b₍ₙ₎x)` is zero. The identity for `T^{d-e}b` is `prod_iter_T_left`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.W1Inf

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₂ ψ : R}

/-- `L₁` kills the space of weight one: this space is spanned by the current `J`, and `J` is primary. -/
theorem stress_two_eq_zero_of_mem_wt_one {x : W1Inf R ε₁ ε₂ ψ} (hx : x ∈ wt R ε₁ ε₂ ψ 1) :
    prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) x = 0 := by
  obtain ⟨c, rfl⟩ := exists_smul_J hx
  rw [map_smul, stress_current ε₁ ε₂ ψ (le_refl 2), smul_zero]

/-- **The vacuum coefficient of `L₁x` is zero** for every vector `x`. -/
theorem vacCoeff_stress_two (x : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) x) = 0 := by
  induction x using homogeneous_induction with
  | h0 => rw [map_zero, map_zero]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hhom d x hx =>
    -- `L₁x` has weight `d - 1`; only weight one can give a vacuum component
    by_cases hd : d = 1
    · subst hd
      rw [stress_two_eq_zero_of_mem_wt_one hx, map_zero]
    · refine vacCoeff_of_wt (d := 2 + d - 2 - 1) (by omega) ?_
      exact prod_mem_wt (stress_mem_wt ε₁ ε₂ ψ) hx 2

/-- **Invariance of the vacuum functional under `L₁`.** For `b` of weight `e`, every vector `x` and every `d`,
`⟨0|b₍ₑ₊d₋₂₎L₁x⟩ + (e - d) ⟨0|b₍ₑ₊d₋₁₎x⟩ + ⟨0|(L₁b)₍ₑ₊d₋₂₎x⟩ = 0`. It is used for `x` of weight `d`, where these
are the only modes with a vacuum component. -/
theorem vacCoeff_invariance {e : ℕ} (d : ℕ) {b : W1Inf R ε₁ ε₂ ψ} (hb : b ∈ wt R ε₁ ε₂ ψ e)
    (x : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((e : ℤ) + d - 2) b (prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) x)) +
        ((e : R) - d) * vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((e : ℤ) + d - 1) b x) +
      vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((e : ℤ) + d - 2) (prod (𝕜 := R) 2 (stress ε₁ ε₂ ψ) b) x) = 0 := by
  -- the commutator of `L₁` with the modes of `b`, applied to `x`
  have h := stress_two_mode (stress_zero ε₁ ε₂ ψ b) (stress_one ε₁ ε₂ ψ hb) ((e : ℤ) + d - 2) x
  have h0 := congrArg (vacCoeff R ε₁ ε₂ ψ) h
  rw [vacCoeff_stress_two, map_add, map_add, map_smul, smul_eq_mul] at h0
  have e1 : (e : ℤ) + d - 2 + 1 = (e : ℤ) + d - 1 := by ring
  have e2 : (2 * (e : R) - (((e : ℤ) + d - 2 : ℤ) : R) - 2) = (e : R) - d := by push_cast; ring
  rw [e1, e2] at h0
  exact (add_assoc _ _ _).trans h0.symm

/-- Derivatives in the pairing of weight `d`: for `e ≤ d`,
`⟨0|(T^{d-e}b)₍₂d₋₁₎x⟩ = (-1)^{d-e} (d-e)! C(2d-1, d-e) ⟨0|b₍ₑ₊d₋₁₎x⟩`. The factor is a nonzero integer. -/
theorem vacCoeff_prod_iter_T {e d : ℕ} (hed : e ≤ d) (b x : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) ((T (𝕜 := R))^[d - e] b) x) =
      ((-1 : R) ^ (d - e) * ((d - e).factorial : R) * ((2 * d - 1).choose (d - e) : R)) *
        vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((e : ℤ) + d - 1) b x) := by
  rw [prod_iter_T_left, map_smul, smul_eq_mul]
  have h1 : 2 * (d : ℤ) - 1 - ((d - e : ℕ) : ℤ) = (e : ℤ) + d - 1 := by omega
  have h2 : genChoose (((2 * (d : ℤ) - 1 : ℤ)) : R) (d - e) = ((2 * d - 1).choose (d - e) : R) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain rfl : e = 0 := by omega
      rw [Nat.sub_zero, genChoose_zero_right, Nat.choose_zero_right, Nat.cast_one]
    · rw [show (2 * (d : ℤ) - 1) = ((2 * d - 1 : ℕ) : ℤ) by omega, genChoose_nat]
  rw [h1, h2]

/-- Let `x` have weight `d`, and let `⟨0|y₍₂d₋₁₎x⟩ = 0` for all `y` of weight `d`. Then `⟨0|b₍ₑ₊d₋₁₎x⟩ = 0` for all
`b` of weight `e ≤ d`, because `T^{d-e}b` has weight `d`. -/
theorem vacCoeff_prod_eq_zero_of_le {e d : ℕ} (hed : e ≤ d) {b x : W1Inf R ε₁ ε₂ ψ} (hb : b ∈ wt R ε₁ ε₂ ψ e)
    (h : ∀ y ∈ wt R ε₁ ε₂ ψ d, vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) (2 * (d : ℤ) - 1) y x) = 0) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) ((e : ℤ) + d - 1) b x) = 0 := by
  -- `T^{d-e}b` has weight `d`
  have hT := RationalModules.iter_T_mem_wt (d - e) hb
  have h0 := vacCoeff_prod_iter_T hed b x
  rw [h _ (by simpa [show (e : ℤ) + ((d - e : ℕ) : ℤ) = d by omega] using hT)] at h0
  -- the factor is a nonzero integer, hence a unit
  have hu : IsUnit ((-1 : R) ^ (d - e) * ((d - e).factorial : R) * ((2 * d - 1).choose (d - e) : R)) :=
    ((isUnit_neg_one.pow _).mul (isUnit_natCast_of_pos (Nat.factorial_pos _))).mul
      (isUnit_natCast_of_pos (Nat.choose_pos (by omega)))
  exact hu.mul_right_eq_zero.mp h0.symm

end W1Infinity.W1Inf
