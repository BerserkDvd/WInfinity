module

public import W1Infinity.Calogero.WardIdentity
public import W1Infinity.Spin3Miura
public import W1Infinity.StressWeights
public import W1Infinity.Triality
public import W1Infinity.WeightGrading

import VertexAlgebraTools.Correlators.Rationality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The three Miura operators of `W_{1+∞}`

Let `ε₁ + ε₂ + ε₃ = 0`. The algebra `W_{1+∞}` with the parameters `ε₁, ε₂, ε₃` and the level `ψ` has three Miura
operators, one for each direction `k`,

`M⁽ᵏ⁾(x) = ∑ₛ t⁽ᵏ⁾ₛ(x) (-εₖ ∂)^(λₖ - s)`,   `λₖ = -σ₃ψ/εₖ`,   `σ₃ = ε₁ε₂ε₃`.

The operator `M⁽³⁾` has the coefficients `tgen s`, and `ε₃` plays a special role in their definition. The other two are
defined by triality: `t⁽ᵏ⁾ₛ` is the image of `tgen s` under the isomorphism from the algebra for a cyclic permutation of
the parameters to the given one (`miuraField`). All three are defined in *one* algebra.

## Main statements

* `isMiura_miuraField`: the fields `t⁽ᵏ⁾ₛ` form a Miura family with the parameters `a = -εₖ`, `b = σ₃/εₖ`, `λₖ`, for the
  current `J` and the field `V` of spin three. The fields `J` and `V` are the same for the three families, because
  triality fixes them. The product `ab = -σ₃` is the same for the three families as well.
* `miuraField_mem_wt`: `t⁽ᵏ⁾ₛ` has the conformal weight `s`.
* `miuraField_two`: for the last direction the fields are the `tgen s`.

If `εₖ` is invertible, one can divide `M⁽ᵏ⁾` by `(-εₖ)^λₖ`, so that it begins with a power of `∂`. The fields
`U⁽ᵏ⁾ₛ = (-εₖ)^(-s) t⁽ᵏ⁾ₛ` (`miuraCoeff`) are the coefficients of the resulting operator `∑ₛ U⁽ᵏ⁾ₛ(x) ∂^(λₖ - s)`.

In Lean the directions `1, 2, 3` are the elements `0, 1, 2` of `Fin 3`.

The three pseudo-differential Miura operators are in Gaiotto and Rapčák, arXiv:2012.04118, §3.4, and in Gaiotto and
Zeng, arXiv:2603.08783, (3.17).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Calogero

open VertexAlgebraTools W1Infinity.Fock VertexSuperAlgebra
open W1Inf

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The fields `tgen s` form a Miura family for the current and the field of spin three. -/
theorem isMiura_tgen (ε₁ ε₂ ψ : R) : IsMiura (J ε₁ ε₂ ψ) (spin3 ε₁ ε₂ ψ) (-eps₃ ε₁ ε₂) (ε₁ * ε₂) (lamOf ε₁ ε₂ ψ)
    (tgen ε₁ ε₂ ψ) where
  zero := rfl
  current_zero _ := current_zero ε₁ ε₂ ψ _
  current _ _ hk := current_tgen ε₁ ε₂ ψ hk
  current_lt _ _ hk := current_tgen_of_lt ε₁ ε₂ ψ hk
  spin3 s := (spin3Products_tgen ε₁ ε₂ ψ s).zero

/-! ### Cyclic permutations of the directions -/

/-- The cyclic permutation of the three directions that maps the last one to `k`. -/
def rot (k : Fin 3) : Equiv.Perm (Fin 3) := Equiv.addRight (k + 1)

/-- The permutation `rot k` maps the first direction to `k + 1`. -/
theorem rot_zero (k : Fin 3) : rot k 0 = k + 1 := by fin_cases k <;> rfl
/-- The permutation `rot k` maps the second direction to `k + 2`. -/
theorem rot_one (k : Fin 3) : rot k 1 = k + 2 := by fin_cases k <;> rfl
/-- The permutation `rot k` maps the last direction to `k`. -/
theorem rot_two (k : Fin 3) : rot k 2 = k := by fin_cases k <;> rfl

variable (ε : Fin 3 → R) (hε : ∑ i, ε i = 0) (ψ : R)

omit [Algebra ℚ R] in
include hε in
/-- The third parameter of the permuted triple is `εₖ`. -/
theorem eps₃_rot (k : Fin 3) : eps₃ (ε (rot k 0)) (ε (rot k 1)) = ε k := by
  have h := (Equiv.sum_comp (rot k) ε).trans hε
  rw [Fin.sum_univ_three, rot_two] at h
  rw [eps₃]
  linear_combination -h

omit [Algebra ℚ R] in
/-- `ε_{k+1} ε_{k+2} εₖ = ε₁ε₂ε₃`. -/
theorem mul_rot (k : Fin 3) : ε (rot k 0) * ε (rot k 1) * ε k = ∏ i, ε i := by
  have h := Equiv.prod_comp (rot k) ε
  rw [Fin.prod_univ_three, rot_two] at h
  exact h

/-! ### The three families -/

/-- **The coefficient `t⁽ᵏ⁾ₛ` of the Miura operator** `M⁽ᵏ⁾(x) = ∑ₛ t⁽ᵏ⁾ₛ(x) (-εₖ ∂)^(λₖ - s)` of the direction `k`. -/
def miuraField (k : Fin 3) (s : ℕ) : W1Inf R (ε 0) (ε 1) ψ :=
  triality ε hε (rot k) ψ (tgen (ε (rot k 0)) (ε (rot k 1)) ψ s)

/-- The exponent `λₖ = -ε_{k+1} ε_{k+2} ψ` of the Miura operator of the direction `k`. -/
def exponent (k : Fin 3) : R := -(ε (rot k 0) * ε (rot k 1) * ψ)

omit [Algebra ℚ R] in
/-- `εₖ λₖ = -σ₃ψ` for all three directions. -/
theorem mul_exponent (k : Fin 3) : ε k * exponent ε ψ k = -((∏ i, ε i) * ψ) := by
  rw [exponent, ← mul_rot ε k]
  ring

omit [Algebra ℚ R] in
/-- The exponents are additive in the level. -/
theorem exponent_add (ψ χ : R) (k : Fin 3) : exponent ε (ψ + χ) k = exponent ε ψ k + exponent ε χ k := by
  unfold exponent
  ring

/-- **The three Miura families** of `W_{1+∞}` have the same current and the same field of spin three. The family of the
direction `k` has the parameters `a = -εₖ`, `b = ε_{k+1} ε_{k+2}`, `λₖ`. -/
theorem isMiura_miuraField (k : Fin 3) : IsMiura (J (ε 0) (ε 1) ψ) (spin3 (ε 0) (ε 1) ψ) (-ε k)
    (ε (rot k 0) * ε (rot k 1)) (exponent ε ψ k) (miuraField ε hε ψ k) := by
  have h := (isMiura_tgen (ε (rot k 0)) (ε (rot k 1)) ψ).map (triality ε hε (rot k) ψ).hom
  have hJ : (triality ε hε (rot k) ψ).hom (J (ε (rot k 0)) (ε (rot k 1)) ψ) = J (ε 0) (ε 1) ψ :=
    triality_lowSpin ε hε (rot k) ψ 0
  have hV : (triality ε hε (rot k) ψ).hom (spin3 (ε (rot k 0)) (ε (rot k 1)) ψ) = spin3 (ε 0) (ε 1) ψ :=
    triality_lowSpin ε hε (rot k) ψ 2
  have hl : lamOf (ε (rot k 0)) (ε (rot k 1)) ψ = exponent ε ψ k := by unfold lamOf exponent; ring
  rw [hJ, hV, eps₃_rot ε hε, hl] at h
  exact h

/-- For the last direction the fields are the coefficients `tgen s`. -/
theorem miuraField_two (s : ℕ) : miuraField ε hε ψ 2 s = tgen (ε 0) (ε 1) ψ s := by
  have h1 : rot 2 = 1 := by ext i; fin_cases i <;> rfl
  have h := triality_unique ε hε 1 ψ (VertexAlgHom.id (𝕜 := R) _) fun i => rfl
  have h2 : ∀ (π : Equiv.Perm (Fin 3)) (_ : π = 1), triality ε hε π ψ (tgen (ε (π 0)) (ε (π 1)) ψ s) =
      tgen (ε 0) (ε 1) ψ s := by
    rintro _ rfl
    exact (DFunLike.congr_fun h _).symm
  exact h2 _ h1

/-- The leading coefficient of each Miura operator is the vacuum. -/
@[simp] theorem miuraField_zero (k : Fin 3) : miuraField ε hε ψ k 0 = vac (𝕜 := R) :=
  (isMiura_miuraField ε hε ψ k).zero

/-- The first coefficient is a multiple of the current: `t⁽ᵏ⁾₁ = ε_{k+1} ε_{k+2} J`. -/
theorem miuraField_one (k : Fin 3) : miuraField ε hε ψ k 1 = (ε (rot k 0) * ε (rot k 1)) • J (ε 0) (ε 1) ψ :=
  (map_smul (triality ε hε (rot k) ψ).hom (ε (rot k 0) * ε (rot k 1)) (J (ε (rot k 0)) (ε (rot k 1)) ψ)).trans
    (congrArg _ (triality_lowSpin ε hε (rot k) ψ 0))

/-- The triality isomorphisms fix the stress tensor. -/
theorem triality_stress (π : Equiv.Perm (Fin 3)) : (triality ε hε π ψ).hom (stress (ε (π 0)) (ε (π 1)) ψ) =
    stress (ε 0) (ε 1) ψ := triality_lowSpin ε hε π ψ 1

/-- The field `t⁽ᵏ⁾ₛ` has the conformal weight `s`. -/
theorem miuraField_mem_wt (k : Fin 3) (s : ℕ) : miuraField ε hε ψ k s ∈ wt R (ε 0) (ε 1) ψ s :=
  map_mem_wt_of_stress (triality_stress ε hε ψ (rot k)) (tgen_mem_wt _ _ ψ s)

/-- **The coefficient `U⁽ᵏ⁾ₛ = (-εₖ)^(-s) t⁽ᵏ⁾ₛ` of the Miura operator `∑ₛ U⁽ᵏ⁾ₛ(x) ∂^(λₖ - s)`** of the direction `k`,
normalized to begin with a power of `∂`. Here `εₖ` is invertible; otherwise the definition gives `U⁽ᵏ⁾ₛ = 0` for
`s ≥ 1`. -/
def miuraCoeff (k : Fin 3) (s : ℕ) : W1Inf R (ε 0) (ε 1) ψ := Ring.inverse (-ε k) ^ s • miuraField ε hε ψ k s

/-- The leading coefficient of each Miura operator is the vacuum. -/
@[simp] theorem miuraCoeff_zero (k : Fin 3) : miuraCoeff ε hε ψ k 0 = vac (𝕜 := R) := by
  rw [miuraCoeff, pow_zero, one_smul, miuraField_zero]

/-- The field `U⁽ᵏ⁾ₛ` has the conformal weight `s`. -/
theorem miuraCoeff_mem_wt (k : Fin 3) (s : ℕ) : miuraCoeff ε hε ψ k s ∈ wt R (ε 0) (ε 1) ψ s :=
  Submodule.smul_mem _ _ (miuraField_mem_wt ε hε ψ k s)

/-! ### The vacuum functional -/

/-- The vacuum functional vanishes on the vectors of nonzero weight. -/
theorem vacCoeff_eq_zero {ε₁ ε₂ : R} : ∀ d ≠ 0, ∀ x ∈ (weightGrading R ε₁ ε₂ ψ).wt d, vacCoeff R ε₁ ε₂ ψ x = 0 :=
  fun _ hd _ hx => vacCoeff_of_wt hd hx

/-- The vacuum functional vanishes on the images of the creation modes of the current. -/
theorem killsCreation_J (ε₁ ε₂ : R) : KillsCreation (vacCoeff R ε₁ ε₂ ψ) (J ε₁ ε₂ ψ) :=
  killsCreation_of_wt (weightGrading_cftType R ε₁ ε₂ ψ) (vacCoeff_eq_zero ψ) one_pos J_mem_wt

/-- The vacuum functional vanishes on the image of the zero mode of the field of spin three. -/
theorem vacCoeff_spin3_zero (ε₁ ε₂ : R) (v : W1Inf R ε₁ ε₂ ψ) :
    vacCoeff R ε₁ ε₂ ψ (prod (𝕜 := R) 0 (spin3 ε₁ ε₂ ψ) v) = 0 :=
  functional_prod_eq_zero (weightGrading_cftType R ε₁ ε₂ ψ) (vacCoeff_eq_zero ψ) (by norm_num) (spin3_mem_wt _ _ ψ) v

end W1Infinity.Calogero
