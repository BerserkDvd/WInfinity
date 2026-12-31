module

public import VertexAlgebraTools.Algebra.SumsAndBinomials

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The numbers in the two Miura operators

The algebra `W_{1+∞}` with matrix coefficients and the parameters `ε₁, ε₃, c` contains the coefficients of two Miura
operators `M(x) = ∑ₛ tₛ(x) (-e∂)^{λ-s}`. The kind of such an operator is an element of `Bool`: `true` for the first
operator and `false` for the second one. This file contains the numbers that belong to the two kinds, for units `ε₂` and
`ε₃` with `Kε₁ + ε₂ + ε₃ = 0`. Here `K` is the number of the matrix indices or, if the indices can be even or odd, the
number of the even indices minus the number of the odd ones. The definitions do not depend on `K`.

* `MatW1Inf.kindMass`: the mass `e`, which is `ε₃` for the first kind and `ε₂` for the second kind. The masses of the
  two kinds have the sum `-Kε₁` (`MatW1Inf.kindMass_add`).
* `MatW1Inf.kindExponent`: the exponent `λ = ε₁ε₃c/e`, which is `ε₁c` for the first kind
  (`MatW1Inf.kindExponent_true`). So `eλ = ε₁ε₃c` for both kinds (`MatW1Inf.kindMass_mul_kindExponent`).
* `MatW1Inf.kindShift`: the coefficient of the identity matrix in the operator products of the currents with the two
  operators.
* `MatW1Inf.isUnit_mass_mul_descPoch`, `MatW1Inf.mass_mul_descPoch_mul_inverse`, `MatW1Inf.descPoch_mul_mass_pow`,
  `MatW1Inf.mass_mul_descPoch_mul_mul`: the numbers `(-e)^d λ(λ-1)⋯(λ-d+1)`, which relate the coefficients of a Miura
  operator to the operator products of degenerate fields. The results on pairs of such fields assume that all numbers
  `1 + λ - m`, `m = 0, 1, 2, …`, are units. Then so are the numbers `λ - m` (`MatW1Inf.isUnit_kindExponent_sub`) and
  `ε₃c` (`MatW1Inf.isUnit_level`).
* `MatW1Inf.map_kindMass`, `MatW1Inf.map_kindExponent`: the masses and the exponents are compatible with homomorphisms
  of rings.
-/

@[expose] public section

noncomputable section

namespace RectangularW

namespace MatW1Inf

open VertexAlgebraTools (map_inv_unit)
open VertexAlgebraTools (descPoch descPoch_zero descPoch_succ)

variable {R : Type*} [CommRing R]

/-- The mass `e` of the Miura operators of a kind: `ε₃` for the first kind (`true`) and `ε₂` for the second kind
(`false`). The operator contains the powers of `-e∂`, and the kinetic term of the Hamiltonian is `e∂²`, so `2e` is the
inverse mass in the usual sense. -/
def kindMass (ε₂ ε₃ : Rˣ) (k : Bool) : Rˣ := if k then ε₃ else ε₂

/-- The exponent `λ = ε₁ε₃c/e` of the Miura operator of a kind, where `e` is the mass. -/
def kindExponent (ε₁ : R) (ε₂ ε₃ : Rˣ) (c : R) (k : Bool) : R := ε₁ * (((kindMass ε₂ ε₃ k)⁻¹ : Rˣ) * (ε₃ * c))

/-- The exponent of the first kind is `ε₁c`. -/
theorem kindExponent_true (ε₁ : R) (ε₂ ε₃ : Rˣ) (c : R) : kindExponent ε₁ ε₂ ε₃ c true = ε₁ * c := by
  rw [kindExponent, kindMass, ite_eq_left rfl, Units.inv_mul_cancel_left]

/-- The mass and the exponent of the Miura operator of each kind satisfy `eλ = ε₁ε₃c`. -/
theorem kindMass_mul_kindExponent (ε₁ : R) (ε₂ ε₃ : Rˣ) (c : R) (k : Bool) :
    (kindMass ε₂ ε₃ k : R) * kindExponent ε₁ ε₂ ε₃ c k = ε₁ * ε₃ * c := by
  rw [kindExponent, mul_left_comm, Units.mul_inv_cancel_left, mul_assoc]

/-- The masses `ε₃` and `ε₂` of the two kinds satisfy `ε₃ + ε₂ + Kε₁ = 0`. -/
theorem kindMass_add {K : R} (ε₁ : R) (ε₂ ε₃ : Rˣ) (hε : K * ε₁ + ε₂ + ε₃ = 0) {k k' : Bool} (h : k ≠ k') :
    (kindMass ε₂ ε₃ k : R) + kindMass ε₂ ε₃ k' + K * ε₁ = 0 := by
  rcases k <;> rcases k' <;> simp only [ne_eq, not_true_eq_false] at h ⊢ <;>
    simp only [kindMass, ite_true, Bool.false_eq_true, ite_false] <;> linear_combination hε

/-- The number `κ` in the constant matrices `kindData k κ` of the two Miura operators of `W_{1+∞}` with matrix
coefficients: `ε₁/ε₃` for the first kind and zero for the second kind. -/
def kindShift (ε₁ : R) (ε₃ : Rˣ) (k : Bool) : R := if k then ε₁ * (ε₃⁻¹ : Rˣ) else 0

/-! ### The numbers `1 + λ - m` and `(-e)^d λ(λ-1)⋯(λ-d+1)` -/

section DescPoch

variable {ε₁ : R} {ε₂ ε₃ : Rˣ} {c : R} (k : Bool)

/-- If all numbers `1 + λ - m`, `m = 0, 1, 2, …`, are units, then so are the numbers `λ - m`. -/
theorem isUnit_kindExponent_sub {k : Bool} (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) (m : ℕ) :
    IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m) := by
  have h := h0 (m + 1)
  rwa [Nat.cast_succ, add_comm (1 : R), add_sub_add_right_eq_sub] at h

/-- If all numbers `1 + λ - m`, `m = 0, 1, 2, …`, are units for one of the two kinds, then so is `ε₃c`, the level of the
currents of `𝔰𝔩(I)`. -/
theorem isUnit_level {k : Bool} (h0 : ∀ m : ℕ, IsUnit (1 + kindExponent ε₁ ε₂ ε₃ c k - m)) :
    IsUnit ((ε₃ : R) * c) := by
  have h := isUnit_kindExponent_sub h0 0
  rw [Nat.cast_zero, sub_zero, kindExponent] at h
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right h)

/-- If all numbers `λ - m`, `m = 0, 1, 2, …`, are units, then so are the numbers `(-e)^d λ(λ-1)⋯(λ-d+1)`. -/
theorem isUnit_mass_mul_descPoch (hl : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m)) (d : ℕ) :
    IsUnit ((-(kindMass ε₂ ε₃ k : R)) ^ d * descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) := by
  refine ((kindMass ε₂ ε₃ k).isUnit.neg.pow d).mul ?_
  induction d with
  | zero => rw [descPoch_zero]; exact isUnit_one
  | succ d ih => rw [descPoch_succ]; exact ih.mul (hl d)

/-- One factor of the product `λ(λ-1)⋯(λ-p)` can be expressed by the level, because `eλ = ε₁ε₃c`. -/
theorem descPoch_mul_mass_pow (p : ℕ) :
    descPoch (kindExponent ε₁ ε₂ ε₃ c k) (p + 1) * (-(kindMass ε₂ ε₃ k : R)) ^ (p + 1) =
      (-1) ^ (p + 1) * (kindMass ε₂ ε₃ k : R) ^ p * descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) p * (ε₁ * (ε₃ * c)) := by
  rw [← mul_assoc ε₁, ← kindMass_mul_kindExponent ε₁ ε₂ ε₃ c k, VertexAlgebraTools.descPoch_succ_left, neg_pow,
    pow_succ (kindMass ε₂ ε₃ k : R)]
  ring

/-- If all numbers `λ - m`, `m = 0, 1, 2, …`, are units, the inverse of `(-e)^d λ(λ-1)⋯(λ-d+1)` is the product of the
inverses of the two factors, in the form in which it occurs in the operator products of degenerate fields. -/
theorem mass_mul_descPoch_mul_inverse (hl : ∀ m : ℕ, IsUnit (kindExponent ε₁ ε₂ ε₃ c k - m)) (d : ℕ) :
    (-(kindMass ε₂ ε₃ k : R)) ^ d * descPoch (kindExponent ε₁ ε₂ ε₃ c k) d *
      (Ring.inverse (descPoch (kindExponent ε₁ ε₂ ε₃ c k) d) * (((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) : R) ^ d) = 1 := by
  have h1 : (-(kindMass ε₂ ε₃ k : R)) ^ d * (((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) : R) ^ d = 1 := by
    rw [← mul_pow, ← Units.val_neg, Units.mul_inv, one_pow]
  have h2 := Ring.mul_inverse_cancel _ (isUnit_of_mul_isUnit_right (isUnit_mass_mul_descPoch k hl d))
  linear_combination (-(kindMass ε₂ ε₃ k : R)) ^ d * (((-kindMass ε₂ ε₃ k)⁻¹ : Rˣ) : R) ^ d * h2 + h1

/-- The product of two of these numbers, for two operators with the masses `e`, `e'` and the exponents `λ`, `λ'`. With
`[x]ᵣ = x(x-1)⋯(x-r+1)`

`(-e)^{p+1} [λ]_{p+1} (-e')^{q+1} [λ']_{q+1} (-1)^{p+1}/(ε₃c) = (-1)^{q+1} ε₁² ε₃c e^p e'^q [λ-1]_p [λ'-1]_q`.

This product occurs in the two-point functions of the coefficients of two operators of different kinds. -/
theorem mass_mul_descPoch_mul_mul (hc : IsUnit ((ε₃ : R) * c)) (k' : Bool) (p q : ℕ) :
    (-(kindMass ε₂ ε₃ k : R)) ^ (p + 1) * descPoch (kindExponent ε₁ ε₂ ε₃ c k) (p + 1) *
      ((-(kindMass ε₂ ε₃ k' : R)) ^ (q + 1) * descPoch (kindExponent ε₁ ε₂ ε₃ c k') (q + 1)) *
        ((-1) ^ (p + 1) * Ring.inverse (ε₃ * c)) =
      (-1) ^ (q + 1) * ε₁ ^ 2 * (ε₃ * c) * (kindMass ε₂ ε₃ k : R) ^ p * (kindMass ε₂ ε₃ k' : R) ^ q *
        descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) p * descPoch (kindExponent ε₁ ε₂ ε₃ c k' - 1) q := by
  have h1 : (-1 : R) ^ (p + 1) * (-1) ^ (p + 1) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h2 : (ε₃ : R) * c * Ring.inverse (ε₃ * c) = 1 := Ring.mul_inverse_cancel _ hc
  rw [mul_comm ((-(kindMass ε₂ ε₃ k : R)) ^ (p + 1)), mul_comm ((-(kindMass ε₂ ε₃ k' : R)) ^ (q + 1)),
    descPoch_mul_mass_pow, descPoch_mul_mass_pow]
  linear_combination (-1) ^ (q + 1) * ε₁ ^ 2 * (kindMass ε₂ ε₃ k : R) ^ p * (kindMass ε₂ ε₃ k' : R) ^ q *
    descPoch (kindExponent ε₁ ε₂ ε₃ c k - 1) p * descPoch (kindExponent ε₁ ε₂ ε₃ c k' - 1) q *
      ((ε₃ * c) ^ 2 * Ring.inverse (ε₃ * c) * h1 + ε₃ * c * h2)

end DescPoch

/-! ### Homomorphisms of rings -/

section Map

variable {R' : Type*} [CommRing R'] {ε₁ c : R} {ε₂ ε₃ : Rˣ} {ε₁' c' : R'} {ε₂' ε₃' : R'ˣ} (f : R →+* R')

variable (h₁ : f ε₁ = ε₁') (h₂ : f ε₂ = ε₂') (h₃ : f ε₃ = ε₃') (hc : f c = c')
include h₂ h₃

/-- The masses under a homomorphism of the base rings. -/
theorem map_kindMass (k : Bool) : f (kindMass ε₂ ε₃ k) = kindMass ε₂' ε₃' k := by
  cases k
  · exact h₂
  · exact h₃

include h₁ hc

/-- The exponents under a homomorphism of the base rings. -/
theorem map_kindExponent (k : Bool) : f (kindExponent ε₁ ε₂ ε₃ c k) = kindExponent ε₁' ε₂' ε₃' c' k := by
  rw [kindExponent, kindExponent, map_mul, map_mul, map_mul, h₁, map_inv_unit f (map_kindMass f h₂ h₃ k), h₃, hc]

end Map

end MatW1Inf

end RectangularW
