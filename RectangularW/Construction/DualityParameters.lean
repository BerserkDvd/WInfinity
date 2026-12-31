module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The parameters of the duality `ε₂ ↔ ε₃`

The duality of `W_{1+∞}` with matrix coefficients is a homomorphism from the algebra with the parameters `ε₁`, `ε₃`, `c`
to the algebra with the parameters `ε₁`, `ε₂`, `c'`. Here `ε₃` is a unit, `Kε₁ + ε₂ + ε₃ = 0` and `ε₃c = ε₂c'`, where
the integer `K` is the number of the matrix indices, or the number of the even indices minus the number of the odd ones.
The formulas for the duality contain the element `κ = ε₁/ε₃`. The homomorphism is first constructed over a polynomial
ring `A[X]` with `c' = X`, where `A` is a domain and `ε₁ ≠ 0`. This file contains what is needed about these rings and
parameters.

* `dualParameters_add`: the elements `κ = ε₁/ε₃` and `κ' = ε₁/ε₂` in the formulas for the duality and for its inverse
  satisfy `κ + κ' + Kκκ' = 0`.
* `MatW1Inf.pointEval j e L`: the value of a polynomial with coefficients in `A` at the point `X = L e` of a field `F`,
  for a homomorphism `j : A → F`. For `e = 1/ε₁` this is the point `c' = L/ε₁`, which belongs to the Miura operators
  with `L` factors.
* `exists_dualParameters`: all parameters `κ, ε₁, ε₂, ε₃, c, c'` in all commutative `ℚ`-algebras are the images of
  parameters over a polynomial ring of this kind.
-/

@[expose] public section

noncomputable section

namespace RectangularW

/-- The elements `κ = ε₁/ε₃` and `κ' = ε₁/ε₂` in the formulas for the duality and for its inverse satisfy
`κ + κ' + Kκκ' = 0`, if `Kε₁ + ε₂ + ε₃ = 0`. -/
theorem dualParameters_add {R : Type*} [CommRing R] {K ε₁ ε₂ ε₃ κ κ' : R} (hκ : κ * ε₃ = ε₁) (hε₃ : IsUnit ε₃)
    (hκ' : κ' * ε₂ = ε₁) (hε₂ : IsUnit ε₂) (hK : K * ε₁ + ε₂ + ε₃ = 0) : κ + κ' + K * κ * κ' = 0 := by
  refine hε₃.mul_left_cancel (hε₂.mul_left_cancel ?_)
  linear_combination (ε₂ + K * κ' * ε₂) * hκ + (ε₃ + K * ε₁) * hκ' + ε₁ * hK

section Evaluation

variable {A F : Type*} [CommRing A] [Field F]

/-- The value of a polynomial at the point `X = L e`, where the coefficients are mapped by `j`. -/
def MatW1Inf.pointEval (j : A →+* F) (e : F) (L : ℕ) : Polynomial A →+* F := Polynomial.eval₂RingHom j (L * e)

/-- The value of a constant polynomial. -/
theorem MatW1Inf.pointEval_C (j : A →+* F) (e : F) (L : ℕ) (a : A) : pointEval j e L (Polynomial.C a) = j a :=
  Polynomial.eval₂_C j _

/-- The value of the variable. -/
theorem MatW1Inf.pointEval_X (j : A →+* F) (e : F) (L : ℕ) : pointEval j e L Polynomial.X = L * e :=
  Polynomial.eval₂_X j _

end Evaluation

open Polynomial in
/-- **Universal parameters of the duality.** Let `K` be an integer, and let `κ, ε₁, ε₂, ε₃, c, c'` be elements of a
commutative `ℚ`-algebra `R`, where `ε₃` is a unit, `κε₃ = ε₁`, `Kε₁ + ε₂ + ε₃ = 0` and `ε₃c = ε₂c'`. Then there are a
domain `A`, elements `k, e₁, e₂, e₃` of `A` with `e₁ ≠ 0` and a polynomial `d ∈ A[X]`, such that `k, e₁, e₂, e₃, d, X`
have the same properties, and a homomorphism of rings `A[X] → R` that maps them to `κ, ε₁, ε₂, ε₃, c, c'`. -/
theorem exists_dualParameters {R : Type*} [CommRing R] [Algebra ℚ R] {K : ℤ} {ε₁ ε₂ ε₃ κ c c' : R} (hκ : κ * ε₃ = ε₁)
    (hε₃ : IsUnit ε₃) (hK : K * ε₁ + ε₂ + ε₃ = 0) (hc : ε₃ * c = ε₂ * c') :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra ℚ A) (k e₁ e₂ e₃ : A) (d : A[X]) (f : A[X] →+* R),
      (e₁ ≠ 0 ∧ k * e₃ = e₁ ∧ IsUnit e₃ ∧ K * e₁ + e₂ + e₃ = 0 ∧ C e₃ * d = C e₂ * X) ∧
        f (C k) = κ ∧ f (C e₁) = ε₁ ∧ f (C e₂) = ε₂ ∧ f (C e₃) = ε₃ ∧ f d = c ∧ f X = c' := by
  obtain ⟨t, rfl⟩ := hε₃
  -- the ring `A = ℚ[k][e₃, e₃⁻¹]`
  let k : LaurentPolynomial ℚ[X] := LaurentPolynomial.C X
  let e₃ : LaurentPolynomial ℚ[X] := LaurentPolynomial.T 1
  let e₂ : LaurentPolynomial ℚ[X] := -(K * (k * e₃) + e₃)
  have h3 : LaurentPolynomial.T (-1) * e₃ = 1 := by rw [← LaurentPolynomial.T_add]; exact LaurentPolynomial.T_zero
  let f₀ : LaurentPolynomial ℚ[X] →+* R := LaurentPolynomial.eval₂ (eval₂RingHom (algebraMap ℚ R) κ) t
  have hk : f₀ k = κ := (LaurentPolynomial.eval₂_C _ _ _).trans (eval₂_X _ _)
  have he₃ : f₀ e₃ = t := (LaurentPolynomial.eval₂_T _ _ _).trans (by rw [zpow_one])
  let f : (LaurentPolynomial ℚ[X])[X] →+* R := eval₂RingHom f₀ c'
  have fC (a) : f (C a) = f₀ a := eval₂_C f₀ c'
  have fX : f X = c' := eval₂_X f₀ c'
  have h₂ : f (C e₂) = ε₂ := by
    rw [fC, map_neg, map_add, map_mul, map_intCast, map_mul, hk, he₃, hκ]
    linear_combination -hK
  have hd : C e₃ * (C (LaurentPolynomial.T (-1) * e₂) * X) = C e₂ * X := by
    rw [← mul_assoc, ← C_mul, ← mul_assoc, mul_comm e₃, h3, one_mul]
  refine ⟨_, _, inferInstance, inferInstance, k, k * e₃, e₂, e₃, C (LaurentPolynomial.T (-1) * e₂) * X, f,
    ⟨fun h => ?_, rfl, LaurentPolynomial.isUnit_T 1, by ring, hd⟩, by rw [fC, hk], by rw [fC, map_mul, hk, he₃, hκ], h₂,
    by rw [fC, he₃], t.isUnit.mul_left_cancel ?_, fX⟩
  · have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ[X]) 1) h
    rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, mul_one, map_zero] at h'
    exact X_ne_zero h'
  · have h := congrArg f hd
    rwa [map_mul f (C e₃), map_mul f (C e₂), h₂, fX, fC, he₃, ← hc] at h

end RectangularW
