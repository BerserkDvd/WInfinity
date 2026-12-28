module

public import W1Infinity.KacDeterminant.Gram
public import W1Infinity.Boxes.PlanePartition
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Polynomials in `ψ` over `ℚ[ε₁, ε₂]`

The ring `ℚ[ε₁, ε₂, ψ]` of the parameters is the ring of polynomials in `ψ` with coefficients in `ℚ[ε₁, ε₂]`
(`psiEquiv`). This file fixes the notation for this point of view.

* `BiPar`: the ring `ℚ[ε₁, ε₂]`, with the variables `BiPar.e₁`, `BiPar.e₂`.
* `psiEquiv`: the isomorphism `ℚ[ε₁, ε₂, ψ] ≅ ℚ[ε₁, ε₂][ψ]`. It maps `ε₁`, `ε₂` to constants and `ψ` to the variable.
* `paramHom_eq_eval₂`: the value of a polynomial at `(ε₁, ε₂, ψ)` is obtained by evaluating its coefficients at
  `(ε₁, ε₂)` and then the polynomial at `ψ`.
* `lcPsi`: the leading coefficient in `ψ`, as an element of `ℚ[ε₁, ε₂, ψ]` that does not depend on `ψ`.
* `W1Inf.vacDetPoly`: the vacuum Kac determinant as a polynomial in `ψ`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra

/-- The ring `ℚ[ε₁, ε₂]`. -/
abbrev BiPar : Type := MvPolynomial (Fin 2) ℚ

namespace BiPar

/-- The parameter `ε₁` in `ℚ[ε₁, ε₂]`. -/
def e₁ : BiPar := MvPolynomial.X 0

/-- The parameter `ε₂` in `ℚ[ε₁, ε₂]`. -/
def e₂ : BiPar := MvPolynomial.X 1

end BiPar

/-- **`ℚ[ε₁, ε₂, ψ]` as the ring of polynomials in `ψ` over `ℚ[ε₁, ε₂]`.** The parameters `ε₁`, `ε₂` go to
constants, and `ψ` goes to the variable. -/
def psiEquiv : Par ≃ₐ[ℚ] Polynomial BiPar :=
  (MvPolynomial.renameEquiv ℚ (finRotate 3)).trans (MvPolynomial.finSuccEquiv ℚ 2)

/-- `ε₁` is a constant polynomial in `ψ`. -/
@[simp] theorem psiEquiv_e₁ : psiEquiv Par.e₁ = Polynomial.C BiPar.e₁ := by
  have h : (finRotate 3) 0 = (0 : Fin 2).succ := by decide
  rw [psiEquiv, AlgEquiv.trans_apply, Par.e₁, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h,
    MvPolynomial.finSuccEquiv_X_succ, BiPar.e₁]

/-- `ε₂` is a constant polynomial in `ψ`. -/
@[simp] theorem psiEquiv_e₂ : psiEquiv Par.e₂ = Polynomial.C BiPar.e₂ := by
  have h : (finRotate 3) 1 = (1 : Fin 2).succ := by decide
  rw [psiEquiv, AlgEquiv.trans_apply, Par.e₂, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h,
    MvPolynomial.finSuccEquiv_X_succ, BiPar.e₂]

/-- `ψ` is the variable. -/
@[simp] theorem psiEquiv_ψ : psiEquiv Par.ψ = Polynomial.X := by
  have h : (finRotate 3) 2 = 0 := by decide
  rw [psiEquiv, AlgEquiv.trans_apply, Par.ψ, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h,
    MvPolynomial.finSuccEquiv_X_zero]

/-- `σ₃` is a constant polynomial in `ψ`. -/
theorem psiEquiv_sigma₃ : psiEquiv (sigma₃ Par.e₁ Par.e₂) = Polynomial.C (sigma₃ BiPar.e₁ BiPar.e₂) := by
  simp only [sigma₃, eps₃, map_mul, map_sub, map_neg, psiEquiv_e₁, psiEquiv_e₂]

/-- The weight `h_b` of a box is a constant polynomial in `ψ`. -/
theorem psiEquiv_boxWeight (b : Box) :
    psiEquiv (boxWeight Par.e₁ Par.e₂ b) = Polynomial.C (boxWeight BiPar.e₁ BiPar.e₂ b) := by
  simp only [boxWeight, eps₃, map_add, map_mul, map_sub, map_neg, map_natCast, psiEquiv_e₁, psiEquiv_e₂]

section Eval

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Values of `ε₁`, `ε₂` in a `ℚ`-algebra: the homomorphism `ℚ[ε₁, ε₂] → R`. -/
def biParHom (ε₁ ε₂ : R) : BiPar →+* R := MvPolynomial.eval₂Hom (algebraMap ℚ R) ![ε₁, ε₂]

/-- The value of `ε₁`. -/
@[simp] theorem biParHom_e₁ (ε₁ ε₂ : R) : biParHom ε₁ ε₂ BiPar.e₁ = ε₁ := by
  simp [biParHom, BiPar.e₁]

/-- The value of `ε₂`. -/
@[simp] theorem biParHom_e₂ (ε₁ ε₂ : R) : biParHom ε₁ ε₂ BiPar.e₂ = ε₂ := by
  simp [biParHom, BiPar.e₂]

/-- **Evaluation in two steps.** The value of `P` at `(ε₁, ε₂, ψ)` is the value at `ψ` of the polynomial in `ψ` whose
coefficients are the values of the coefficients of `P` at `(ε₁, ε₂)`. -/
theorem paramHom_eq_eval₂ (ε₁ ε₂ ψ : R) (P : Par) :
    paramHom ε₁ ε₂ ψ P = (psiEquiv P).eval₂ (biParHom ε₁ ε₂) ψ := by
  -- two ring homomorphisms that agree on the constants and on the variables
  have h : paramHom ε₁ ε₂ ψ =
      (Polynomial.eval₂RingHom (biParHom ε₁ ε₂) ψ).comp psiEquiv.toRingEquiv.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change paramHom ε₁ ε₂ ψ (algebraMap ℚ Par r) =
        Polynomial.eval₂ (biParHom ε₁ ε₂) ψ (psiEquiv (algebraMap ℚ Par r))
      rw [AlgEquiv.commutes, Polynomial.algebraMap_apply, Polynomial.eval₂_C]
      simp [paramHom, biParHom, MvPolynomial.algebraMap_eq]
    · fin_cases i
      · change paramHom ε₁ ε₂ ψ Par.e₁ = Polynomial.eval₂ (biParHom ε₁ ε₂) ψ (psiEquiv Par.e₁)
        rw [paramHom_e₁, psiEquiv_e₁, Polynomial.eval₂_C, biParHom_e₁]
      · change paramHom ε₁ ε₂ ψ Par.e₂ = Polynomial.eval₂ (biParHom ε₁ ε₂) ψ (psiEquiv Par.e₂)
        rw [paramHom_e₂, psiEquiv_e₂, Polynomial.eval₂_C, biParHom_e₂]
      · change paramHom ε₁ ε₂ ψ Par.ψ = Polynomial.eval₂ (biParHom ε₁ ε₂) ψ (psiEquiv Par.ψ)
        rw [paramHom_ψ, psiEquiv_ψ, Polynomial.eval₂_X]
  exact congrArg (fun f : Par →+* R => f P) h

end Eval

/-- The leading coefficient of a polynomial in `ψ`, as an element of `ℚ[ε₁, ε₂, ψ]` that does not depend on `ψ`. -/
def lcPsi (P : Par) : Par := psiEquiv.symm (Polynomial.C (psiEquiv P).leadingCoeff)

namespace W1Inf

/-- **The vacuum Kac determinant of weight `d` as a polynomial in `ψ`** with coefficients in `ℚ[ε₁, ε₂]`. -/
def vacDetPoly (d : ℕ) : Polynomial BiPar := psiEquiv (vacDet d)

/-- The vacuum Kac determinant is not zero as a polynomial in `ψ`. -/
theorem vacDetPoly_ne_zero (d : ℕ) : vacDetPoly d ≠ 0 :=
  (map_ne_zero_iff _ psiEquiv.injective).mpr (vacDet_ne_zero d)

end W1Inf

end W1Infinity
