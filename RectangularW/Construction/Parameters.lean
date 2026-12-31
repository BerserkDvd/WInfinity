module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

import VertexAlgebraTools.Algebra.RationalScalars

/-!
# The ring of the parameters `ε₁`, `ε₃`, `c`

`MatPar` is the polynomial ring `ℚ[ε₁, ε₃, c]`. Three elements of a commutative `ℚ`-algebra `R` are the same as a
homomorphism `MatPar → R` (`matParHom`, `matPar_hom_ext`). So a statement on polynomials in the parameters gives a
statement for all values of the parameters in all commutative `ℚ`-algebras. In `MatPar` the parameter `ε₃` is not a zero
divisor (`MatPar.isSMulRegular_e₃`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools

/-- The polynomial ring `ℚ[ε₁, ε₃, c]` of the parameters. -/
abbrev MatPar : Type := MvPolynomial (Fin 3) ℚ

namespace MatPar

/-- The parameter `ε₁`. -/
def e₁ : MatPar := MvPolynomial.X 0

/-- The parameter `ε₃`. -/
def e₃ : MatPar := MvPolynomial.X 1

/-- The parameter `c`. -/
def c : MatPar := MvPolynomial.X 2

/-- `ε₃` is not a zero divisor in the polynomial ring. -/
theorem isSMulRegular_e₃ : IsSMulRegular MatPar e₃ := fun _ _ h => mul_left_cancel₀ (MvPolynomial.X_ne_zero _) h

end MatPar

/-- Specialization of the parameters: the homomorphism `ℚ[ε₁, ε₃, c] → R`. -/
def matParHom {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₃ c : R) : MatPar →+* R :=
  MvPolynomial.eval₂Hom (algebraMap ℚ R) ![ε₁, ε₃, c]

section ParHom

variable {R : Type*} [CommRing R] [Algebra ℚ R] (ε₁ ε₃ c : R)

/-- The value of the variable `ε₁`. -/
@[simp] theorem matParHom_e₁ : matParHom ε₁ ε₃ c MatPar.e₁ = ε₁ := MvPolynomial.eval₂Hom_X' _ _ 0

/-- The value of the variable `ε₃`. -/
@[simp] theorem matParHom_e₃ : matParHom ε₁ ε₃ c MatPar.e₃ = ε₃ := MvPolynomial.eval₂Hom_X' _ _ 1

/-- The value of the variable `c`. -/
@[simp] theorem matParHom_c : matParHom ε₁ ε₃ c MatPar.c = c := MvPolynomial.eval₂Hom_X' _ _ 2

/-- Two homomorphisms on the ring of the parameters are equal if they agree on `ε₁`, `ε₃` and `c`. -/
theorem matPar_hom_ext {A : Type*} [Ring A] {f g : MatPar →+* A} (h₁ : f MatPar.e₁ = g MatPar.e₁)
    (h₃ : f MatPar.e₃ = g MatPar.e₃) (hc : f MatPar.c = g MatPar.c) : f = g :=
  MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by fin_cases i; exacts [h₁, h₃, hc]

/-- The specialization of the parameters is compatible with ring homomorphisms. -/
theorem ringHom_comp_matParHom {R' : Type*} [CommRing R'] [Algebra ℚ R'] (f : R →+* R') :
    f.comp (matParHom ε₁ ε₃ c) = matParHom (f ε₁) (f ε₃) (f c) :=
  matPar_hom_ext (by simp) (by simp) (by simp)

end ParHom

end RectangularW
