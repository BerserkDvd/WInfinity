module

public import W1Infinity.Correlators.Series
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Polynomials in the coordinates of iterated Laurent series

The map sends each variable to the corresponding Laurent coordinate and constants to constant series.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open Ser

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Polynomials as series. -/
def polyExpand (R : Type u) [CommRing R] (n : ℕ) : MvPolynomial (Fin n) R →+* Ser R n :=
  MvPolynomial.eval₂Hom (const R n) x

/-- The image of each variable is its Laurent coordinate. -/
theorem polyExpand_X (i : Fin n) : polyExpand R n (MvPolynomial.X i) = x i :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- A scalar expands as a constant series. -/
theorem polyExpand_C (r : R) : polyExpand R n (MvPolynomial.C r) = const R n r :=
  MvPolynomial.eval₂Hom_C _ _ _

end W1Infinity
