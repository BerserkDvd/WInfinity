module

public import W1Infinity.Correlators.Hahn
public import Mathlib.RingTheory.Localization.Defs

/-!
# Comparing Laurent and Hahn expansions on a polynomial localization

It suffices to compare the two maps on polynomials. The images of denominators in the
Hahn ring are units, so the polynomial multiplication rule for `Ser.toHahn` suffices.
No choice of multiplicative set or assumptions on the poles are needed.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Ser

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Laurent and Hahn expansions agreeing on the polynomial ring agree on its localization. -/
theorem toHahn_localization (M : Submonoid (MvPolynomial (Fin n) R))
    {A : Type*} [CommRing A] [Algebra (MvPolynomial (Fin n) R) A] [IsLocalization M A]
    (θ : A →+* Ser R n) (ρ : A →+* HahnSeries (Lex (Fin n → ℤ)) R)
    (ht : ∀ p, θ (algebraMap (MvPolynomial (Fin n) R) A p) = polyExpand R n p)
    (hp : ∀ p, ρ (algebraMap (MvPolynomial (Fin n) R) A p) = hahnPoly R n p)
    (f : A) : toHahn (θ f) = ρ f := by
  obtain ⟨⟨p, d⟩, hd⟩ := IsLocalization.surj M f
  have h1 : f * algebraMap (MvPolynomial (Fin n) R) A d.val = algebraMap (MvPolynomial (Fin n) R) A p := hd
  have hu := (IsLocalization.map_units A d).map ρ
  refine hu.mul_left_cancel ?_
  rw [← map_mul, mul_comm _ f, h1, hp, hp, ← toHahn_poly_mul, ← ht, ← map_mul, mul_comm _ f, h1,
    ht, ← mul_one (polyExpand R n p), toHahn_poly_mul, toHahn_one, mul_one]

end W1Infinity.Ser
