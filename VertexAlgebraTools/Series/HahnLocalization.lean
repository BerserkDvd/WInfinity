module

public import VertexAlgebraTools.Series.Hahn

/-!
# Comparing Laurent and Hahn expansions on a polynomial localization

Let `A` be the localization of the ring of polynomials in `x₀, …, x_{n-1}` at a multiplicative set, which can be
arbitrary. Let `θ : A → Ser R n` and `ρ : A → HahnSeries (Lex (Fin n → ℤ)) R` be homomorphisms of rings that are the
usual expansions on polynomials (`polyExpand`, `hahnPoly`). Then `Ser.toHahn (θ f) = ρ f` for all `f ∈ A`
(`Ser.toHahn_localization`).

*Proof.* One multiplies by a denominator of `f`. Its image in the ring of Hahn series is invertible, and `Ser.toHahn` is
compatible with the multiplication by polynomials (`Ser.toHahn_poly_mul`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.Ser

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

end VertexAlgebraTools.Ser
