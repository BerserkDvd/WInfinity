module

public import W1Infinity.Foundation.HahnLocalization
public import W1Infinity.Correlators.Expansion

/-!
# Rational functions in the two rings of series

The iterated Laurent expansion of a rational function with poles on the diagonals agrees
with its Hahn expansion. The comparison follows by clearing a power of the Vandermonde.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Configuration

namespace Ser

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The expansion of rational functions in iterated Laurent series is their expansion in Hahn series** for the
lexicographic order: every ring homomorphism that sends the coordinates and the constants to themselves agrees with
`expand`. -/
theorem toHahn_expand (ρ : ConfigRing n R →+* HahnSeries (Lex (Fin n → ℤ)) R)
    (hz : ∀ i, ρ (ConfigRing.z i) = hahnVar R i) (hc : ∀ r, ρ (algebraMap R _ r) = HahnSeries.C r)
    (f : ConfigRing n R) : toHahn (expand R n f) = ρ f := by
  have hp : ∀ p : MvPolynomial (Fin n) R, ρ (ConfigRing.toConfig p) = hahnPoly R n p := by
    intro p
    have h : ρ.comp (ConfigRing.toConfig (n := n) (𝕜 := R)).toRingHom = hahnPoly R n := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change ρ (ConfigRing.toConfig (MvPolynomial.C r)) = _
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hc]
        exact (MvPolynomial.eval₂Hom_C _ _ r).symm
      · intro i
        exact (hz i).trans (MvPolynomial.eval₂Hom_X' _ _ i).symm
    exact congrArg (fun φ => φ p) h
  exact toHahn_localization (Submonoid.powers (vandermonde n R)) (expand R n) ρ expand_toConfig hp f

end Ser

end W1Infinity
