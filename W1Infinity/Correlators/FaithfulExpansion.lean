module

public import W1Infinity.Correlators.HahnExpansion
public import W1Infinity.Foundation.FaithfulExpansion

/-!
# Recovering functions on configuration space from their expansions

The expansion in one fixed radial order suffices. The coefficients may lie in any
commutative ring, including a ring of dual numbers.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.Configuration

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Expansion of rational functions with poles along the diagonals is faithful. -/
theorem expand_injective : Function.Injective (expand R n) :=
  localization_expand_injective (Submonoid.powers (vandermonde n R)) (expand R n) expand_toConfig

/-- A single Laurent expansion recovers the rational function from its coefficients. -/
theorem eq_iff_expand_coeff (f g : ConfigRing n R) :
    f = g ↔ ∀ e, Ser.coeff (expand R n f) e = Ser.coeff (expand R n g) e :=
  ⟨by rintro rfl e; rfl, fun h => expand_injective (Ser.ext_coeff h)⟩

/-- Any Hahn expansion preserving scalars and the ordered coordinates is faithful. -/
theorem Ser.hahnExpansion_injective (ρ : ConfigRing n R →+* HahnSeries (Lex (Fin n → ℤ)) R)
    (hz : ∀ i, ρ (ConfigRing.z i) = hahnVar R i) (hc : ∀ r, ρ (algebraMap R _ r) = HahnSeries.C r) :
    Function.Injective ρ := by
  intro f g h
  apply expand_injective
  apply toHahn_injective
  rw [toHahn_expand ρ hz hc, toHahn_expand ρ hz hc, h]

end W1Infinity
