module

public import VertexAlgebraTools.Series.HahnExpansion
public import VertexAlgebraTools.Series.LocalizationExpansion

/-!
# Recovering functions on configuration space from their expansions

A rational function with poles on the diagonals `xᵢ = xⱼ` is determined by its expansion in the region `|x₀| < |x₁| < ⋯`
(`expand_injective`). So two such functions are equal if all coefficients of these expansions are equal
(`eq_iff_expand_coeff`). The ring of coefficients can be any commutative ring, for example a ring of dual numbers.

The same holds for every homomorphism from the ring of these functions to a ring of Hahn series that maps the constants
and the coordinates to themselves (`Ser.hahnExpansion_injective`).

*Source.* For rational functions with complex coefficients and arbitrary denominators the injectivity is stated in
H. Li, arXiv:math/0404110, Adv. Math. 202 (2006), 232–286, (2.4). It rests there on the fact that iterated Laurent
series over a field form a field.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools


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

end VertexAlgebraTools
