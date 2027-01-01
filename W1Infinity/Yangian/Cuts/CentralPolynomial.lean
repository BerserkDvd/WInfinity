module

public import W1Infinity.Yangian.InducedModules.RightBasis
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.AlgebraTower

/-!
# The polynomial extension of the M2 algebra

The evaluation homomorphism uses the central letter of the gluing presentation,
which is minus the Yangian level mode. The ordered bases turn evaluation into
a bijection by matching every coefficient and every exponent.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Yangian.Shifted

open VertexAlgebraTools AffineYangian Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p : R)

local notation "B" => shifted s p
local notation "Y" => AffineYangian s p
local notation "A" => M2 s p

/-- The M2 homomorphism with codomain restricted to the origin chart. -/
def intoShifted : (A) →ₐ[R] (B) :=
  (m2ToYangian s p).codRestrict (B) (fun x => range_le_shifted s p ⟨x, rfl⟩)

/-- The central variable of the gluing presentation, inside the shifted algebra. -/
def centralLetter : B :=
  ⟨-psi s p 0, neg_mem ((shifted_le_iff.mp (le_refl (B))).2.2 0)⟩

/-- Polynomial evaluation with noncommuting coefficients in the M2 algebra. -/
def centralEvaluation : Polynomial (A) →ₐ[R] (B) where
  toRingHom := eval₂RingHom' (intoShifted s p).toRingHom (centralLetter s p) (fun x =>
    Subtype.ext (show Commute (m2ToYangian s p x) (psi s p 0) from psi_zero_comm _).neg_right.eq)
  commutes' r := by
    rw [Polynomial.algebraMap_apply]
    change eval₂ _ _ (C _) = _
    rw [eval₂_C]
    exact (intoShifted s p).commutes r

/-- A constant coefficient acts through the M2 embedding. -/
@[simp] theorem centralEvaluation_C (x : A) : centralEvaluation s p (C x) = intoShifted s p x :=
  eval₂_C _ _

/-- The indeterminate represents the chosen central generator. -/
@[simp] theorem centralEvaluation_X : centralEvaluation s p X = centralLetter s p :=
  eval₂_X _ _

variable {s p}

/-- Matching the two ordered bases proves bijectivity of central evaluation. -/
theorem centralEvaluation_bijective_of_loop
    (v : Module.Basis (ℕ × OrderedWord loopOrder) R (Y)) (hv : ∀ i, v i = loopWord s p i)
    (hs : Submodule.span R (Set.range (chartWord s p (r := chartOrder))) = (m2ToYangian s p).range.toSubmodule)
    (hi : Function.Injective (m2ToYangian s p)) : Function.Bijective (centralEvaluation s p) := by
  obtain ⟨c, hc⟩ := chart_basis_of_loop v hv hs
  obtain ⟨b, hb⟩ := shifted_basis_of_loop v hv hs
  let i := AlgEquiv.ofInjective (m2ToYangian s p) hi
  let d := (c.map i.symm.toLinearEquiv).smulTower (Polynomial.basisMonomials (A))
  let e := d.equiv b (Equiv.prodComm _ _)
  have he : (centralEvaluation s p).toLinearMap = e.toLinearMap := by
    apply d.ext
    rintro ⟨j, n⟩
    change centralEvaluation s p (d (j, n)) = d.equiv b _ (d (j, n))
    rw [Module.Basis.equiv_apply]
    apply Subtype.ext
    simp only [d, Module.Basis.smulTower_apply, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
      Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow, Polynomial.smul_eq_C_mul,
      map_mul, map_pow, centralEvaluation_C, centralEvaluation_X, hb, Equiv.prodComm_apply]
    change m2ToYangian s p (i.symm (c j)) * (-psi s p 0)^n = (-psi s p 0)^n * chartWord s p j
    have h : m2ToYangian s p (i.symm (c j)) = chartWord s p j := by
      change (i (i.symm (c j)) : Y) = _
      rw [i.apply_symm_apply, hc]
    rw [h]
    exact ((show Commute (chartWord s p j) (psi s p 0) from psi_zero_comm _).neg_right.pow_right n).eq
  change Function.Bijective (centralEvaluation s p).toLinearMap
  rw [he]
  exact e.bijective

end W1Infinity.Yangian.Shifted
