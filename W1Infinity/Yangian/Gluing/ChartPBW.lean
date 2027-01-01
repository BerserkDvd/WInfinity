module

public import W1Infinity.Yangian.Basis.PBW
public import W1Infinity.Yangian.Induction.Right
public import W1Infinity.Yangian.Restriction.M2Highest
import VertexAlgebraTools.LinearAlgebra.ProductCoordinates

/-!
# A triangular basis at the origin and its specialization to M2

The old negative words are a free right basis. Read their coordinates
in the mixed PBW basis. Then evaluate the central variable at any scalar.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.Shifted W1Infinity.Yangian.Shifted.PBW

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p : R)
  (r : ℕ × ℕ → ℕ × ℕ → Prop) [Std.Antisymm r] [Std.Total r] [IsTrans _ r]

/-- The powers of the central letter times the ordered words in the triangular letters with nonnegative second index
are a basis of the shifted algebra. -/
theorem shifted_triangular_basis :
    ∃ w : Module.Basis (ℕ × OrderedWord r) R (shifted s p), ∀ i, w i = chartPower r s p i := by
  obtain ⟨b, hb⟩ := family_basis s p (block r) true
  obtain ⟨u, hu⟩ := right_basis s p
  apply basis_of_right_products _ u 0 _ (b.reindex (Shifted.PBW.cutIndex r).symm)
  intro i j
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, hb, hu, familyWord_cut]

/-- The triangular letters of M2 at scalar level z. -/
def m2Letter (z : R) (i : ℕ × ℕ) : M2 s p :=
  atLevel (centralEvaluation_bijective s p) z (chartLetter s p i)

/-- All ordered products of the specialized triangular letters, without the central letter. -/
theorem m2_triangular_basis (z : R) :
    ∃ w : Module.Basis (OrderedWord r) R (M2 s p), ∀ i, w i = (i.val.map (m2Letter s p z)).prod := by
  obtain ⟨b, hb⟩ := shifted_triangular_basis s p r
  let e := (polynomialEquiv s p).symm
  let v := fun i => e (chartProduct r s p i)
  have he (n : ℕ) (i : OrderedWord r) : b.map e.toLinearEquiv (n, i) = Polynomial.X^n * v i := by
    have hx : e (centralLetter s p) = Polynomial.X := by
      rw [← polynomialEquiv_X]
      exact (polynomialEquiv s p).symm_apply_apply _
    rw [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, hb, chartPower, map_mul, map_pow, hx]
  obtain ⟨w, hw⟩ := basis_of_polynomial_products v _ he (polynomialAt s p z)
    (fun _ => Polynomial.eval₂_C _ _) (-z) (Polynomial.eval₂_X _ _)
  refine ⟨w, fun i => ?_⟩
  rw [hw]
  change atLevel (centralEvaluation_bijective s p) z (chartProduct r s p i) = _
  rw [chartProduct, map_list_prod, List.map_map]
  rfl

end W1Infinity.YangianCharts
