module

public import W1Infinity.Yangian.Basis.Descent
public import W1Infinity.Yangian.Basis.Filtration
public import W1Infinity.Yangian.Gluing.Injection

/-!
# Induction from the origin chart for arbitrary parameters

The Yangian is free as a right module over the shifted algebra, with the
ordered negative words as basis. The shifted algebra is the polynomial
extension of the M2 algebra by the central variable.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.Shifted

variable {R : Type*} [CommRing R] [Algebra ℚ R] (s p : R)

/-- The nonnegative words without central powers are a basis of the embedded M2 algebra. -/
theorem chart_basis :
    ∃ b : Module.Basis (OrderedWord chartOrder) R (m2ToYangian s p).range,
      ∀ i, (b i : AffineYangian s p) = chartWord s p i := by
  obtain ⟨v, hv⟩ := loop_basis s p loopOrder
  exact chart_basis_of_loop v hv (chart_span s p chartOrder)

/-- The nonnegative words with independent central powers are a basis of the shifted algebra. -/
theorem shifted_basis :
    ∃ b : Module.Basis (ℕ × OrderedWord chartOrder) R (shifted s p),
      ∀ i, (b i : AffineYangian s p) = shiftedWord s p i := by
  obtain ⟨v, hv⟩ := loop_basis s p loopOrder
  exact shifted_basis_of_loop v hv (chart_span s p chartOrder)

/-- The basis for right induction is indexed by finite multiplicities on pairs of naturals. -/
theorem right_basis :
    ∃ w : Module.Basis ((ℕ × ℕ) →₀ ℕ) (shifted s p).op (AffineYangian s p),
      ∀ m, w m = lowerWord s p m := by
  obtain ⟨v, hv⟩ := loop_basis s p loopOrder
  exact right_basis_of_loop v hv (chart_span s p chartOrder)

/-- Freeness on the right, including at parameters without roots in the base ring. -/
theorem right_free : Module.Free (shifted s p).op (AffineYangian s p) := by
  obtain ⟨v, _⟩ := right_basis s p
  exact Module.Free.of_basis v

/-- Central evaluation is an isomorphism for every pair of parameters. -/
theorem centralEvaluation_bijective : Function.Bijective (centralEvaluation s p) := by
  obtain ⟨v, hv⟩ := loop_basis s p loopOrder
  exact centralEvaluation_bijective_of_loop v hv (chart_span s p chartOrder) (m2ToYangian_injective s p)

/-- The origin chart is the polynomial algebra over M2 with variable sent to minus the level. -/
def polynomialEquiv : Polynomial (M2 s p) ≃ₐ[R] shifted s p :=
  AlgEquiv.ofBijective _ (centralEvaluation_bijective s p)

/-- Constants in the polynomial chart are the M2 image. -/
@[simp] theorem polynomialEquiv_C (x : M2 s p) :
    polynomialEquiv s p (Polynomial.C x) = intoShifted s p x := centralEvaluation_C s p x

/-- The polynomial variable represents the independent central generator. -/
@[simp] theorem polynomialEquiv_X :
    polynomialEquiv s p Polynomial.X = centralLetter s p := centralEvaluation_X s p

end W1Infinity.YangianCharts
