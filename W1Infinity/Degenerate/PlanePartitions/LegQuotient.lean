module

public import W1Infinity.Degenerate.PlanePartitions.LegAdmissible
public import W1Infinity.Degenerate.TensorQuotient

/-!
# The quotient for three prescribed diagrams

For any nonempty stack ending outside the three cylinders, choose
the order of its kinds and the momenta by the slice construction.
The resulting cyclic module factors through the scalar representation
with precisely the three required numbers of particles.
-/

@[expose] public section

namespace W1Infinity.Degenerate.BosonParameters

open VertexAlgebraTools BoxSet GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] (E : BosonParameters K)

/-- The finite particle action for diagram data, including the actual counts of each kind. -/
theorem leg_quotient (hab : LinearIndependent ℚ ![E.e 0, E.e 1])
    {Λ : Fin 3 → YoungDiagram} {N : Box} (hne : N ≠ 0) (hN : N ∉ (legs Λ).boxes) :
    ∃ A L, LegRoute Λ N (A :: L) ∧
      (∀ k, ((A :: L).map Assignment.kind).count k = N k) ∧
      (∀ k, ((A :: L).flatMap Assignment.particles).count k = (Λ k).card) ∧
      E.admissible (A :: L) ∧
      let X := E.stack (E.factor A.kind A.particles) L
      let π := m2Action (E.e 0) (E.e 1) (E.total (E.level A.kind) L) X.carrier
      let U := cyclicSubspace π X.vector
      let f := particleHom (((A :: L).flatMap Assignment.particles).map E.line)
      ∃ ρ : f.range →ₐ[K] Module.End K U, ∀ d (x : U), (ρ (f.rangeRestrict d) x).val = π d x.val := by
  obtain ⟨l, R⟩ := LegRoute.exists_of_outside hN
  cases l with
  | nil => exact (hne (funext fun k => (R.bosons k).symm)).elim
  | cons A L =>
    have h := R.admissible hab
    exact ⟨A, L, R, R.bosons, R.particles hN, h, E.quotient h⟩

end W1Infinity.Degenerate.BosonParameters
