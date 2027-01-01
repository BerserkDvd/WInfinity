module

public import W1Infinity.Degenerate.AssignedProduct

/-!
# The finite particle quotient on an ordered tensor of bosons

The scalar representation uses exactly the concatenated lists of
particles. No extra positions are introduced by spectator crossings.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.Degenerate.BosonParameters

open VertexAlgebraTools GeneratingFunctions W1Infinity.W1Inf

variable {K : Type*} [Field K] [Algebra ℚ K] (E : BosonParameters K)

omit [Algebra ℚ K] in
/-- The kinds in a single block follow its particle list. -/
theorem fields_kinds (r : Fin 3) (L : List Assignment) (l : List (Fin 3)) :
    (E.fields r L l).map Prod.fst = l.map E.line := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [fields, List.map_cons, ih, List.map_cons]

omit [Algebra ℚ K] in
/-- Flattening the assignments gives the ordered kinds of all particles. -/
theorem lines_kinds (L : List Assignment) :
    (E.lines L).map Prod.fst = (L.flatMap Assignment.particles).map E.line := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    rw [lines, List.map_append, E.fields_kinds, ih, List.flatMap_cons, List.map_append]

/-- The cyclic module of the tensor ground vector is a module over the differential
operator image of precisely the assigned particles, with ordinary Laurent powers.
The proof also covers empty batches and all coincidences allowed by the crossing tests. -/
theorem quotient {A : Assignment} {L : List Assignment} (h : E.admissible (A :: L)) :
    let X := E.stack (E.factor A.kind A.particles) L
    let π := m2Action (E.e 0) (E.e 1) (E.total (E.level A.kind) L) X.carrier
    let U := cyclicSubspace π X.vector
    let f := particleHom (((A :: L).flatMap Assignment.particles).map E.line)
    ∃ ρ : f.range →ₐ[K] Module.End K U, ∀ d (x : U), (ρ (f.rangeRestrict d) x).val = π d x.val := by
  have he := EndpointProduct.factor (E.product h)
  rw [E.lines_kinds] at he
  exact he

end W1Infinity.Degenerate.BosonParameters
