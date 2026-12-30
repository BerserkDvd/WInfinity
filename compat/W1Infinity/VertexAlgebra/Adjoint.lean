module

public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import VertexAlgebraTools.Constructions.SymmetricFields
public import VertexAlgebraTools.SimpleQuotients.ContravariantForms

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.SumsAndBinomials`,
`VertexAlgebraTools.Constructions.SymmetricFields` and `VertexAlgebraTools.SimpleQuotients.ContravariantForms`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (HasAdjoint esymField esymField_mem_commutant esymField_zero finiteSum_cut
  form_eq_zero_of_mem_rad map_esymField)
end W1Infinity

namespace W1Infinity.HasAdjoint
export VertexAlgebraTools.HasAdjoint (add esymField mul smul vac zero)
end W1Infinity.HasAdjoint
