module

public import VertexAlgebraTools.Representations.PolynomialRepresentations

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.PolynomialRepresentations`.
This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (IsPolynomial IsSumContravariant IsSumCovariant TensorIndex
  exists_isSumCovariant_of_isInvariant isPolynomial_of_form isPolynomial_sym isPolynomial_vectorRep tensorPower
  tensorPower_exists_isSumCovariant)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (isPolynomial)
end W1Infinity.BRST.GlRep.IsCovariant

namespace W1Infinity.BRST.GlRep.IsPolynomial
export VertexAlgebraTools.GlRep.IsPolynomial (exists_isSumCovariant exists_subrep exists_subrep_of_isHighest
  of_equivalent of_injective restrict tensor tensorPower)
end W1Infinity.BRST.GlRep.IsPolynomial

namespace W1Infinity.BRST.GlRep.IsSumCovariant
export VertexAlgebraTools.GlRep.IsSumCovariant (comp_equiv exists_finset exists_hom of_equivalent)
end W1Infinity.BRST.GlRep.IsSumCovariant
