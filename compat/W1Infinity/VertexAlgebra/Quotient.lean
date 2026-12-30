module

public import W1Infinity.OldName
public import VertexAlgebraTools.Correlators.Quotients
public import VertexAlgebraTools.SimpleQuotients.Quotients

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Correlators.Quotients` and
`VertexAlgebraTools.SimpleQuotients.Quotients`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (NullQuotient VertexIdeal cor_quot nullFunctional nullFunctional_T nullFunctional_quot
  nullIdeal nullQuotient_rad vertexClosure_of_surjective)
end W1Infinity

namespace W1Infinity.VertexIdeal
export VertexAlgebraTools.VertexIdeal (Quotient carrier left mk proj proj_eq_zero proj_isVertexHom proj_surjective
  quot quotProd quotProd_proj quot_eq_zero quot_surjective right)
end W1Infinity.VertexIdeal

old_name W1Infinity.exists_equiv_nullQuotient := VertexAlgebraTools.exists_nullQuotient_equiv_of_sameCorrelators
