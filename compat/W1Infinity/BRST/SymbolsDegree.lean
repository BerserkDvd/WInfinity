module

public import VertexAlgebraTools.LeadingTerms.Degrees

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.LeadingTerms.Degrees`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (creation_mem_degSpan degSpan letterDer_mem_degSpan letterHom_mem_degSpan
  map_mem_rankLT mem_degSpan_iff mem_span_of_degOp vac_mem_degSpan)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsSymbol
export VertexAlgebraTools.LinearOPE.IsSymbol (exists_lift exists_lift_prod mem_degSpan mem_degSpan_prod)
end W1Infinity.BRST.LinearOPE.IsSymbol
