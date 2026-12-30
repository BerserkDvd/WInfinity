module

public import VertexAlgebraTools.Representations.ZeroWeightPart

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.ZeroWeightPart`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (IsZeroAt act_inr_of_isZeroAt disjoint_range_pairOp isZeroAt_of_act_ne_zero
  ker_pairOp mapDomain_zeroPart_act pairHomotopy pairHomotopy_d pairHomotopy_d_of_isZeroAt pairOp pairOp'
  pairOp_pairOp pairOp_single pairWeight setIncl_zeroPart_op zeroPart)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (wt_nonpos zeroPart)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (zeroPart)
end W1Infinity.BRST.GlRep.IsIrreducible
