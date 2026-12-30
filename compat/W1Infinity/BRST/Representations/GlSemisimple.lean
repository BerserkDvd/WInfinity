module

public import VertexAlgebraTools.Representations.CompleteReducibility

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.CompleteReducibility`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (HasRationalForm IsIrreducibleOn IsRationalForm gen gen_le isInvariant_gen
  isIrreducible_iff_range mem_gen)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.HasRationalForm
export VertexAlgebraTools.GlRep.HasRationalForm (exists_decomposition exists_isCompl iSup_gen isIrreducibleOn_gen)
end W1Infinity.BRST.GlRep.HasRationalForm

namespace W1Infinity.BRST.GlRep.IsInvariant
export VertexAlgebraTools.GlRep.IsInvariant (iSup inf sup)
end W1Infinity.BRST.GlRep.IsInvariant
