module

public import VertexAlgebraTools.Representations.SupertraceTwistTypes

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.SupertraceTwistTypes`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (addStrLabel colLen_addStrLabel_sub mem_addStrLabel notMem_addStrLabel rowLen_addStrLabel)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (addStr exists_isCovariant_addStr_iff)
end W1Infinity.BRST.GlRep.IsCovariant

namespace W1Infinity.BRST.GlRep.IsHighest
export VertexAlgebraTools.GlRep.IsHighest (addStr)
end W1Infinity.BRST.GlRep.IsHighest
