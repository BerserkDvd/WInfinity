module

public import VertexAlgebraTools.Representations.SupertraceTwist

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.SupertraceTwist`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (addStr addStr_act addStr_op addStr_signOp addStr_tensor addStr_zero dual_addStr
  isInvariant_addStr isIrreducible_addStr linComb_addStr)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsHom
export VertexAlgebraTools.GlRep.IsHom (addStr)
end W1Infinity.BRST.GlRep.IsHom

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (exists_casimir_addStr)
end W1Infinity.BRST.GlRep.IsIrreducible
