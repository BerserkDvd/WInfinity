module

public import VertexAlgebraTools.Representations.BlockTypes

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.BlockTypes`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (IsBlockPair)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsBlockPair
export VertexAlgebraTools.GlRep.IsBlockPair (exists_incl exists_lowest exists_map irreducible irreducible₁
  irreducible₂ mk)
end W1Infinity.BRST.GlRep.IsBlockPair

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (isBlockPair)
end W1Infinity.BRST.GlRep.IsContravariant
