module

public import VertexAlgebraTools.Representations.OddReflections

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.OddReflections`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (IsContravariant IsCovariant op_op_self)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (exists_isHighest)
end W1Infinity.BRST.GlRep.IsCovariant

namespace W1Infinity.BRST.GlRep.IsHighest
export VertexAlgebraTools.GlRep.IsHighest (le_of_eq swap_of_eq swap_of_ne swap_of_ne')
end W1Infinity.BRST.GlRep.IsHighest

namespace W1Infinity.BRST.IsOrder
export VertexAlgebraTools.IsOrder (perm swap)
end W1Infinity.BRST.IsOrder
