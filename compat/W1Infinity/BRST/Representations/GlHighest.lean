module

public import VertexAlgebraTools.Representations.HighestVectors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.HighestVectors`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (IsHighest IsLowest exists_isHighest isLowest_iff satisfies_op)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsHighest
export VertexAlgebraTools.GlRep.IsHighest (eq_bot exists_eq_smul mk ne_zero op_apply_eq_zero raise unique weight)
end W1Infinity.BRST.GlRep.IsHighest

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (exists_equiv family)
end W1Infinity.BRST.GlRep.IsIrreducible

namespace W1Infinity.BRST.GlRep.IsLowest
export VertexAlgebraTools.GlRep.IsLowest (lower mk ne_zero weight)
end W1Infinity.BRST.GlRep.IsLowest
