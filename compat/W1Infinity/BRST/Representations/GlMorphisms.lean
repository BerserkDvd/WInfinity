module

public import VertexAlgebraTools.Representations.Morphisms

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.Morphisms`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (Equivalent IsBalanced IsHom isContravariant_iff isContravariant_shift
  isCovariant_shift isHighest_twist isInvariant_range map_signOp_of_balanced ofWeights weightParity
  weightParity_shift)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.Equivalent
export VertexAlgebraTools.GlRep.Equivalent (refl symm trans)
end W1Infinity.BRST.GlRep.Equivalent

namespace W1Infinity.BRST.GlRep.IsBalanced
export VertexAlgebraTools.GlRep.IsBalanced (exists_subrep signOp_mem)
end W1Infinity.BRST.GlRep.IsBalanced

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (exists_isLowest)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (exists_equivalent of_equiv unique)
end W1Infinity.BRST.GlRep.IsCovariant

namespace W1Infinity.BRST.GlRep.IsHighest
export VertexAlgebraTools.GlRep.IsHighest (map of_map)
end W1Infinity.BRST.GlRep.IsHighest

namespace W1Infinity.BRST.GlRep.IsHom
export VertexAlgebraTools.GlRep.IsHom (comp map_op map_sign map_signOp mk restrict shift symm)
end W1Infinity.BRST.GlRep.IsHom

namespace W1Infinity.BRST.GlRep.IsInvariant
export VertexAlgebraTools.GlRep.IsInvariant (comap map span_weight)
end W1Infinity.BRST.GlRep.IsInvariant

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (exists_equivalent isBalanced of_equiv)
end W1Infinity.BRST.GlRep.IsIrreducible
