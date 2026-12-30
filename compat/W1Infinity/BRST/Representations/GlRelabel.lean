module

public import VertexAlgebraTools.Representations.Reindexing

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.Reindexing`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (isContravariant_relabel isCovariant_relabel isIrreducible_relabel relabel
  relabel_op relabel_symm)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (relabel)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (relabel)
end W1Infinity.BRST.GlRep.IsCovariant
