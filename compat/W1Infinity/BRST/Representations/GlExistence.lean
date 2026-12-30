module

public import W1Infinity.OldName
public import VertexAlgebraTools.Representations.Existence

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.Existence`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (exists_isCovariant isContravariant_iff_evenOdd isCovariant_iff_evenOdd
  isHighest_monomial isSymIndex_indicator)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (inHook)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (exists_embedding finite inHook wt_nonneg)
end W1Infinity.BRST.GlRep.IsCovariant

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (exists_isCovariant)
end W1Infinity.BRST.GlRep.IsIrreducible

old_name W1Infinity.BRST.GlRep.exists_isHighest_strip := VertexAlgebraTools.GlRep.exists_isHighest_diagramStrip
