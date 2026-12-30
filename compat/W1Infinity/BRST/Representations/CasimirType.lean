module

public import W1Infinity.OldName
public import VertexAlgebraTools.Representations.Casimir
public import VertexAlgebraTools.Representations.CasimirValues

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.Casimir` and
`VertexAlgebraTools.Representations.CasimirValues`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (casimirNumber casimirNumber_reverse contentSum)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (casimir_apply sum_wt)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (casimir_apply sum_wt)
end W1Infinity.BRST.GlRep.IsCovariant

namespace W1Infinity.BRST.GlRep.IsHighest
export VertexAlgebraTools.GlRep.IsHighest (casimir_apply)
end W1Infinity.BRST.GlRep.IsHighest

namespace W1Infinity.BRST.GlRep.IsIrreducible
export VertexAlgebraTools.GlRep.IsIrreducible (sum_wt)
end W1Infinity.BRST.GlRep.IsIrreducible

old_name W1Infinity.BRST.casimirNumber_reading := VertexAlgebraTools.casimirNumber_diagramReading
