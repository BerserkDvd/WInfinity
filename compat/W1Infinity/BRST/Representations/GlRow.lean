module

public import VertexAlgebraTools.Representations.SymmetricPowerType

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.SymmetricPowerType`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (mem_rowDiagram rowDiagram)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (isCovariant_sym isCovariant_trivialRep zeroAction_tensor)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (tensor_row)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (tensor_row)
end W1Infinity.BRST.GlRep.IsCovariant
