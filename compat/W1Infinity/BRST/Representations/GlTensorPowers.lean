module

public import VertexAlgebraTools.Representations.TensorPowers

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.TensorPowers`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (exists_isContravariant_tensorPower exists_isCovariant_tensorPower tensorPower_add)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (exists_hom_tensorPower)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (exists_hom_tensorPower)
end W1Infinity.BRST.GlRep.IsCovariant
