module

public import VertexAlgebraTools.Representations.ContravariantTypes

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.ContravariantTypes`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (dual_tensorPower_exists_isSumContravariant dual_vectorRep isCovariant_iff
  isHom_signEquiv isSumContravariant_iff map_twist_op signEquiv twist_sigma twist_signOp twist_tensor
  twist_tensorPower twist_twist_equivalent)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.Equivalent
export VertexAlgebraTools.GlRep.Equivalent (isContravariant_iff isCovariant_iff tensorPower twist)
end W1Infinity.BRST.GlRep.Equivalent

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (exists_equivalent exists_fin_basis restrict tensor_sym unique)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsHom
export VertexAlgebraTools.GlRep.IsHom (twist)
end W1Infinity.BRST.GlRep.IsHom

namespace W1Infinity.BRST.GlRep.IsSumContravariant
export VertexAlgebraTools.GlRep.IsSumContravariant (of_equivalent)
end W1Infinity.BRST.GlRep.IsSumContravariant
