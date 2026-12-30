module

public import W1Infinity.OldName
public import VertexAlgebraTools.OperatorProducts.Commutants
public import VertexAlgebraTools.Representations.PieriExistence

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.OperatorProducts.Commutants` and
`VertexAlgebraTools.Representations.PieriExistence`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (degree_mul_evalOp evalMap evalMap_op evalMap_surjective mulAll_single_sub
  mult_shift_tensor ne_none_iff_mem_range op_mul_evalOp op_none_evalMap op_none_none_some_none op_some_none_comm
  op_some_none_evalMap op_some_some_some_none symAll_induction)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.IsContravariant
export VertexAlgebraTools.GlRep.IsContravariant (mem_of_tensor_row mem_of_tensor_sym)
end W1Infinity.BRST.GlRep.IsContravariant

namespace W1Infinity.BRST.GlRep.IsCovariant
export VertexAlgebraTools.GlRep.IsCovariant (eq_zero_of_ne mem_of_tensor_row mem_of_tensor_sym)
end W1Infinity.BRST.GlRep.IsCovariant

namespace W1Infinity.BRST.GlRep.IsHorizontalStrip
export VertexAlgebraTools.GlRep.IsHorizontalStrip (card_le_add)
end W1Infinity.BRST.GlRep.IsHorizontalStrip

old_name W1Infinity.BRST.GlRep.evalMap_pair := VertexAlgebraTools.GlRep.evalMap_coordTensor
old_name W1Infinity.BRST.GlRep.optPar := VertexAlgebraTools.oneParity
