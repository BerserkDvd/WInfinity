module

public import VertexAlgebraTools.Representations.TensorOperators

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.TensorOperators`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (all_of_wt_eq_zero eq_zero_of_sum_powOp map_powOp powOp powOp_equivariant powOp_mem
  powOp_single wordOp)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep.TensorIndex
export VertexAlgebraTools.GlRep.TensorIndex (All)
end W1Infinity.BRST.GlRep.TensorIndex
