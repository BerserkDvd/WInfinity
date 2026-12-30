module

public import VertexAlgebraTools.Representations.Weights

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Representations.Weights`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (IsOrder idxOf_map_of_injective wt_eq_of_act_ne_zero)
end W1Infinity.BRST

namespace W1Infinity.BRST.GlRep
export VertexAlgebraTools.GlRep (HasWeight exists_of_op_apply_ne_zero exists_weight_part hasWeight_iff
  hasWeight_single op_apply wt_eq)
end W1Infinity.BRST.GlRep

namespace W1Infinity.BRST.GlRep.HasWeight
export VertexAlgebraTools.GlRep.HasWeight (map op)
end W1Infinity.BRST.GlRep.HasWeight

namespace W1Infinity.BRST.IsOrder
export VertexAlgebraTools.IsOrder (lt_or_lt mem mk nodup pairwise_iff reverse reverse_lt)
end W1Infinity.BRST.IsOrder
