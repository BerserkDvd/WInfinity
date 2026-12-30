module

public import VertexAlgebraTools.OperatorProducts.Limits

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.OperatorProducts.Limits`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LevelLimit
export VertexAlgebraTools.LinearOPE (HasLimit ScalarLimit)
end W1Infinity.BRST.LevelLimit

namespace W1Infinity.BRST.LevelLimit.HasLimit
export VertexAlgebraTools.LinearOPE.HasLimit (T add iter_T prod smul smul_zero sum sum_zero vac zero)
end W1Infinity.BRST.LevelLimit.HasLimit

namespace W1Infinity.BRST.LevelLimit.ScalarLimit
export VertexAlgebraTools.LinearOPE.ScalarLimit (mul mul_zero)
end W1Infinity.BRST.LevelLimit.ScalarLimit
