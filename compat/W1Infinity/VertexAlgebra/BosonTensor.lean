module

public import VertexAlgebraTools.FreeBosons.TensorProducts

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreeBosons.TensorProducts`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (bosonJoin bosonJoin_injective bosonSplit bosonSplit_joinLinear bosonSplit_left
  bosonSplit_right bosonSplit_surjective bosonTensorEquiv bosonTensorEquiv_apply joinLinear_bosonSplit)
end W1Infinity

namespace W1Infinity.IsBosonFamily
export VertexAlgebraTools.IsBosonFamily (append)
end W1Infinity.IsBosonFamily
