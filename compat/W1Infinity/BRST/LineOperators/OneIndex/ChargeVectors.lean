module

public import VertexAlgebraTools.FreePairs.ChargeVectors
public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreePairs.ChargeVectors` and
`VertexAlgebraTools.OperatorProducts.AffineGlAndPairs`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (IsChargeVector SameIndex bilinear_op bosonVector bosonVector_succ
  exists_isChargeVector_of_odd fermionVector isChargeVector_bosonVector isChargeVector_fermionVector op_bosonVector
  pairCharge pair_op_op swap_op_bosonVector swap_op_bosonVector_pos)
end W1Infinity.BRST

namespace W1Infinity.BRST.IsChargeVector
export VertexAlgebraTools.IsChargeVector (energy mk ne_zero pos zero)
end W1Infinity.BRST.IsChargeVector
