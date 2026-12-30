module

public import VertexAlgebraTools.DifferentialOperators.CommutingDerivations

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.CommutingDerivations`.
This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra
export VertexAlgebraTools (CommDerivFamily)
end W1Infinity.Algebra

namespace W1Infinity.Algebra.CommDerivFamily
export VertexAlgebraTools.CommDerivFamily (comm deriv end_commute iterMulti iterMulti_add iterMulti_add_end
  iterMulti_algebraMap iterMulti_leibniz iterMulti_one_ring iterMulti_single iterMulti_single_one iterMulti_zero
  matrix mk ofSingle)
end W1Infinity.Algebra.CommDerivFamily
