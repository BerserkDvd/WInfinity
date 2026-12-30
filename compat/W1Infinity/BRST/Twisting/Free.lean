module

public import VertexAlgebraTools.ModeLocalization.FreeModules

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.ModeLocalization.FreeModules`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.ModeLocalization (linearIndependent_twDiv_comm linearIndependent_twDiv_of_free
  span_twDiv_comm span_twDiv_of_free twAct_pow_twDiv_of_commute twDiv_pow_apply twDiv_zero_left)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting.Tw
export VertexAlgebraTools.ModeLocalization.Tw (basisOfFree basisOfFree_apply)
end W1Infinity.BRST.Twisting.Tw
