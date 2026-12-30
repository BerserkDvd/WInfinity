module

public import VertexAlgebraTools.Modules.SpectralFlowByCurrent

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Modules.SpectralFlowByCurrent`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (superShiftCoeff superShiftCoeff_eq superShiftCoeff_zero)
end W1Infinity.BRST

namespace W1Infinity.BRST.LinearOPE.Flow
export VertexAlgebraTools.LinearOPE.SpectralFlow (GeneratedBy)
end W1Infinity.BRST.LinearOPE.Flow

namespace W1Infinity.BRST.LinearOPE.Flow.GeneratedBy
export VertexAlgebraTools.LinearOPE.SpectralFlow.GeneratedBy (ge_two mk module_act module_act_hom
  module_act_of_commute one par smul_superShiftCoeff superShiftCoeff_hom zero)
end W1Infinity.BRST.LinearOPE.Flow.GeneratedBy
