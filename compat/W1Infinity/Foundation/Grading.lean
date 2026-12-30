module

public import VertexAlgebraTools.Conformal.Gradings

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Conformal.Gradings`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Foundation
export VertexAlgebraTools (WeightGrading isInternal_of_proj virasoroElement_mode_apply)
end W1Infinity.Foundation

namespace W1Infinity.Foundation.WeightGrading
export VertexAlgebraTools.WeightGrading (BoundedBelow CFTType FiniteType Free IsCompatible T_mem isInternal mk
  ofZGraded ofZGraded_wt prod_eq_zero_of_cftType prod_mem vac_mem wt)
end W1Infinity.Foundation.WeightGrading

namespace W1Infinity.Foundation.WeightGrading.CFTType
export VertexAlgebraTools.WeightGrading.CFTType (boundedBelow)
end W1Infinity.Foundation.WeightGrading.CFTType

namespace W1Infinity.Foundation.WeightGrading.IsCompatible
export VertexAlgebraTools.WeightGrading.IsCompatible (mk mode_zero omega_mem)
end W1Infinity.Foundation.WeightGrading.IsCompatible
