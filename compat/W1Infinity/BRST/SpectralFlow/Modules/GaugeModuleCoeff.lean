module

public import VertexAlgebraTools.MultiplicitySpaces.RealizedModules

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.MultiplicitySpaces.RealizedModules`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (IsRealization gaugeComplex_act_aux gaugeComplex_act_ghost gaugeComplex_act_inl
  gaugeComplex_act_matter gaugeComplex_eq_of_tmul gaugeModuleCoeffEquiv gaugeModuleCoeffEquiv_cls gaugeShiftMap
  gaugeShiftMap_tmul)
end W1Infinity.BRST

namespace W1Infinity.BRST.IsRealization
export VertexAlgebraTools.IsRealization (current graded isIso mem mem_stab mk pow range sign surj)
end W1Infinity.BRST.IsRealization
