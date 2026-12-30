module

public import VertexAlgebraTools.BRST.ModuleIsomorphisms

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.ModuleIsomorphisms`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.ComplexModule
export VertexAlgebraTools.ComplexModule (IsModuleIso)
end W1Infinity.BRST.Cohomology.ComplexModule

namespace W1Infinity.BRST.Cohomology.ComplexModule.IsModuleIso
export VertexAlgebraTools.ComplexModule.IsModuleIso (K b c equivH equivH_act equivH_cls intertwines_numState map_Q
  map_mem_cocycles mem mem_coboundaries_iff mem_cocycles_iff mk num num_mem surj)
end W1Infinity.BRST.Cohomology.ComplexModule.IsModuleIso
