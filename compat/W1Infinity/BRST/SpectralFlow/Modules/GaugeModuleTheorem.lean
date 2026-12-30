module

public import W1Infinity.OldName
public import VertexAlgebraTools.MultiplicitySpaces.ModuleReductionTheorem

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.MultiplicitySpaces.ModuleReductionTheorem`.
This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (gaugeModuleEquiv gaugeModuleEquiv_apply isHom_gaugeModuleEquiv subsingleton_gaugeModuleH)
end W1Infinity.BRST

namespace W1Infinity.BRST.IsRealization
export VertexAlgebraTools.IsRealization (homsEquiv homsEquiv_apply mem_moduleHoms_iff)
end W1Infinity.BRST.IsRealization

old_name W1Infinity.BRST.gaugeShiftMap_moduleLineVec := VertexAlgebraTools.gaugeShiftMap_moduleInvariantCocycle
old_name W1Infinity.BRST.moduleLineVec := VertexAlgebraTools.moduleInvariantCocycle
old_name W1Infinity.BRST.moduleLineVec_mem := VertexAlgebraTools.moduleInvariantCocycle_mem
old_name W1Infinity.BRST.moduleLineVec_mem_cocycles := VertexAlgebraTools.moduleInvariantCocycle_mem_cocycles
