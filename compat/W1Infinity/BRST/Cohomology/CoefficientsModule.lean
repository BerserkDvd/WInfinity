module

public import VertexAlgebraTools.BRST.ModuleStructure

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.ModuleStructure`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology.MatterCurrents
export VertexAlgebraTools.MatterCurrents (IsComplexHom Q_prod_mem_coeffCoboundaries coeffModule coeffModuleOfHom
  coeffModuleOfHom_act coeffModule_act isComplexHom_map map prod_mem_coeffCoboundaries prod_mem_coeffCocycles)
end W1Infinity.BRST.Cohomology.MatterCurrents

namespace W1Infinity.BRST.Cohomology.MatterCurrents.IsComplexHom
export VertexAlgebraTools.MatterCurrents.IsComplexHom (K b c mapH mapH_cohomologyClass map_Q map_mem_Rel
  map_mem_coboundaries map_mem_cocycles map_num map_q map_tot mk)
end W1Infinity.BRST.Cohomology.MatterCurrents.IsComplexHom
