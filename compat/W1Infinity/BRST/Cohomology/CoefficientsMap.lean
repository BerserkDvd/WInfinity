module

public import VertexAlgebraTools.BRST.Functoriality

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.BRST.Functoriality`. This file declares the
old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (complexMap_bijOn complexMap_mem exists_tmulSpan_map_eq tmulSpan_eq_range
  tmulSpan_map_eq_zero tmulSpan_map_mem)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.MatterCurrents
export VertexAlgebraTools.MatterCurrents (coeffMap coeffMap_bijective coeffMap_coeffClass map_mem_coeffCoboundaries
  map_mem_coeffCocycles)
end W1Infinity.BRST.Cohomology.MatterCurrents
