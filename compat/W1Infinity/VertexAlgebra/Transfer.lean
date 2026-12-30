module

public import VertexAlgebraTools.Constructions.Transfer

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.Transfer`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (VertexAlgEquiv borcherdsL borcherdsL_eventually borcherdsR borcherdsR_eventually
  borcherds_of_spanning evenProj evenProj_even evenProj_odd isVertexHom_of_spanning scalarMap scalarMap_apply
  scalarMap_isVertexHom span_range_induction truncation_of_spanning)
end W1Infinity

namespace W1Infinity
export VertexAlgebraTools.VertexAlgebra (ofInjective ofInjective_isVertexHom ofSpanning ofSpanning_isVertexHom
  restrictScalars)
end W1Infinity

namespace W1Infinity.VertexAlgEquiv
export VertexAlgebraTools.VertexAlgEquiv (apply_symm_apply hom hom_apply isVertexHom map_prod' map_vac' mk ofHoms
  ofHoms_apply symm symm_apply_apply toLinearEquiv)
end W1Infinity.VertexAlgEquiv
