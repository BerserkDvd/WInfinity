module

public import VertexAlgebraTools.Constructions.Generators
public import VertexAlgebraTools.Correlators.Reconstruction

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.Generators` and
`VertexAlgebraTools.Correlators.Reconstruction`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (SameCorrelators existsUnique_hom_of_cor exists_equiv_of_cor exists_partner
  exists_partner' hom_ext_of_closure modes_add modes_smul modes_zero vertexClosure_le_of_modes)
end W1Infinity

namespace W1Infinity.SameCorrelators
export VertexAlgebraTools.SameCorrelators (agree matching modes_eq symm)
end W1Infinity.SameCorrelators
