module

public import VertexAlgebraTools.AffineAlgebras.FreeGhosts
public import VertexAlgebraTools.BRST.Complex

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.AffineAlgebras.FreeGhosts` and
`VertexAlgebraTools.BRST.Complex`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (BRSTComplex brstData brstData_positive complexEmbedding complex_generated
  complex_injective complex_neg ghostFields ghostFields_positive prod_inr_inl tmul_vac_mem_cocycles)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.GhostFields.Positive
export VertexAlgebraTools.GhostFields.Positive (tensor)
end W1Infinity.BRST.Cohomology.GhostFields.Positive
