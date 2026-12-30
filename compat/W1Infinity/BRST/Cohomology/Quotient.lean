module

public import VertexAlgebraTools.Constructions.SuperQuotients

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Constructions.SuperQuotients`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (SuperIdeal apply_inverseHom comapSubalgebra equivOfBijective inverseHom inverseHom_apply
  mem_zeroKer subalgebraHom zeroKer zeroMode_proj)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.SuperIdeal
export VertexAlgebraTools.SuperIdeal (carrier left mk proj_mem quotProd quotient right)
end W1Infinity.BRST.Cohomology.SuperIdeal
