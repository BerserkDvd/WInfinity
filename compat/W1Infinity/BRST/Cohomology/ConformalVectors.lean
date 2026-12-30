module

public import VertexAlgebraTools.AffineAlgebras.ConformalVectors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.AffineAlgebras.ConformalVectors`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Cohomology
export VertexAlgebraTools (prod_normal_primary prod_primary)
end W1Infinity.BRST.Cohomology

namespace W1Infinity.BRST.Cohomology.Currents
export VertexAlgebraTools.AffineCurrents (X_Ω primary_of_sub_mem virasoro Ω_X)
end W1Infinity.BRST.Cohomology.Currents

namespace W1Infinity.BRST.Cohomology.GhostFields
export VertexAlgebraTools.GhostFields (virasoro Ω_b Ω_c)
end W1Infinity.BRST.Cohomology.GhostFields
