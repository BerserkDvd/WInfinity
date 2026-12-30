module

public import W1Infinity.OldName
public import VertexAlgebraTools.SimpleQuotients.NullVectors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.SimpleQuotients.NullVectors`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (T_mem_rad apply_eq_zero_of_mem_rad apply_prod_skew le_radExtend mem_rad mem_rad_of_left
  prod_mem_rad_left prod_mem_rad_right rad radExtend radExtend_prod_mem radGraph rad_mem_radExtend)
end W1Infinity

namespace W1Infinity.Matching
export VertexAlgebraTools.FunctionalMatching (agree mk onto prod_mem vac_mem)
end W1Infinity.Matching

old_name W1Infinity.Matching := VertexAlgebraTools.FunctionalMatching
old_name W1Infinity.orbit := VertexAlgebraTools.modeOrbit
old_name W1Infinity.prod_mem_orbit := VertexAlgebraTools.prod_mem_modeOrbit
old_name W1Infinity.prod_prod_mem_orbit := VertexAlgebraTools.prod_prod_mem_modeOrbit
