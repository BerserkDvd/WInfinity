module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.RationalScalars

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.RationalScalars`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (eq_zero_of_eq_neg eq_zero_of_natCast_smul isUnit_natCast_of_pos map_ratAlgebraMap
  map_ratInv mem_of_natCast_smul_mem mul_ratInv ratInv)
end W1Infinity

old_name W1Infinity.half := VertexAlgebraTools.ratHalf
old_name W1Infinity.half_eq_ratInv := VertexAlgebraTools.ratHalf_eq_ratInv
old_name W1Infinity.map_half := VertexAlgebraTools.map_ratHalf
old_name W1Infinity.map_third := VertexAlgebraTools.map_ratThird
old_name W1Infinity.third := VertexAlgebraTools.ratThird
old_name W1Infinity.third_eq_ratInv := VertexAlgebraTools.ratThird_eq_ratInv
old_name W1Infinity.three_mul_third := VertexAlgebraTools.three_mul_ratThird
old_name W1Infinity.two_mul_half := VertexAlgebraTools.two_mul_ratHalf
