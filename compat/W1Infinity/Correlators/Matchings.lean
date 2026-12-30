module

public import W1Infinity.OldName
public import VertexAlgebraTools.Correlators.Hafnians
public import VertexAlgebraTools.DifferentialOperators.FirstOrderFactors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Correlators.Hafnians` and
`VertexAlgebraTools.DifferentialOperators.FirstOrderFactors`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (haf_eq_sum haf_expand haf_of_false matchProd matchProd_swap matchings mem_matchings
  sum_matchings_expand swap_mul_mem swap_mul_mem')
end W1Infinity

old_name W1Infinity.moved := VertexAlgebraTools.movedPoints
