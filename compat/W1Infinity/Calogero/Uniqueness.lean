module

public import VertexAlgebraTools.DifferentialOperators.CalogeroUniqueness
public import VertexAlgebraTools.DifferentialOperators.MatrixUniqueness

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.CalogeroUniqueness` and
`VertexAlgebraTools.DifferentialOperators.MatrixUniqueness`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity.Calogero
export VertexAlgebraTools.Calogero (IsNormalized derivZSym_mul diffProd diffProd_mul_mem diffProd_pow_mul_mem
  diffSpan eq_of_commutesWith eq_zero_of_flow eq_zero_of_velocity_mul flow flow_apply flow_diff flow_flow_diff
  flow_mul flow_single_one isNormalized_one iterMulti_mem_invSpan pow_card_prod pow_flow_eq_zero pow_linear_mul
  pow_mul_const pow_succ_apply prod_mem_pow)
end W1Infinity.Calogero

namespace W1Infinity.Calogero.IsNormalized
export VertexAlgebraTools.Calogero.IsNormalized (comp leading mem mk nonPos)
end W1Infinity.Calogero.IsNormalized
