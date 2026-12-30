module

public import VertexAlgebraTools.Algebra.IteratedCommutators
public import VertexAlgebraTools.DifferentialOperators.ModuleAction

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.IteratedCommutators` and
`VertexAlgebraTools.DifferentialOperators.ModuleAction`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity.FormalCalculus
export VertexAlgebraTools (pow_mul_eq_sum_adIter)
end W1Infinity.FormalCalculus

namespace W1Infinity.FormalCalculus
export VertexAlgebraTools.FormalCalculus (adIter_smul_derivX_mulX coeff_pow_derivX_eq_zero
  eventually_eq_sum_seriesOp exists_coeff_pow_derivX exists_cutoff exists_symbolApply_eq_zero_left
  exists_symbolApply_eq_zero_right mapCoeff_pow_derivX mapCoeff_symbolApply symbolApply symbolApply_deriv_left
  symbolApply_deriv_right symbolApply_eq symbolApply_mulX_left symbolApply_mulX_right symbolApply_seriesOp_left
  symbolApply_seriesOp_right symbolValue symbolValue_eq)
end W1Infinity.FormalCalculus
