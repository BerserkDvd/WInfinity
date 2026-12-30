module

public import VertexAlgebraTools.Algebra.IteratedCommutators
public import VertexAlgebraTools.DifferentialOperators.ModuleTranspose

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.IteratedCommutators` and
`VertexAlgebraTools.DifferentialOperators.ModuleTranspose`. This file declares the old names of the definitions and
theorems.
-/

public section

namespace W1Infinity.FormalCalculus
export VertexAlgebraTools (mul_pow_eq_sum_adIter)
end W1Infinity.FormalCalculus

namespace W1Infinity.FormalCalculus
export VertexAlgebraTools.FormalCalculus (mapCoeff_transposeApply transposeApply transposeApply_deriv_left
  transposeApply_deriv_right transposeApply_eq transposeApply_mulX_left transposeApply_mulX_right
  transposeApply_seriesOp_left transposeValue transposeValue_eq)
end W1Infinity.FormalCalculus
