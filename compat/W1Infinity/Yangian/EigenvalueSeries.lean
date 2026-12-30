module

public import VertexAlgebraTools.Series.GeneratingFunctions

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Series.GeneratingFunctions`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.W1Inf.SpectralShift
export VertexAlgebraTools.GeneratingFunctions (coeff_pow_succ constantCoeff_series)
end W1Infinity.W1Inf.SpectralShift

namespace W1Infinity.Yangian
export VertexAlgebraTools.GeneratingFunctions (eq_of_recursion mulSeq series_mulSeq shiftSeq shiftSeq_succ
  shiftSeq_zero)
end W1Infinity.Yangian
