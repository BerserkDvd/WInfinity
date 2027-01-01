module

public import VertexAlgebraTools.Series.GeneratingFunctions
public import W1Infinity.Yangian.HighestWeight.Divisors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Series.GeneratingFunctions` and
`W1Infinity.Yangian.HighestWeight.Divisors`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.W1Inf.RationalModules
export VertexAlgebraTools.GeneratingFunctions (HasDivisor hasDivisor_add_right hasDivisor_cons hasDivisor_iff)
end W1Infinity.W1Inf.RationalModules

namespace W1Infinity.W1Inf.RationalModules.HasDivisor
export VertexAlgebraTools.GeneratingFunctions.HasDivisor (atInfinity card_eq exists_list iff_add_eq_add
  mem_hankelIdeal_iff_dvd mk mulSeq mul_zero_eq prod_eq shiftSeq unique)
end W1Infinity.W1Inf.RationalModules.HasDivisor
