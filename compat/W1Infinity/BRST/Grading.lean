module

public import VertexAlgebraTools.Algebra.Eigenvectors
public import VertexAlgebraTools.OperatorProducts.ConformalWeights
public import W1Infinity.SpecialCases

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.Eigenvectors`,
`VertexAlgebraTools.OperatorProducts.ConformalWeights` and `W1Infinity.SpecialCases`. This file declares the old names
of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (eigenspace_eq_bot_of_iSup eigenspace_eq_of_iSup ghostWeight glWeight pairWeight)
end W1Infinity.BRST

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools (eq_zero_of_eigen)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (Weight degOp degOp_op degOp_vac degOp_word isUnit_intCast wordDeg wordDeg_cons
  wordDeg_nil)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.Weight
export VertexAlgebraTools.LinearOPE.Weight (deg double eigenspace_eq_bot energy energy_op energy_vac energy_word
  finite_wtSpace iSup_wtSpace isDegree lin mem_wtSpace mk scale simple words wt wtSpace wtSpace_eq_span wtSpace_zero)
end W1Infinity.BRST.LinearOPE.Weight
