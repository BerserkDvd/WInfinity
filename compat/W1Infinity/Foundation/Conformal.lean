module

public import VertexAlgebraTools.Basic.ConformalVectors

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Basic.ConformalVectors`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.VOA
export VertexAlgebraTools (ConformalVA VirasoroElement ZGradedVA conformalWeight conformalWeight_T
  conformalWeight_prod)
end W1Infinity.VOA

namespace W1Infinity.VOA.ConformalVA
export VertexAlgebraTools.ConformalVA (mk vir)
end W1Infinity.VOA.ConformalVA

namespace W1Infinity.VOA.VirasoroElement
export VertexAlgebraTools.VirasoroElement (L_neg_one_eq_T centralCharge mk mode omega omega_even omega_ge_four
  omega_one omega_three omega_two omega_zero virasoro_comm)
end W1Infinity.VOA.VirasoroElement

namespace W1Infinity.VOA.ZGradedVA
export VertexAlgebraTools.ZGradedVA (gradeProj gradeProj_comp gradeProj_proj grade_T grade_decomp grade_prod
  grade_vac mk)
end W1Infinity.VOA.ZGradedVA
