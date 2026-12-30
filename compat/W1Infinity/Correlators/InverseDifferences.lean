module

public import VertexAlgebraTools.Series.InverseDifferences
public import VertexAlgebraTools.Series.IteratedLaurent
public import VertexAlgebraTools.Series.Laurent

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Series.InverseDifferences`,
`VertexAlgebraTools.Series.IteratedLaurent` and `VertexAlgebraTools.Series.Laurent`. This file declares the old names
of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (invDiff_mem_invSpan invSpan pderiv_mem_invSpan)
end W1Infinity

namespace W1Infinity.Ser
export VertexAlgebraTools.Ser (coeff_C_mul coeff_X_mul dInv dInv_comm dInv_mul dInv_self dInv_succ_succ eq_dInv
  eq_geom exists_head_eq_zero geom geom_coeff head_dInv_pow_mul head_dInv_zero_pow_mul head_shift_eventually
  head_xinv_zero_pow_mul sub_X_mul_geom sub_X_mul_geom_zero xinv_succ)
end W1Infinity.Ser
