module

public import VertexAlgebraTools.WeylModules.ShiftKernel

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.WeylModules.ShiftKernel`. This file declares
the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (commute_weylProj exists_pow_letterShift_eq_zero exists_weylProj_mem
  exists_weyl_of_eq letterShift letterShift_inl letterShift_inr letterShift_mem_letterPart letterShift_of_mem_weyl
  letterShift_of_mem_zero letterShift_prod_extendHom letterShift_prod_weyl letterShift_transl letterShift_vac
  mem_weyl_iff shiftOp shiftOp_satisfies weylProj weylProj_of_mem weylProj_succ)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.LinearOPE.IsDerivation
export VertexAlgebraTools.LinearOPE.IsDerivation (commute_letterShift commute_transl)
end W1Infinity.BRST.LinearOPE.IsDerivation
