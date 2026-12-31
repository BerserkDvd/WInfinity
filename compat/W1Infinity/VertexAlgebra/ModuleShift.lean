module

public import W1Infinity.OldName
public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import VertexAlgebraTools.Modules.ShiftByCurrent

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.SumsAndBinomials` and
`VertexAlgebraTools.Modules.ShiftByCurrent`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity
export VertexAlgebraTools (shiftCoeff shiftExponent)
end W1Infinity

namespace W1Infinity.ModuleShift
export VertexAlgebraTools (finiteSum_antidiagonal sum_antidiagonal_assoc sum_antidiagonal_left_comm
  sum_antidiagonal_medial)
end W1Infinity.ModuleShift

namespace W1Infinity.ModuleShift
export VertexAlgebraTools.ModuleShift (add_mul_genChoose annWord_smul_left coeff_pow_eq_zero
  coeff_shiftExponent_comm coeff_succ_shiftExponent coeff_zero_shiftExponent exists_act_shiftCoeff exists_shiftCoeff
  exists_shiftCoeff_eq_zero expCoeff expCoeff_eq_sum expCoeff_zero finiteSum_act_shiftCoeff_prod
  finiteSum_vandermonde isCurrent_smul mode_prod neg_one_pow_mul_choose prod_zero_smul shiftCoeff_of_linear
  shiftCoeff_one shiftCoeff_prod shiftCoeff_vac shiftCoeff_zero shift_borcherds smul_coeff_pow_succ smul_expCoeff
  smul_shiftCoeff smul_twistedMode sum_choose_mul_genChoose twistedMode twistedMode_zero twistedMode_zero_right)
end W1Infinity.ModuleShift

namespace W1Infinity.VertexModule
export VertexAlgebraTools.VertexModule (finiteSum_act_shiftCoeff shift shift_act shift_act_eq_sum
  shift_act_of_linear shift_act_self shift_smul_act_self)
end W1Infinity.VertexModule

old_name W1Infinity.ModuleShift.exists_isNil_smul := VertexAlgebraTools.ModuleShift.exists_isKilledByModes_smul
