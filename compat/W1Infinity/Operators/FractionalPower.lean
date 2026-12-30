module

public import W1Infinity.OldName
public import VertexAlgebraTools.DifferentialOperators.FractionalPowers

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.FractionalPowers`. This
file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra.PsiDS
export VertexAlgebraTools.PsiDS (diffStep diffStep_add diffStep_smul fractionalPow fractionalPowCoeff
  fractionalPowCoeff_bddBelow fractionalPowCoeff_isHomog fractionalPowFactor fractionalPowFactor_add
  fractionalPowFactor_coeff_eq_sum fractionalPowFactor_inv_mul fractionalPowFactor_isPolyFun
  fractionalPowFactor_mul_inv fractionalPowFactor_nat fractionalPowFactor_one fractionalPowFactor_ordTot_le
  fractionalPowFactor_sub_one_ordTot_le fractionalPowFactor_zero fractionalPow_comm_of_comm
  fractionalPow_smul_comm_of_comm fractionalPow_tmul mul_isPolyFun ordTot_diffStep_iter_one ordTot_diffStep_le
  tauDiag_isPolyFun)
end W1Infinity.Algebra.PsiDS

old_name W1Infinity.Algebra.PsiDS.IsMonicL0 := VertexAlgebraTools.PsiDS.IsMonic
old_name W1Infinity.Algebra.PsiDS.pow_mul_L0Pow_neg_eq_sum := VertexAlgebraTools.PsiDS.pow_mul_prodDerivPow_neg_eq_sum
