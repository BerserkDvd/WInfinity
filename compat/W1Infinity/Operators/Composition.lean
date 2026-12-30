module

public import W1Infinity.OldName
public import VertexAlgebraTools.DifferentialOperators.Composition

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.Composition`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra.PsiDS
export VertexAlgebraTools.PsiDS (add_mul_psids comm_ordTot_and_coeff_subleading instAlgebraPsiDS instRingPsiDS
  leadingSymbol_comm mulCoeff mulCoeff_bddBelow mulCoeff_isHomog mul_add_psids mul_assoc_psids mul_one_psids
  mul_smul_psids mul_toHahn_coeff_box mul_toHahn_coeff_eq_zero_of_lt mul_xiPow_coeff mul_zero_psids ofCoeffAlgHom
  ofCoeffAlgHom_apply ofCoeffRingHom ofCoeff_mul ofCoeff_mul_xiPow one_mul_psids ordTot_mul_le smul_mul_psids
  xiPow_mul_coeff xiPow_mul_xiPow xiPow_zero xi_commute xi_mul_ofCoeff zero_mul_psids)
end W1Infinity.Algebra.PsiDS

old_name W1Infinity.Algebra.PsiDS.L0Pow_add := VertexAlgebraTools.PsiDS.prodDerivPow_add
old_name W1Infinity.Algebra.PsiDS.L0Pow_nat := VertexAlgebraTools.PsiDS.prodDerivPow_nat
old_name W1Infinity.Algebra.PsiDS.L0Pow_one := VertexAlgebraTools.PsiDS.prodDerivPow_one
old_name W1Infinity.Algebra.PsiDS.L0Pow_zero := VertexAlgebraTools.PsiDS.prodDerivPow_zero
old_name W1Infinity.Algebra.PsiDS.ordTot_mul_L0Pow_le := VertexAlgebraTools.PsiDS.ordTot_mul_prodDerivPow_le
