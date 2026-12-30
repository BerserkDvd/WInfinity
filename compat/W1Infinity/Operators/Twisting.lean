module

public import VertexAlgebraTools.DifferentialOperators.Conjugation

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.Conjugation`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra.PsiDS
export VertexAlgebraTools.PsiDS (PsiDSTwisted tauDiag tauDiagEquiv tauDiag_comp tauDiag_int tauDiag_ofCoeff_linear
  tauDiag_ordTot tauDiag_ordTot_le tauDiag_sub_self_ordTot_le tauDiag_toHahn_coeff_box tauDiag_xi tauDiag_xiPow
  tauDiag_zero tauVec tauVecCoeff tauVecCoeff_bddBelow tauVecCoeff_isHomog tauVecFun tauVecFun_coeff_eq_zero_of_lt
  tauVecFun_comp tauVecFun_mul tauVecFun_toHahn_coeff_box tauVecFun_zero_param tauVec_comp tauVec_int tauVec_zero)
end W1Infinity.Algebra.PsiDS

namespace W1Infinity.Algebra.PsiDS.PsiDSTwisted
export VertexAlgebraTools.PsiDS.PsiDSTwisted (ext ext_iff mk tmul tmul_assoc_toPsiDS toPsiDS toPsiDS_add
  toPsiDS_injective toPsiDS_neg toPsiDS_smul toPsiDS_smul_left toPsiDS_smul_right toPsiDS_sub toPsiDS_tmul
  toPsiDS_zero)
end W1Infinity.Algebra.PsiDS.PsiDSTwisted
