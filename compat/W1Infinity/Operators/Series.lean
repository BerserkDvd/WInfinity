module

public import W1Infinity.OldName
public import VertexAlgebraTools.DifferentialOperators.PseudoDifferential

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.DifferentialOperators.PseudoDifferential`.
This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra
export VertexAlgebraTools (PsiDS)
end W1Infinity.Algebra

namespace W1Infinity.Algebra.PsiDS
export VertexAlgebraTools.PsiDS (coeffMono coeffOrd ext ext_coeff ext_coeffMono ext_coeffOrd ext_iff isHomog
  leadingSymbol leadingSymbol_isHomog leadingSymbol_ne_zero_of_ne_zero mk ofCoeff ofCoeff_add ofCoeff_one
  ofCoeff_smul ofCoeff_zero ofHahnCoeff ordTot ordTot_add_le ordTot_eq_bot ordTot_le_iff
  ordTot_le_of_toHahn_coeff_eq_zero ordTot_neg ordTot_of_ne_zero ordTot_one_le ordTot_singleMon_le ordTot_smul_le
  ordTot_sub_le ordTot_sum_le ordTot_zero singleMon singleMon_add singleMon_smul singleMon_zero toHahn toHahn_add
  toHahn_coeff_apply toHahn_coeff_eq_zero_of_ordTot_le toHahn_coeff_ofHahnCoeff toHahn_injective toHahn_neg
  toHahn_one toHahn_singleMon toHahn_smul toHahn_sub toHahn_sum toHahn_zero xi xiInv xiPow)
end W1Infinity.Algebra.PsiDS

old_name W1Infinity.Algebra.PsiDS.L0 := VertexAlgebraTools.PsiDS.prodDeriv
old_name W1Infinity.Algebra.PsiDS.L0Pow := VertexAlgebraTools.PsiDS.prodDerivPow
