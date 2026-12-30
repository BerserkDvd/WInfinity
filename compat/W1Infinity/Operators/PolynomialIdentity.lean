module

public import VertexAlgebraTools.Algebra.PolynomialFunctions

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.PolynomialFunctions`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Algebra.PsiDS
export VertexAlgebraTools (IsPolyFun)
end W1Infinity.Algebra.PsiDS

namespace W1Infinity.Algebra.PsiDS.IsPolyFun
export VertexAlgebraTools.IsPolyFun (add coeff_eq_zero_of_nat const eq_of_nat eq_of_nat₂ eq_zero_of_nat
  genChoose_shift_smul genChoose_smul id_smul map_linear mul_bilinear multiGenChooseDiag_smul neg poly_smul sub sum)
end W1Infinity.Algebra.PsiDS.IsPolyFun
