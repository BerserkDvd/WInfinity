module

public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import VertexAlgebraTools.Basic.MathlibComparison

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.SumsAndBinomials` and
`VertexAlgebraTools.Basic.MathlibComparison`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Foundation
export VertexAlgebraTools.MathlibComparison (Y Y_injective bddBelow_support_prod borcherds_mathlib coeff_Y
  descPochhammer_eval_eq_smeval finiteSum_eq_finsum genChoose_eq_ringChoose genChoose_intCast intSign_eq_negOnePow
  koszulSign_eq mode mode_apply ncoeff_Y ncoeff_Y_T ncoeff_Y_apply ncoeff_Y_vac parityEquiv parityEquiv_even
  parityEquiv_odd parityEquiv_symm_one parityEquiv_symm_zero)
end W1Infinity.Foundation

namespace W1Infinity.Foundation.VertexAlgebra
export VertexAlgebraTools.MathlibComparison.VertexAlgebra (borcherds_mathlib)
end W1Infinity.Foundation.VertexAlgebra
