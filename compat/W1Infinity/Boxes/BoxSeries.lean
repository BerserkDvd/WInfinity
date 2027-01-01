module

public import VertexAlgebraTools.Series.GeneratingFunctions
public import W1Infinity.Boxes.Model.BoxSeries

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Series.GeneratingFunctions` and
`W1Infinity.Boxes.Model.BoxSeries`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.Yangian
export VertexAlgebraTools.GeneratingFunctions (coeff_succ_psiSeries constantCoeff_psiSeries eq_of_prod_one_sub_eq
  hasSubst_shift prod_one_sub_mul_prod_invOneSub psiSeries_injective psiSeries_shiftSeq reflectSeries
  reflectSeries_C_mul reflectSeries_apply reflectSeries_injective reflectSeries_prod subst_one_sub)
end W1Infinity.Yangian
