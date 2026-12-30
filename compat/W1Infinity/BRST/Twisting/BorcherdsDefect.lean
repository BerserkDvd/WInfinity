module

public import VertexAlgebraTools.Algebra.SumsAndBinomials
public import VertexAlgebraTools.ModeLocalization.Borcherds

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Algebra.SumsAndBinomials` and
`VertexAlgebraTools.ModeLocalization.Borcherds`. This file declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools (sum_range_sum_range_eq_sum_diag sum_range_vandermonde)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.ModeLocalization (IsAdNilpotent IsDefectStable NilBy actAdNil act_mem_adNil adOp_act_apply
  adOp_pow_act_eq_zero bDef bDef_eq_bLhs_sub_bRhs bDef_eq_zero bDef_zero_left bDef_zero_right bLhs bLhs_stable bRhs
  bRhs_stable coe_actAdNil comm_op_op_eq_sum eventually_adOp_pow_act_apply_eq_zero eventually_op_eq_zero
  eventually_prod_eq_zero exists_comm_terms_eq_zero exists_loc_act_eq_zero isDefectStable_of_comm iterProd locAct_pow
  locAct_pow_injective locActs locActs_locOf sum_range_vandermonde_absorb)
end W1Infinity.BRST.Twisting

namespace W1Infinity.BRST.Twisting.Loc
export VertexAlgebraTools.ModeLocalization.Loc (bDef_act_eq_zero bDef_locActs_locOf exists_lhs_terms_eq_zero
  exists_rhs_terms_eq_zero isDefectStable_locActs locAct_self_locActs locActs_borcherds)
end W1Infinity.BRST.Twisting.Loc

namespace W1Infinity.BRST.Twisting.NilBy
export VertexAlgebraTools.ModeLocalization.NilBy (eq_zero prod)
end W1Infinity.BRST.Twisting.NilBy
