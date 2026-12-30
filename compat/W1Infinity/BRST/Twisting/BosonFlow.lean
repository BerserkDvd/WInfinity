module

public import VertexAlgebraTools.FreePairs.LocalizedFlow
public import VertexAlgebraTools.ModeLocalization.TowerFractions
public import VertexAlgebraTools.ModeLocalization.Towers
public import VertexAlgebraTools.OperatorProducts.AffineGlAndPairs
public import VertexAlgebraTools.OperatorProducts.WordLengths

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.FreePairs.LocalizedFlow`,
`VertexAlgebraTools.ModeLocalization.TowerFractions`, `VertexAlgebraTools.ModeLocalization.Towers`,
`VertexAlgebraTools.OperatorProducts.AffineGlAndPairs` and `VertexAlgebraTools.OperatorProducts.WordLengths`. This file
declares the old names of the definitions and theorems.
-/

public section

namespace W1Infinity.BRST
export VertexAlgebraTools (IsOddWord IsPairTower exists_bosonFlowEquiv exists_bosonFlowEquiv_one
  exists_pairFlowEquiv_mixed exists_pairTowerEquiv isAdNilpotent_gen_y isOddWord_oddYWord length_yKeys mem_yKeys
  nodup_yKeys oddYWord pairFlowModule pairFlowModule_act pair_const_inl_inr pair_const_inr_inr pair_exists_smul_vac
  pair_op_inl_word_cons pair_op_mul_op_inr pair_op_op_const pair_op_word_eq_zero pair_op_word_eq_zero_of_mem
  pair_vac_mem_of_stable proj_gen_y yData yData_eq_map yData_get yKey yKeys yTower)
end W1Infinity.BRST

namespace W1Infinity.BRST.IsOddWord
export VertexAlgebraTools.IsOddWord (all inr mem mk nodup vac_mem word_ne_zero)
end W1Infinity.BRST.IsOddWord

namespace W1Infinity.BRST.IsPairTower
export VertexAlgebraTools.IsPairTower (act_inl act_inl_mul_towerE act_towerDiv_word_eq_zero c commute_op
  commute_towerE even lt m mk op surj surjective towerDiv_word_ne_zero)
end W1Infinity.BRST.IsPairTower

namespace W1Infinity.BRST.LinearOPE
export VertexAlgebraTools.LinearOPE (exists_mem_wordSpanLE exists_pow_op_eq_zero foldr_op_mem_wordSpanLE
  op_eq_zero_of_mem_wordSpanLE_zero op_mem_wordSpanLE op_mem_wordSpanLE_succ op_word_mem_wordSpanLE wordSpanLE
  wordSpanLE_mono word_mem_wordSpanLE)
end W1Infinity.BRST.LinearOPE

namespace W1Infinity.BRST.Twisting
export VertexAlgebraTools.ModeLocalization (eq_zero_of_apply_mul_eq_zero eq_zero_of_pow_apply_eq exists_towerDiv
  pow_succ_mul_of_comm_one succ_ne_first towerDiv_one_ne_zero towerDiv_towerE towerDiv_zero_right twDiv_one_ne_zero
  twistStep_comm_central twistTower_act_towerDiv_of_comm_central twistTower_act_towerDiv_of_commute)
end W1Infinity.BRST.Twisting
