module

public import VertexAlgebraTools.Series.TwoPoints

/-!
# Old names

The content of this module of version 0.2.0 is now in `VertexAlgebraTools.Series.TwoPoints`. This file declares the old
names of the definitions and theorems.
-/

public section

namespace W1Infinity.FormalCalculus
export VertexAlgebraTools.FormalCalculus (IsBounded antiSum antiSum_add_smul antiSum_eq_sum antiSum_map
  antiSum_shift antiSum_support antiSumₗ mulPower mulPower_add_smul mulPower_eq_sum mulPower_kinetic mulPower_map
  mulPower_support mul_genChoose_sub_one powerCoeff powerCoeff_neg powerCoeff_succ taylorCoeff taylorCoeff_kinetic
  taylorCoeff_left taylorCoeff_right)
end W1Infinity.FormalCalculus

namespace W1Infinity.FormalCalculus.IsBounded
export VertexAlgebraTools.FormalCalculus.IsBounded (add_smul)
end W1Infinity.FormalCalculus.IsBounded
